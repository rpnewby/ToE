"""C08 logic tests: NumPy and SciPy only, no PySCF; synthetic data only."""
import math
import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import numpy as np

import c08
from c08 import (BOHR, FREQ_CM, MASS, dimer_starts, harmonic_cm, mp2_cbs, n_frozen,
                 random_rotation, zpe_kjmol)
from c08_compare import compare


class C08Tests(unittest.TestCase):
    def test_starts_seeded_and_separated(self):
        a, b = dimer_starts(), dimer_starts()
        self.assertEqual(len(a), 3)
        for x, y in zip(a, b):
            np.testing.assert_array_equal(x, y)
            xyz = x.reshape(-1, 3) * BOHR
            self.assertGreaterEqual(min(np.linalg.norm(p - q) for p in xyz[:3] for q in xyz[3:]), 1.5)

    def test_rotation_is_orthogonal(self):
        R = random_rotation(np.random.default_rng(1))
        np.testing.assert_allclose(R @ R.T, np.eye(3), atol=1e-12)
        self.assertAlmostEqual(np.linalg.det(R), 1.0)

    def test_frozen_core_counts_real_oxygens(self):
        self.assertEqual(n_frozen(c08.DIMER), 2)
        self.assertEqual(n_frozen(c08.DIMER, ghosts=(3, 4, 5)), 1)

    def test_harmonic_one_spring_in_a_bent_triatomic(self):
        # O-H spring k (Eh/bohr^2) along x; the second H is free. Nonlinear, so 3 internal
        # modes, of which one has omega = sqrt(k / mu_OH) and two are zero.
        k = 0.5
        x = np.array([0, 0, 0, 1.8, 0, 0, 0, 1.8, 0])
        H = np.zeros((9, 9))
        H[0, 0] = H[3, 3] = k
        H[0, 3] = H[3, 0] = -k
        f = [v for v in harmonic_cm(H, x, ("O", "H", "H")) if abs(v) > 1e-3]
        mu = MASS["O"] * MASS["H"] / (MASS["O"] + MASS["H"])
        self.assertEqual(len(f), 1)
        self.assertAlmostEqual(f[0], math.sqrt(k / mu) * FREQ_CM, places=3)
        self.assertAlmostEqual(zpe_kjmol([f[0], -50.0]), 0.5 * f[0] * 0.01196265663)

    def test_cbs(self):
        t, q = {"hf": -1.0, "mp2": -1.3}, {"hf": -1.01, "mp2": -1.32}
        e = mp2_cbs(t, q)
        self.assertAlmostEqual(e, -1.01 + (64 * -0.31 - 27 * -0.3) / 37)

    def test_compare(self):
        s = {b: {"mp2_cp_kjmol": -20.0, "mp2_unc_kjmol": -20.0 - d}
             for b, d in zip(("aug-cc-pvdz", "aug-cc-pvtz", "aug-cc-pvqz"), (3.0, 1.0, 0.4))}
        s.update(mp2_cbs_cp_kjmol=-20.0, mp2_cbs_unc_kjmol=-20.1, De_kjmol=21.0,
                 delta_zpe_kjmol=8.0, D0_kjmol=13.0)
        res = {"monomer": {"converged": True, "internal_eigenvalues": [0.1, 0.5, 0.6]},
               "dimer": {"converged": True, "internal_eigenvalues": [0.01] * 12, "harmonic_cm": [100.0] * 12},
               "summary": s,
               "scan": [{"shift_A": d, "eint_cp_kjmol": e, "R_OO_A": r} for d, e, r in
                        ((0.0, -20.0, 2.9), (0.5, -15.0, 3.4), (1.0, -9.0, 3.9), (2.0, -3.0, 4.9),
                         (4.0, -0.4, 6.9), (7.0, -0.02, 9.9))]}
        out = compare(res, {"D0_kjmol": {"value": 13.2}})
        self.assertTrue(out["all_pass"], out)
        res["scan"][-1]["eint_cp_kjmol"] = -1.5
        self.assertFalse(compare(res, {"D0_kjmol": {"value": 13.2}})["criteria"]["2_dissociation"]["pass"])
        self.assertFalse(compare({}, {"D0_kjmol": {"value": 13.2}})["all_pass"])
        # A scan stopped before +7 A keeps its points but cannot pass, however small its last value.
        stopped = dict(res, scan=[dict(p) for p in res["scan"][:5]])
        stopped["scan"][-1]["eint_cp_kjmol"] = -0.4
        crit = compare(stopped, {"D0_kjmol": {"value": 13.2}})["criteria"]["2_dissociation"]
        self.assertFalse(crit["pass"])
        self.assertEqual(crit["shifts_A"], [0.0, 0.5, 1.0, 2.0, 4.0])
        res["scan"][-1]["eint_cp_kjmol"] = -0.02
        res["monomer"]["converged"] = False
        out = compare(res, {"D0_kjmol": {"value": 13.2}})
        self.assertFalse(out["criteria"]["1_minimum"]["pass"])
        self.assertTrue(out["criteria"]["2_dissociation"]["pass"])
        res["monomer"]["converged"] = True
        del res["summary"]["D0_kjmol"]
        out = compare(res, {"D0_kjmol": {"value": 13.2}})["criteria"]
        self.assertFalse(out["4_D0"]["pass"])
        self.assertTrue(out["3_basis_control"]["pass"])

    def test_monomer_kept_when_its_hessian_fails(self):
        # Amendment 3: a failure in the monomer Hessian keeps the optimised monomer.
        class R:
            success, fun, x = True, -76.3, np.zeros(9)

        def fail(*a, **k):
            raise c08.EnergyError("injected")

        saved = c08.optimise, c08.hessian
        c08.optimise, c08.hessian = (lambda *a, **k: R()), fail
        try:
            res = {}
            with self.assertRaises(c08.EnergyError):
                c08.run(res, log=lambda s: None)
        finally:
            c08.optimise, c08.hessian = saved
        self.assertEqual(res["monomer"]["energy_mp2"], -76.3)
        self.assertNotIn("internal_eigenvalues", res["monomer"])
        res["dimer"] = {"converged": True, "internal_eigenvalues": [0.1] * 12, "harmonic_cm": [1.0] * 12}
        out = compare(res, {"D0_kjmol": 13.2})
        self.assertFalse(out["criteria"]["1_minimum"]["pass"])
        self.assertIn("Hessian", out["criteria"]["1_minimum"]["reason"])


if __name__ == "__main__":
    unittest.main()
