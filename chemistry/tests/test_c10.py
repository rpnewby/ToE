"""C10 logic tests: NumPy only, no PySCF; synthetic data only."""
import math
import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import numpy as np

from c10 import (AMU, BOHR, C_CM, E_H, MASS, SPECIES, cbs, frequencies, h3_collinear,
                 hessian_from_energy, moments, rigid_motions, start, thermo)
from c10_compare import N_INTERNAL, compare


def diatomic_hessian(k, r_bohr):
    """Cartesian Hessian of V = k/2 (|x2 - x1| - r)^2 at a structure along z."""
    H = np.zeros((6, 6))
    u = np.array([0, 0, 1.0])
    blk = k * np.outer(u, u)
    H[:3, :3] = H[3:, 3:] = blk
    H[:3, 3:] = H[3:, :3] = -blk
    return H


class C10Tests(unittest.TestCase):
    def test_rigid_motions_rank(self):
        _, x = start("CO2")
        self.assertEqual(rigid_motions(x, [MASS["O"], MASS["C"], MASS["O"]]).shape[1], 5)
        _, x = start("H2O")
        self.assertEqual(rigid_motions(x, [MASS["O"], MASS["H"], MASS["H"]]).shape[1], 6)

    def test_diatomic_frequency(self):
        k = 0.37                                                       # Eh/bohr^2
        x = np.array([0, 0, 0, 0, 0, 1.4])
        w = frequencies(x, [MASS["H"], MASS["H"]], diatomic_hessian(k, 1.4))
        mu = MASS["H"] / 2 * AMU
        expect = math.sqrt(k * E_H / (BOHR * 1e-10) ** 2 / mu) / (2 * math.pi * C_CM)
        self.assertEqual(len(w), 1)
        self.assertAlmostEqual(w[0], expect, delta=1e-6 * expect)

    def test_energy_hessian_of_quadratic(self):
        A = np.array([[2.0, 0.3], [0.3, -1.0]])
        H = hessian_from_energy(lambda x: 0.5 * x @ A @ x + 1.0, np.array([0.1, -0.2]))
        np.testing.assert_allclose(H, A, atol=1e-7)

    def test_argon_entropy(self):
        # Sackur-Tetrode at 298.15 K and 1 bar for Ar (39.948 u): 154.846 J/mol/K (CODATA key value).
        t = thermo([39.948], [0, 0, 0], [], 1, 1, 298.15)
        self.assertAlmostEqual(t["s_JmolK"], 154.846, delta=0.01)
        self.assertAlmostEqual(t["h_thermal_kJmol"], 2.5 * 8.314462618 * 298.15 / 1000, delta=1e-6)

    def test_linear_rotor_and_symmetry(self):
        x = np.array([0, 0, 0, 0, 0, 1.4])
        t1 = thermo([MASS["H"]] * 2, x, [4400.0], 1, 1, 1000.0)
        t2 = thermo([MASS["H"]] * 2, x, [4400.0], 2, 1, 1000.0)
        self.assertAlmostEqual(t1["q_rot"] / t2["q_rot"], 2.0)
        self.assertAlmostEqual(t1["s_JmolK"] - t2["s_JmolK"], 8.314462618 * math.log(2), places=6)

    def test_h3_structure(self):
        sym, x = h3_collinear(0.93)
        self.assertEqual(sym, ["H", "H", "H"])
        I = moments(x, [MASS["D"], MASS["H"], MASS["H"]])
        self.assertLess(I[0], 1e-12)

    def test_cbs(self):
        e3 = {"hf": -1.0, "ccsd_t": -1.3}
        e4 = {"hf": -1.01, "ccsd_t": -1.33}
        self.assertAlmostEqual(cbs(e3, e4), -1.01 + (64 * -0.32 - 27 * -0.3) / 37)

    def test_internal_counts(self):
        self.assertEqual(N_INTERNAL, {"H2": 1, "N2": 1, "O2": 1, "CO": 1, "CO2": 4, "H2O": 3,
                                      "NH3": 6, "CH4": 9})

    def test_compare_logic(self):
        s1 = {n: {"converged": True, "wavenumbers": [100.0] * N_INTERNAL[n]} for n in SPECIES}
        s3 = {"h2": {"converged": True, "wavenumbers": [4400.0], "r_A": 0.742},
              "saddle": {"converged": True, "r_A": 0.931,
                         "wavenumbers_HHH": [-1500.0, 900.0, 900.0, 2050.0]}}
        res = {"stage1": s1, "stage3": s3, "stage4": {"barrier_kJmol": 40.3},
               "derived": {"reactions": {r: {"dH298_kJmol": 10.0} for r in ("R1", "R2", "R3", "R4", "R5")},
                           "rate_D_H2": {str(T): {"k_cm3_s": 3.76e-10 * math.exp(-4985 / T) * 1.5}
                                         for T in (700.0, 1000.0, 1500.0)}}}
        ref = {"barrier_kJmol": 40.17, "saddle_r_A": 0.930,
               "dH298_kJmol": {"R1": 12.0, "R2": 10.0, "R3": 15.0, "R4": 10.0, "R5": 10.0},
               "rate_D_H2": {"A_cm3_s": 3.76e-10, "Ea_over_R_K": 4985.0}}
        c = compare(res, ref)
        self.assertTrue(c["1_stationary_points"]["pass"])
        self.assertTrue(c["2_barrier"]["pass"])
        self.assertFalse(c["3_reaction_enthalpies"]["pass"])                 # R3 off by 5
        self.assertTrue(c["3_reaction_enthalpies"]["reactions"]["R1"]["pass"])
        self.assertTrue(c["4_rate"]["pass"])
        s3["saddle"]["wavenumbers_HHH"] = [-1500.0, -10.0, 900.0, 2050.0]
        self.assertFalse(compare(res, ref)["1_stationary_points"]["pass"])
        self.assertFalse(compare({"stage1": s1}, ref)["2_barrier"]["pass"])

    def test_compare_missing_reference_is_unavailable(self):
        s1 = {n: {"converged": True, "wavenumbers": [100.0] * N_INTERNAL[n]} for n in SPECIES}
        s3 = {"h2": {"converged": True, "wavenumbers": [4400.0], "r_A": 0.742},
              "saddle": {"converged": True, "r_A": 0.931,
                         "wavenumbers_HHH": [-1500.0, 900.0, 900.0, 2050.0]}}
        res = {"stage1": s1, "stage3": s3, "stage4": {"barrier_kJmol": 40.3},
               "derived": {"reactions": {r: {"dH298_kJmol": 10.0} for r in ("R1", "R2", "R3", "R4", "R5")},
                           "rate_D_H2": {str(T): {"k_cm3_s": 1e-12} for T in (700.0, 1000.0, 1500.0)}}}
        full = {"barrier_kJmol": 40.17, "saddle_r_A": 0.930,
                "dH298_kJmol": {"R1": 10.0, "R2": 10.0, "R3": 10.0, "R4": 10.0, "R5": 10.0},
                "rate_D_H2": {"A_cm3_s": 3.76e-10, "Ea_over_R_K": 4985.0}}
        cases = {"2_barrier": [("saddle_r_A", None), ("barrier_kJmol", None)],
                 "3_reaction_enthalpies": [("dH298_kJmol", {"R1": 10.0})],
                 "4_rate": [("rate_D_H2", {"A_cm3_s": 3.76e-10})]}
        for criterion, edits in cases.items():
            for key, value in edits:
                with self.subTest(criterion=criterion, key=key):
                    ref = dict(full)
                    if value is None:
                        ref.pop(key)
                    else:
                        ref[key] = value
                    c = compare(res, ref)
                    self.assertFalse(c[criterion]["pass"])
                    self.assertIn("reference", c[criterion]["reason"])
        c = compare({"stage1": s1, "stage3": {"h2": s3["h2"]}, "stage4": {"barrier_kJmol": 40.3}}, full)
        self.assertIn("saddle", c["2_barrier"]["reason"])

    def test_compare_incomplete_stage3_checkpoint(self):
        s1 = {n: {"converged": True, "wavenumbers": [100.0] * N_INTERNAL[n]} for n in SPECIES}
        for failed in ("h2", "saddle"):
            with self.subTest(failed=failed):
                s3 = {n: {"r_A": 0.9, "converged": n != failed} for n in ("h2", "saddle")}
                criteria = compare({"stage1": s1, "stage3": s3}, {})
                self.assertFalse(criteria["1_stationary_points"]["pass"])
                self.assertIn("incomplete", criteria["1_stationary_points"]["reason"])
                self.assertTrue(all(not c["pass"] for c in criteria.values()))

    def test_unconverged_optimisation_stops_the_run(self):
        import c10

        class R:
            success, fun, message = False, -1.0, "maxiter"

            def __init__(self, x):
                self.x = np.asarray(x, float)

        called = []
        saved = c10.optimise, c10.hessian_from_gradient
        c10.optimise = lambda fg, x0, log: R(x0)
        c10.hessian_from_gradient = lambda *a: called.append(1)
        try:
            res, snaps = {}, []
            with self.assertRaises(c10.EnergyError):
                c10.run(res, log=lambda s: None, save=lambda: snaps.append(1))
        finally:
            c10.optimise, c10.hessian_from_gradient = saved
        self.assertEqual(called, [])
        self.assertFalse(res["stage1"]["H2"]["converged"])
        self.assertEqual(len(snaps), 1)


if __name__ == "__main__":
    unittest.main()
