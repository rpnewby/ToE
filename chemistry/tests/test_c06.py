"""C06 logic tests. They need NumPy and SciPy but no PySCF, and use synthetic functions and
numbers only, never targets."""
import math
import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import numpy as np

from c06 import STARTS, bond_angle_deg, cartesian, gradient, hessian, optimise, start_points
from c06_compare import agreement, compare


class C06Tests(unittest.TestCase):
    def test_geometry(self):
        a, b, c = cartesian((1.0, 2.0, math.radians(90)))
        self.assertEqual(b, (0.0, 0.0, 0.0))
        self.assertAlmostEqual(math.dist(a, b), 1.0)
        self.assertAlmostEqual(math.dist(c, b), 2.0)
        self.assertAlmostEqual(math.dist(a, c), math.sqrt(5))

    def test_angle_folds(self):
        self.assertAlmostEqual(bond_angle_deg(math.radians(200)), 160.0)
        self.assertAlmostEqual(bond_angle_deg(math.radians(180)), 180.0)

    def test_starts_are_asymmetric_and_target_free(self):
        for name in STARTS:
            for r1, r2, t in start_points(name):
                self.assertAlmostEqual(r2 - r1, 0.02)
                self.assertGreater(t, 0)

    def test_finite_differences_on_a_quadratic(self):
        A = np.array([[2.0, 0.3, 0.1], [0.3, 1.5, 0.2], [0.1, 0.2, 0.8]])
        q0 = np.array([1.0, 1.1, 1.8])
        f = lambda q: 0.5 * (q - q0) @ A @ (q - q0)
        q = np.array([1.2, 0.9, 1.5])
        np.testing.assert_allclose(gradient(f, q), A @ (q - q0), atol=1e-8)
        np.testing.assert_allclose(hessian(f, q), A, atol=1e-5)

    def test_optimiser_finds_the_minimum(self):
        q0 = np.array([0.96, 0.96, math.radians(104)])
        f = lambda q: (q[0] - q0[0]) ** 2 + (q[1] - q0[1]) ** 2 + 0.1 * (q[2] - q0[2]) ** 2
        res = optimise(f, [0.85, 0.87, math.radians(70)], log=lambda s: None)
        np.testing.assert_allclose(res.x, q0, atol=1e-3)

    def test_agreement(self):
        run = lambda r1, r2, a, ok=True: {"converged": ok, "r1_A": r1, "r2_A": r2, "angle_deg": a}
        self.assertTrue(agreement([run(1.0, 1.0005, 100.0), run(1.001, 1.0, 100.2)])["pass"])
        self.assertFalse(agreement([run(1.0, 1.0, 100.0), run(1.0, 1.0, 101.0)])["pass"])
        self.assertFalse(agreement([run(1.0, 1.0, 100.0), run(1.0, 1.0, 100.0, False)])["pass"])

    def test_compare(self):
        low = {"r1_A": 1.0, "r2_A": 1.001, "angle_deg": 179.9, "hessian_eigenvalues": [0.1, 0.2, 0.5]}
        res = {"CO2": {"runs": [dict(low, converged=True)], "lowest": low}}
        ref = {"CO2_re_A": {"value": 1.003}}
        out = compare(res, ref)
        self.assertFalse(out["complete"])
        self.assertFalse(out["all_pass"])          # one molecule alone never passes C06
        self.assertTrue(all(x["pass"] for x in out["criteria"].values()))
        hlow = {"r1_A": 0.958, "r2_A": 0.958, "angle_deg": 104.4,
                "hessian_eigenvalues": [0.1, 0.2, 0.5]}
        res["H2O"] = {"runs": [dict(hlow, converged=True)], "lowest": hlow}
        ref.update({"H2O_re_A": {"value": 0.9578}, "H2O_angle_deg": {"value": 104.48}})
        both = compare(res, ref)
        self.assertTrue(both["complete"] and both["all_pass"])
        with self.assertRaises(ValueError):
            compare({}, ref)

    def test_failed_start_is_recorded(self):
        import c06
        calls = {"n": 0}
        def energy(name, q):
            calls["n"] += 1
            if q[0] > 2.0:
                raise RuntimeError("not converged")
            return (q[0] - 1.0) ** 2 + (q[1] - 1.0) ** 2 + 0.1 * (q[2] - 3.0) ** 2
        saved, saved_starts = c06.energy, c06.STARTS["CO2"]
        c06.energy, c06.STARTS["CO2"] = energy, {"r": (1.05, 2.5), "theta_deg": (170.0,)}
        try:
            out = c06.run("CO2", log=lambda s: None)
        finally:
            c06.energy, c06.STARTS["CO2"] = saved, saved_starts
        self.assertEqual([r["converged"] for r in out["runs"]], [True, False])
        self.assertIn("error", out["runs"][1])
        self.assertIsNotNone(out["lowest"]["hessian_eigenvalues"])
        self.assertFalse(agreement(out["runs"])["pass"])

    def test_no_converged_start(self):
        runs = [{"converged": False, "r1_A": 1.0, "r2_A": 1.0, "angle_deg": 100.0}]
        out = compare({"CO2": {"runs": runs, "lowest": None}}, {"CO2_re_A": {"value": 1.16}})
        self.assertFalse(out["all_pass"])
        self.assertEqual(sorted(out["criteria"]), ["CO2_1_agreement", "CO2_2_minimum",
                                                   "CO2_3_re", "CO2_4_linear"])


if __name__ == "__main__":
    unittest.main()
