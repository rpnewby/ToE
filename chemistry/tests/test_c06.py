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
        self.assertTrue(out["all_pass"])
        with self.assertRaises(ValueError):
            compare({}, ref)


if __name__ == "__main__":
    unittest.main()
