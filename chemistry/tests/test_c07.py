"""C07 logic tests: NumPy and SciPy only, no PySCF; synthetic data only."""
import itertools
import math
import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import numpy as np

import c07
from c07 import BOHR, geometry, hessian_internal, internal_basis, starts
from c07_compare import TETRAHEDRAL_DEG, agreement, compare


def tetra(r=1.09):
    v = np.array([[1, 1, 1], [-1, -1, 1], [-1, 1, -1], [1, -1, -1]]) / math.sqrt(3) * r
    return np.vstack([np.zeros(3), v]) / BOHR


class C07Tests(unittest.TestCase):
    def test_starts_are_seeded_and_spread(self):
        for name in ("NH3", "CH4"):
            a, b = starts(name), starts(name)
            self.assertEqual(len(a), 8)
            for (k1, x1), (k2, x2) in zip(a, b):
                np.testing.assert_array_equal(x1, x2)
            for _, x in a:
                h = x.reshape(-1, 3)[1:] * BOHR
                self.assertGreaterEqual(min(np.linalg.norm(p - q) for p, q in itertools.combinations(h, 2)), 1.0)

    def test_geometry_of_tetrahedron(self):
        g = geometry(tetra())
        self.assertAlmostEqual(g["bonds_A"][0], 1.09)
        for a in g["angles_deg"]:
            self.assertAlmostEqual(a, TETRAHEDRAL_DEG, places=6)

    def test_internal_basis(self):
        x = tetra()
        V = internal_basis(x)
        self.assertEqual(V.shape, (15, 9))
        np.testing.assert_allclose(V.T @ V, np.eye(9), atol=1e-10)
        t = np.tile([1.0, 0, 0], 5)
        np.testing.assert_allclose(V.T @ t, 0, atol=1e-10)

    def test_hessian_of_pair_potential_is_positive(self):
        x0 = tetra()
        pairs = list(itertools.combinations(range(5), 2))
        d0 = {p: np.linalg.norm(x0.reshape(-1, 3)[p[0]] - x0.reshape(-1, 3)[p[1]]) for p in pairs}
        def grad(x):
            xyz = x.reshape(-1, 3); g = np.zeros_like(xyz)
            for i, j in pairs:
                d = xyz[i] - xyz[j]; r = np.linalg.norm(d)
                f = 2 * (r - d0[(i, j)]) * d / r
                g[i] += f; g[j] -= f
            return g.reshape(-1)
        ev = hessian_internal(grad, x0.reshape(-1))
        self.assertEqual(len(ev), 9)
        self.assertTrue(all(v > 1e-6 for v in ev))

    def test_failed_start_recorded(self):
        calls = {"n": 0}
        def fake(name, x):
            calls["n"] += 1
            if calls["n"] == 1:
                raise c07.EnergyError("not converged")
            x = np.asarray(x); return float(x @ x), 2 * x
        saved = c07.energy_gradient
        c07.energy_gradient = fake
        try:
            out = c07.run("CH4", log=lambda s: None)
        finally:
            c07.energy_gradient = saved
        self.assertFalse(out["runs"][0]["converged"])
        self.assertTrue(all(r["converged"] for r in out["runs"][1:]))
        self.assertFalse(agreement(out["runs"])["pass"])

    def test_compare(self):
        g = geometry(tetra())
        low = {"geometry": g, "energy_hartree": -40.0, "hessian_internal_eigenvalues": [0.1] * 9}
        run = dict(low, converged=True)
        ref = {"CH4_re_A": {"value": 1.087}}
        out = compare({"CH4": {"runs": [run, run], "lowest": low}}, ref)
        self.assertTrue(all(v["pass"] for v in out["criteria"].values()))
        self.assertFalse(out["complete"])
        self.assertFalse(out["all_pass"])
        with self.assertRaises(ValueError):
            compare({}, ref)


if __name__ == "__main__":
    unittest.main()
