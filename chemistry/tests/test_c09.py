"""C09 logic tests: NumPy only, no PySCF; synthetic data only."""
import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import numpy as np

from c09 import (BOHR, butadiene_equal, ethylene_equal, homa, kekule_benzene, starts, structure)
from c09_compare import compare


class C09Tests(unittest.TestCase):
    def test_kekule_hexagon_closes_and_alternates(self):
        sym, x = kekule_benzene(1.34, 1.48)
        s = structure(sym, x.reshape(-1) / BOHR)
        self.assertEqual(len(s["cc_A"]), 6)
        self.assertEqual(sorted(round(d, 6) for d in s["cc_A"]), [1.34] * 3 + [1.48] * 3)
        np.testing.assert_allclose(s["ring_angles_deg"], [120.0] * 6, atol=1e-9)
        np.testing.assert_allclose(s["ch_A"], [1.09] * 6, atol=1e-9)

    def test_controls_have_equal_bonds(self):
        for f, ncc, nch in ((butadiene_equal, 3, 6), (ethylene_equal, 1, 4)):
            sym, x = f()
            s = structure(sym, x.reshape(-1) / BOHR)
            np.testing.assert_allclose(s["cc_A"], [1.40] * ncc, atol=1e-9)
            np.testing.assert_allclose(s["ch_A"], [1.09] * nch, atol=1e-9)
            self.assertLess(s["planarity_A"], 1e-9)

    def test_starts_seeded(self):
        a, b = starts(), starts()
        self.assertEqual({k: len(v[1]) for k, v in a.items()}, {"benzene": 6, "butadiene": 2, "ethylene": 1})
        for k in a:
            for x, y in zip(a[k][1], b[k][1]):
                np.testing.assert_array_equal(x, y)

    def test_homa(self):
        self.assertAlmostEqual(homa([1.388] * 6), 1.0)
        self.assertLess(homa([1.338, 1.457, 1.338]), 0.5)

    def _result(self):
        ring = {"cc_A": [1.391] * 6, "ch_A": [1.081] * 6, "planarity_A": 0.0, "ring_angles_deg": [120.0] * 6,
                "homa": 0.99, "cc_pairs": [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [0, 5]]}
        buta = {"cc_A": [1.34, 1.46, 1.34], "homa": 0.16, "cc_pairs": [[0, 1], [1, 2], [2, 3]]}
        run = lambda e: {"converged": True, "energy_mp2": e, "structure": ring}
        return {"dz": {"benzene": {"runs": [run(-231.0)] * 6, "internal_eigenvalues": [0.01] * 30},
                       "butadiene": {"runs": [run(-155.0)] * 2, "internal_eigenvalues": [0.01] * 24},
                       "ethylene": {"runs": [run(-78.0)], "internal_eigenvalues": [0.01] * 12}},
                "tz": {"benzene": {"converged": True, "structure": ring, "mayer_cc": [1.4] * 6},
                       "butadiene": {"converged": True, "structure": buta, "mayer_cc": [1.9, 1.1, 1.9]},
                       "ethylene": {"converged": True, "structure": {}}},
                "homodesmotic_kjmol": 90.0}

    def test_compare(self):
        ref = {"r_CC_A": {"value": 1.3914}, "r_CH_A": {"value": 1.0802}}
        res = self._result()
        out = compare(res, ref)
        self.assertTrue(out["all_pass"], out)
        res["tz"]["butadiene"]["mayer_cc"] = [1.5, 1.4, 1.5]
        self.assertFalse(compare(res, ref)["criteria"]["5b_electronic_mayer"]["pass"])
        res["homodesmotic_kjmol"] = -1.0
        self.assertFalse(compare(res, ref)["criteria"]["5c_energetic"]["pass"])
        self.assertFalse(compare({}, ref)["all_pass"])

    def test_missing_mayer_is_unavailable(self):
        ref = {"r_CC_A": {"value": 1.3914}, "r_CH_A": {"value": 1.0802}}
        res = self._result()
        del res["tz"]["butadiene"]["mayer_cc"]
        c = compare(res, ref)["criteria"]
        self.assertFalse(c["5b_electronic_mayer"]["pass"])
        self.assertIn("Mayer", c["5b_electronic_mayer"]["reason"])
        self.assertTrue(c["5a_structural_homa"]["pass"])
        self.assertTrue(c["3_symmetry"]["pass"])

    def test_run_checkpoints_each_stage(self):
        import c09

        class R:
            success, fun = True, -1.0

            def __init__(self, x):
                self.x = np.asarray(x, float)

        saved = c09.optimise, c09.hessian_internal, c09.mayer, c09.structure
        c09.optimise = lambda fg, x0, log: R(x0)
        c09.hessian_internal = lambda g, x: [0.1]
        c09.mayer = lambda *a: [1.0]
        c09.structure = lambda sym, x: {"cc_pairs": []}
        snaps = []
        try:
            res = {}
            c09.run(res, log=lambda s: None, save=lambda: snaps.append(len(str(res))))
        finally:
            c09.optimise, c09.hessian_internal, c09.mayer, c09.structure = saved
        # 9 starts, 3 Hessians, 3 cc-pVTZ structures and 3 Mayer results.
        self.assertEqual(len(snaps), 18)
        self.assertEqual(snaps, sorted(snaps))


if __name__ == "__main__":
    unittest.main()
