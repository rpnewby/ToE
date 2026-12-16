"""C05 logic tests. They need NumPy and SciPy (as pinned for the chemistry environment) but no
PySCF, and use synthetic numbers only, never targets."""
import math
import sys
import unittest
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from c05 import GRIDS, HEAVY, four_point_derivative, vibrational_average, vibrational_ground
from c05_compare import compare


class C05LogicTests(unittest.TestCase):
    def test_four_point_derivative_exact_for_quartic(self):
        f = lambda x: 3.0 - 2.5 * x + 0.7 * x ** 2 - 1.1 * x ** 3 + 0.4 * x ** 4
        h = 0.002
        d = four_point_derivative(f(-2 * h), f(-h), f(h), f(2 * h), h)
        self.assertAlmostEqual(d, -2.5, places=9)

    def test_harmonic_ground_state_and_average(self):
        # V = k/2 (R - 3)^2: E0 = w/2, <R> = 3, <(R - 3)^2> = 1 / (2 mu w).
        mu, k = 1500.0, 0.06
        w = math.sqrt(k / mu)
        r = list(np.linspace(1.4, 4.6, 65))   # seven ground-state widths either side
        e0, grid, psi = vibrational_ground(r, [0.5 * k * (x - 3) ** 2 for x in r], mu)
        self.assertAlmostEqual(e0, 0.5 * w, delta=1e-7)
        self.assertAlmostEqual(vibrational_average(r, r, grid, psi), 3.0, places=6)
        self.assertAlmostEqual(vibrational_average(r, [(x - 3) ** 2 for x in r], grid, psi),
                               1 / (2 * mu * w), delta=1e-5)

    def test_heavy_atoms(self):
        # Amendment 1: "HF"[:-1] is "H", which computed H2; the heavy atom is now named.
        self.assertEqual(HEAVY, {"LiH": "Li", "HF": "F"})
        self.assertEqual(set(HEAVY), set(GRIDS))

    def test_grids_sorted(self):
        for g in GRIDS.values():
            self.assertEqual(g, sorted(set(g)))

    def test_narrow_box_is_detected(self):
        # A box only 3.5 widths wide shifts the level by about 1%: why the grids are wide.
        mu, k = 1500.0, 0.06
        w = math.sqrt(k / mu)
        r = list(np.linspace(2.2, 3.8, 33))
        e0, _, _ = vibrational_ground(r, [0.5 * k * (x - 3) ** 2 for x in r], mu)
        self.assertGreater(e0 - 0.5 * w, 1e-5)

    def test_compare_criteria(self):
        units = {"au_to_debye": 2.5, "bohr_to_angstrom": 0.5}
        res = {"units": units,
               "LiH": {"dipole_z_v0_au": -2.0, "r_e_bohr": 3.0},
               "HF": {"dipole_z_v0_au": 0.6, "r_e_bohr": 1.8}}
        ref = {"LiH_dipole_D": {"value": 5.02}, "HF_dipole_D": {"value": 1.58},
               "LiH_re_A": {"value": 1.503}, "HF_re_A": {"value": 0.92},
               "LiH_H_end": {"value": "negative"}, "HF_H_end": {"value": "positive"}}
        c = compare(res, ref)["criteria"]
        self.assertTrue(c["1_polarity"]["pass"])
        self.assertTrue(c["2_LiH_dipole"]["pass"])        # 5.00 vs 5.02
        self.assertFalse(c["3_HF_dipole"]["pass"])        # 1.50 vs 1.58
        self.assertTrue(c["4_LiH_re"]["pass"])            # 1.500 vs 1.503
        self.assertFalse(c["5_HF_re"]["pass"])            # 0.900 vs 0.920
        res["HF"]["dipole_z_v0_au"] = -0.6
        self.assertFalse(compare(res, ref)["criteria"]["1_polarity"]["pass"])


if __name__ == "__main__":
    unittest.main()
