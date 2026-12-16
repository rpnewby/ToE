"""C04 logic tests. They need no PySCF and use synthetic curves only, never targets."""
import math
import sys
import unittest
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from c04 import (HE2_GRID, H2_GRID, NUC_STEP, bound_levels, cbs, cbs_correlation, curve_minimum,
                 fit_tail, reduced_mass)


def morse(r, d, a, re):
    return d * (1 - np.exp(-a * (np.asarray(r) - re))) ** 2 - d


class C04LogicTests(unittest.TestCase):
    def test_cbs_correlation_exact_for_inverse_cube(self):
        # e_X = e_inf + A / X^3 is reproduced exactly.
        e_inf, amp = -0.04, 0.3
        self.assertAlmostEqual(cbs_correlation(e_inf + amp / 64, e_inf + amp / 125, 4, 5), e_inf,
                               places=14)

    def test_cbs_combines_scf_5z_and_extrapolated_correlation(self):
        vals = {"aug-cc-pvqz": (-1.0, -1.0 - 0.03 - 0.3 / 64),
                "aug-cc-pv5z": (-1.0, -1.0 - 0.03 - 0.3 / 125)}
        self.assertAlmostEqual(cbs(vals), -1.03, places=12)

    def test_morse_levels_match_exact(self):
        # H2-like Morse at the production H2 step; finite differences put each level within
        # 5e-7 hartree (0.1 cm^-1). Morse: E_v = w (v + 1/2) - w^2 (v + 1/2)^2 / (4 D) - D, w = a sqrt(2 D / mu).
        d, a, re, mu = 0.1745, 1.03, 1.4, 918.08
        r = H2_GRID
        levels = bound_levels(r, list(morse(r, d, a, re)), mu, 20.0, NUC_STEP["H2"], k=3)
        w = a * math.sqrt(2 * d / mu)
        for v in range(2):          # the levels C04 uses: D_0 and the fundamental
            exact = w * (v + 0.5) - w ** 2 * (v + 0.5) ** 2 / (4 * d) - d
            self.assertAlmostEqual(levels[v], exact, delta=5e-7)

    def test_unbound_curve_has_no_levels(self):
        r = np.linspace(2.0, 20.0, 200)
        v = list(0.01 * np.exp(-np.asarray(r)))
        self.assertEqual(bound_levels(list(r), v, 1000.0, 40.0, 0.01, k=2), [])

    def test_tail_fit_recovers_coefficients(self):
        r = np.linspace(9.0, 14.0, 11)
        v = -1.46 / r ** 6 - 14.1 / r ** 8
        c6, c8 = fit_tail(r, v, 9.0, 14.0)
        self.assertAlmostEqual(c6, 1.46, places=6)
        self.assertAlmostEqual(c8, 14.1, places=4)

    def test_curve_minimum_of_parabola(self):
        r = np.linspace(4.0, 8.0, 41)
        rm, vm = curve_minimum(list(r), list((r - 5.63) ** 2 - 3e-5))
        self.assertAlmostEqual(rm, 5.63, places=5)
        self.assertAlmostEqual(vm, -3e-5, places=8)

    def test_reduced_mass(self):
        self.assertAlmostEqual(reduced_mass(2.0, 2.0), 1.0)

    def test_grids_sorted_and_cover_regions(self):
        for g, lo, hi in [(H2_GRID, 0.4, 14.0), (HE2_GRID, 4.0, 14.0)]:
            self.assertEqual(g, sorted(set(g)))
            self.assertEqual((g[0], g[-1]), (lo, hi))


if __name__ == "__main__":
    unittest.main()
