"""C03 logic tests. They need no PySCF and use synthetic numbers only, never targets."""
import sys
import unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from c03 import closures, ionisation_energies, lowest, spin_candidates
from c03_compare import compare


class C03LogicTests(unittest.TestCase):
    def test_spin_candidates_parity_and_cap(self):
        self.assertEqual(spin_candidates(1), [1])
        self.assertEqual(spin_candidates(2), [0, 2])
        self.assertEqual(spin_candidates(7), [1, 3, 5])
        self.assertEqual(spin_candidates(10), [0, 2, 4, 6])
        self.assertEqual(spin_candidates(0), [0])

    def test_lowest_ignores_unconverged(self):
        rs = [{"energy_hartree": -2.0, "converged": False},
              {"energy_hartree": -1.0, "converged": True},
              {"energy_hartree": float("nan"), "converged": True}]
        self.assertEqual(lowest(rs)["energy_hartree"], -1.0)
        with self.assertRaises(RuntimeError):
            lowest([{"energy_hartree": -1.0, "converged": False}])

    def test_ionisation_difference(self):
        self.assertEqual(ionisation_energies({1: -0.5}, {1: 0.0}), {1: 0.5})

    def test_closure_detector_synthetic(self):
        ie = {1: 10.0, 2: 20.0, 3: 5.0, 4: 8.0, 5: 7.0}
        self.assertEqual(closures(ie), [2])          # 5 < 0.5 * 20; 7 > 0.5 * 8
        self.assertEqual(closures({1: 10.0}), [])    # no Z + 1, no decision

    def test_detector_needs_no_labels(self):
        # A flat sequence has no closures; the rule reads only the numbers.
        self.assertEqual(closures({z: 10.0 for z in range(1, 20)}), [])

    def test_compare_synthetic(self):
        ie = {z: 10.0 + z for z in range(1, 20)}
        ie[2], ie[3] = 30.0, 5.0
        result = {"ionisation_ev": {str(z): v + 0.1 for z, v in ie.items()},
                  "ground_two_s": {str(z): z % 2 for z in range(1, 20)}}
        targets = {"targets": [{"Z": z, "ie_ev": ie[z], "ground_level": "x"} for z in range(1, 19)],
                   "guard": {"Z": 19, "ie_ev": ie[19]}}
        out = compare(result, targets)
        self.assertAlmostEqual(out["mad_ev"], 0.1)
        self.assertEqual(out["closures_computed"], [2])
        self.assertEqual(out["closures_empirical"], [2])
        self.assertTrue(all(out["pass"].values()))


if __name__ == "__main__":
    unittest.main()
