"""C03 logic tests. They need no PySCF and use synthetic numbers only, never targets."""
<<<<<<< HEAD
=======
import json
>>>>>>> origin/main
import sys
import unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
<<<<<<< HEAD
from c03 import closures, ionisation_energies, lowest, spin_candidates
=======
from c03 import closures, ionisation_energies, lowest, select_species, spin_candidates
>>>>>>> origin/main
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

<<<<<<< HEAD
=======
    def test_missing_ie_fails_every_criterion(self):
        # A missing IE away from any closure leaves both closure sets [2], yet nothing passes.
        ie = {z: 10.0 + z for z in range(1, 20)}
        ie[2], ie[3] = 30.0, 5.0
        result = {"ionisation_ev": {str(z): (None if z == 6 else v) for z, v in ie.items()},
                  "ground_two_s": {str(z): z % 2 for z in range(1, 20)}}
        targets = {"targets": [{"Z": z, "ie_ev": ie[z], "ground_level": "x"} for z in range(1, 19)],
                   "guard": {"Z": 19, "ie_ev": ie[19]}}
        out = compare(result, targets)
        self.assertEqual(out["closures_computed"], out["closures_empirical"])
        self.assertEqual(out["missing_z"], [6])
        self.assertFalse(any(out["pass"].values()))
        result["ionisation_ev"]["6"], result["ionisation_ev"]["19"] = ie[6], None
        self.assertFalse(compare(result, targets)["pass"]["closures"])   # the Z = 19 guard too

    def test_unconverged_sector_has_null_energy_and_is_skipped(self):
        sectors = [{"two_s": 0, "converged": False, "energy_hartree": None},
                   {"two_s": 2, "converged": True, "energy_hartree": -1.0}]
        best = select_species(sectors)
        self.assertEqual(best["two_s"], 2)
        self.assertEqual(best["sectors"], sectors)
        json.dumps(best, allow_nan=False)

    def test_no_converged_sector_gives_failure_record(self):
        sectors = [{"two_s": 1, "converged": False, "energy_hartree": None}]
        best = select_species(sectors)
        self.assertFalse(best["converged"])
        self.assertIsNone(best["energy_hartree"])
        self.assertEqual(best["sectors"], sectors)
        json.dumps(best, allow_nan=False)

    def test_unstable_uhf_sector_is_recorded_and_not_selected(self):
        import c03
        class FakeMF:
            converged = True
            def __init__(self, e):
                self.e_tot = e
            def spin_square(self):
                return (0.75, 2.0)
        def fake_uhf(z, charge, two_s):
            return (FakeMF(-2.0), False) if two_s == 1 else (FakeMF(-1.0), True)
        real = c03.uhf_sector
        c03.uhf_sector = fake_uhf
        try:
            best = c03.species_energy(1, 0)      # one electron: only 2S = 1, which is unstable
        finally:
            c03.uhf_sector = real
        self.assertFalse(best["converged"])
        self.assertIsNone(best["energy_hartree"])
        self.assertEqual(best["sectors"][0]["failure"], "UHF unstable after three restarts")
        json.dumps(best, allow_nan=False)

>>>>>>> origin/main

if __name__ == "__main__":
    unittest.main()
