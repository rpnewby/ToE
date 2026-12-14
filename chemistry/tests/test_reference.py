import hashlib
import json
import sys
import unittest
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from reference import baseline, candidate, validate_candidate


def toy():
    return {"units": "hartree", "source": {"object_id": "synthetic-test-only", "sha256": "0"*64,
                                         "premises": ["synthetic fixture, not GM"]},
            "h1": [[-1.0]], "h2": [[[[0.5]]]], "nelec": [1,1], "constant_energy_hartree": 0.1}


class HarnessTests(unittest.TestCase):
    def test_candidate_toy(self):
        raw=json.dumps(toy()).encode()
        result=candidate(raw)
        self.assertAlmostEqual(result["energy_hartree"], -1.4, places=10)
        self.assertEqual(result["input_sha256"], hashlib.sha256(raw).hexdigest())
        self.assertEqual(result["classification"], "CANDIDATE_NUMERICAL_EVIDENCE_UNVERIFIED_SOURCE")

    def test_rejects_missing_provenance_and_units(self):
        for key in ("source","units","constant_energy_hartree"):
            with self.subTest(key=key):
                d=toy()
                del d[key]
                with self.assertRaises(ValueError):
                    validate_candidate(d)

    def test_rejects_nonsymmetric_hamiltonian(self):
        d=toy()
        d["h1"]=[[0,1],[0,0]]
        d["h2"]=np.zeros((2,)*4).tolist()
        with self.assertRaises(ValueError):
            validate_candidate(d)

    def test_rejects_nonfinite(self):
        d=toy()
        d["h1"]=[[float("nan")]]
        with self.assertRaises(ValueError):
            validate_candidate(d)

    def test_rejects_invalid_spin_population(self):
        d=toy()
        d["nelec"]=[2,0]
        with self.assertRaises(ValueError):
            validate_candidate(d)

    def test_conventional_reference_control(self):
        r=baseline()
        self.assertEqual(r["classification"],"CONVENTIONAL_REFERENCE_ONLY")
        self.assertEqual(r["native_status"],"BLOCKED_NO_SOURCE_BOUND_PHYSICS_BRIDGE")
        # Variational limit for clamped-nucleus hydrogen; loose finite-basis check.
        self.assertGreaterEqual(r["C01"]["analytic_error_hartree"],-1e-9)
        self.assertLess(r["C01"]["analytic_error_hartree"],0.02)
        self.assertLess(r["C02"]["correlation_hartree"],0)
        self.assertLess(r["C04"]["grid_minimum"]["relative_to_two_atoms_hartree"],0)
        self.assertLess(r["C04"]["grid_minimum"]["energy_hartree"],
                        r["C04"]["H2_scan"][-1]["energy_hartree"])


if __name__ == "__main__":
    unittest.main()
