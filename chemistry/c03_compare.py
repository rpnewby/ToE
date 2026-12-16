"""Apply the C03 pre-registered comparisons (chemistry/C03-PREREGISTRATION.md) unchanged.

Reads a c03.py result and a held-out targets file; computes nothing about the atoms itself.
"""
import argparse
import json
from pathlib import Path
from c03 import CLOSURE_RATIO, closures

MAD_LIMIT_EV = 0.15
MAX_LIMIT_EV = 0.30


def compare(result, targets):
    computed = {int(z): v for z, v in result["ionisation_ev"].items()}
    empirical = {t["Z"]: t["ie_ev"] for t in targets["targets"]}
    empirical[targets["guard"]["Z"]] = targets["guard"]["ie_ev"]
    zs = range(1, 19)
    dev = {z: computed[z] - empirical[z] for z in zs}
    mad = sum(abs(d) for d in dev.values()) / len(dev)
    worst = max(zs, key=lambda z: abs(dev[z]))
    c_comp, c_emp = closures(computed, CLOSURE_RATIO), closures(empirical, CLOSURE_RATIO)
    spins = {z: {"computed_two_s": result["ground_two_s"][str(z)],
                 "nist_ground_level": next(t["ground_level"] for t in targets["targets"] if t["Z"] == z)}
             for z in zs}
    return {
        "schema": "TOE.CHEM.C03.COMPARISON.v1", "classification": "CONVENTIONAL_REFERENCE_ONLY",
        "criteria": {"mad_limit_ev": MAD_LIMIT_EV, "max_limit_ev": MAX_LIMIT_EV,
                     "closure_ratio": CLOSURE_RATIO},
        "deviation_ev": {str(z): dev[z] for z in zs},
        "mad_ev": mad, "max_abs_ev": abs(dev[worst]), "max_at_z": worst,
        "closures_computed": c_comp, "closures_empirical": c_emp,
        "pass": {"ie_mad": mad <= MAD_LIMIT_EV, "ie_max": abs(dev[worst]) <= MAX_LIMIT_EV,
                 "closures": c_comp == c_emp},
        "ground_spin_report": spins,
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--result", type=Path, required=True)
    p.add_argument("--targets", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    a = p.parse_args()
    out = compare(json.loads(a.result.read_text(encoding="utf-8")),
                  json.loads(a.targets.read_text(encoding="utf-8")))
    with a.output.open("x", encoding="utf-8") as f:
        json.dump(out, f, indent=2, allow_nan=False)
        f.write("\n")


if __name__ == "__main__":
    main()
