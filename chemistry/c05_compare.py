"""C05 comparison: computed LiH and HF observables against the pre-registered references.

Implements criteria 1 to 5 of chemistry/C05-PREREGISTRATION.md unchanged. Inputs: the c05.py
result (both molecules) and a reference file (schema TOE.CHEM.C05.REF.v1) ingested separately.
"""
import argparse
import json
from pathlib import Path

TOL_DIPOLE_D = 0.05
TOL_RE_A = 0.005


def h_end(mu_z):
    """Orientation: heavy atom at the origin, H at +z; mu_z > 0 means the H end is positive."""
    return "positive" if mu_z > 0 else "negative"


def compare(res, ref):
    u = res["units"]
    out = {"schema": "TOE.CHEM.C05.COMPARISON.v1", "criteria": {}}
    c = out["criteria"]
    ends = {m: h_end(res[m]["dipole_z_v0_au"]) for m in ("LiH", "HF")}
    c["1_polarity"] = {"computed_H_end": ends,
                       "reference_H_end": {m: ref[f"{m}_H_end"]["value"] for m in ("LiH", "HF")},
                       "pass": all(ends[m] == ref[f"{m}_H_end"]["value"] for m in ("LiH", "HF"))}
    for key, m in (("2_LiH_dipole", "LiH"), ("3_HF_dipole", "HF")):
        comp = abs(res[m]["dipole_z_v0_au"]) * u["au_to_debye"]
        refv = ref[f"{m}_dipole_D"]["value"]
        c[key] = {"computed_D": comp, "reference_D": refv, "deviation_D": comp - refv,
                  "tolerance_D": TOL_DIPOLE_D, "pass": abs(comp - refv) <= TOL_DIPOLE_D}
    for key, m in (("4_LiH_re", "LiH"), ("5_HF_re", "HF")):
        comp = res[m]["r_e_bohr"] * u["bohr_to_angstrom"]
        refv = ref[f"{m}_re_A"]["value"]
        c[key] = {"computed_A": comp, "reference_A": refv, "deviation_A": comp - refv,
                  "tolerance_A": TOL_RE_A, "pass": abs(comp - refv) <= TOL_RE_A}
    out["all_pass"] = all(x["pass"] for x in c.values())
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--result", nargs="+", required=True, help="c05.py result file(s)")
    ap.add_argument("--ref", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    res = {}
    for p in a.result:
        d = json.loads(Path(p).read_text())
        res["units"] = d["units"]
        res.update({m: d[m] for m in ("LiH", "HF") if m in d})
    out = compare(res, json.loads(Path(a.ref).read_text()))
    Path(a.out).write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
