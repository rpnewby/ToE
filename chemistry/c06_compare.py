"""C06 comparison: implements the criteria of chemistry/C06-PREREGISTRATION.md unchanged.

Inputs: the c06.py result(s) and a reference file (schema TOE.CHEM.C06.REF.v1) ingested
separately, never read by c06.py.
"""
import argparse
import json
from pathlib import Path

SPREAD_R_A = 0.002       # all runs of one molecule agree in each bond length to this
SPREAD_ANGLE_DEG = 0.5   # and in the angle to this
TOL_R_A = 0.005
TOL_ANGLE_DEG = 1.0
LINEAR_MIN_DEG = 179.0


def agreement(runs):
    ok = [r for r in runs if r["converged"]]
    if len(ok) != len(runs) or not ok:
        return {"all_converged": False, "pass": False, "n_runs": len(runs), "n_converged": len(ok)}
    rs = [x for r in ok for x in (r["r1_A"], r["r2_A"])]
    angles = [r["angle_deg"] for r in ok]
    spread_r = max(rs) - min(rs)
    spread_a = max(angles) - min(angles)
    return {"all_converged": True, "n_runs": len(runs), "spread_r_A": spread_r,
            "spread_angle_deg": spread_a,
            "pass": spread_r <= SPREAD_R_A and spread_a <= SPREAD_ANGLE_DEG}


def is_minimum(lowest):
    ev = lowest["hessian_eigenvalues"]
    if ev is None:
        return {"hessian_eigenvalues": None, "pass": False, "reason": "Hessian not evaluated"}
    return {"hessian_eigenvalues": ev, "pass": all(x > 0 for x in ev)}


def compare(res, ref):
    if not any(m in res for m in ("H2O", "CO2")):
        raise ValueError("no result supplied: nothing was compared")
    c = {}
    missing = [m for m in ("H2O", "CO2") if m not in res]
    for m in ("H2O", "CO2"):
        if m not in res:
            continue
        d = res[m]
        low = d["lowest"]
        c[f"{m}_1_agreement"] = agreement(d["runs"])
        if low is None:
            # Amendment 1: no start converged, so criteria 2-4 are unavailable and fail.
            for k in ("2_minimum", "3_re", "4_angle" if m == "H2O" else "4_linear"):
                c[f"{m}_{k}"] = {"pass": False, "reason": "no start converged"}
            continue
        r = (low["r1_A"] + low["r2_A"]) / 2
        c[f"{m}_2_minimum"] = is_minimum(low)
        refr = ref[f"{m}_re_A"]["value"]
        c[f"{m}_3_re"] = {"computed_A": r, "reference_A": refr, "deviation_A": r - refr,
                          "tolerance_A": TOL_R_A, "pass": abs(r - refr) <= TOL_R_A}
        if m == "H2O":
            refa = ref["H2O_angle_deg"]["value"]
            a = low["angle_deg"]
            c["H2O_4_angle"] = {"computed_deg": a, "reference_deg": refa, "deviation_deg": a - refa,
                                "tolerance_deg": TOL_ANGLE_DEG, "pass": abs(a - refa) <= TOL_ANGLE_DEG}
        else:
            c["CO2_4_linear"] = {"computed_deg": low["angle_deg"], "minimum_deg": LINEAR_MIN_DEG,
                                 "pass": low["angle_deg"] >= LINEAR_MIN_DEG}
    # Amendment 1: C06 passes only when both molecules were compared (all eight criteria).
    return {"schema": "TOE.CHEM.C06.COMPARISON.v1", "criteria": c, "missing": missing,
            "complete": not missing,
            "all_pass": not missing and all(x["pass"] for x in c.values())}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--result", nargs="+", required=True)
    ap.add_argument("--ref", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    res = {}
    for p in a.result:
        d = json.loads(Path(p).read_text())
        res.update({m: d[m] for m in ("H2O", "CO2") if m in d})
    out = compare(res, json.loads(Path(a.ref).read_text()))
    Path(a.out).write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
