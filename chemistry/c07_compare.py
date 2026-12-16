"""C07 comparison: implements the criteria of chemistry/C07-PREREGISTRATION.md unchanged."""
import argparse
import json
import math
from pathlib import Path

AGREE_R_A = 0.002
AGREE_ANGLE_DEG = 0.5
AGREE_E_H = 1e-6
SYM_R_A = 0.001
SYM_ANGLE_DEG = 0.2
TOL_R_A = 0.005
TOL_ANGLE_DEG = 1.0
PYRAMID_MIN_A = 0.1
TETRAHEDRAL_DEG = math.degrees(math.acos(-1 / 3))   # 109.4712..., geometry, not data
MOLS = ("NH3", "CH4")


def spread(xs):
    return max(xs) - min(xs)


def agreement(runs):
    ok = [r for r in runs if r["converged"]]
    if not runs or len(ok) != len(runs):
        return {"pass": False, "n_runs": len(runs), "n_converged": len(ok)}
    worst_r = max(spread([r["geometry"]["bonds_A"][k] for r in ok]) for k in range(len(ok[0]["geometry"]["bonds_A"])))
    worst_a = max(spread([r["geometry"]["angles_deg"][k] for r in ok]) for k in range(len(ok[0]["geometry"]["angles_deg"])))
    de = spread([r["energy_hartree"] for r in ok])
    return {"n_runs": len(runs), "spread_r_A": worst_r, "spread_angle_deg": worst_a, "spread_E_h": de,
            "pass": worst_r <= AGREE_R_A and worst_a <= AGREE_ANGLE_DEG and de <= AGREE_E_H}


def minimum(low):
    ev = low.get("hessian_internal_eigenvalues")
    if ev is None:
        return {"pass": False, "reason": "Hessian not evaluated"}
    return {"eigenvalues": ev, "pass": all(v > 0 for v in ev)}


def compare(res, ref):
    missing = [m for m in MOLS if m not in res]
    if len(missing) == len(MOLS):
        raise ValueError("no result supplied: nothing was compared")
    c = {}
    for m in MOLS:
        if m not in res:
            continue
        d, low = res[m], res[m]["lowest"]
        c[f"{m}_1_agreement"] = agreement(d["runs"])
        keys = ["2_minimum", "3_symmetry", "4_re"] + (["5_angle", "6_inversion_saddle"] if m == "NH3" else [])
        if low is None:
            for k in keys:
                c[f"{m}_{k}"] = {"pass": False, "reason": "no start converged"}
            continue
        g = low["geometry"]
        c[f"{m}_2_minimum"] = minimum(low)
        sr, sa = spread(g["bonds_A"]), spread(g["angles_deg"])
        sym = {"spread_r_A": sr, "spread_angle_deg": sa}
        ok = sr <= SYM_R_A and sa <= SYM_ANGLE_DEG
        if m == "CH4":
            dev = max(abs(a - TETRAHEDRAL_DEG) for a in g["angles_deg"])
            sym["max_dev_from_tetrahedral_deg"] = dev
            ok = ok and dev <= SYM_ANGLE_DEG
        else:
            sym["pyramid_height_A"] = g["pyramid_height_A"]
            ok = ok and g["pyramid_height_A"] > PYRAMID_MIN_A
        c[f"{m}_3_symmetry"] = dict(sym, **{"pass": ok})
        r = sum(g["bonds_A"]) / len(g["bonds_A"])
        refr = ref[f"{m}_re_A"]["value"]
        c[f"{m}_4_re"] = {"computed_A": r, "reference_A": refr, "deviation_A": r - refr,
                          "pass": abs(r - refr) <= TOL_R_A}
        if m == "NH3":
            a = sum(g["angles_deg"]) / 3
            refa = ref["NH3_angle_deg"]["value"]
            c["NH3_5_angle"] = {"computed_deg": a, "reference_deg": refa, "deviation_deg": a - refa,
                                "pass": abs(a - refa) <= TOL_ANGLE_DEG}
            p = d.get("planar") or {}
            ev = p.get("hessian_internal_eigenvalues")
            if not p.get("converged") or ev is None:
                c["NH3_6_inversion_saddle"] = {"pass": False, "reason": "planar point not obtained"}
            else:
                nneg = sum(v < 0 for v in ev)
                barrier = p["energy_hartree"] - low["energy_hartree"]
                c["NH3_6_inversion_saddle"] = {"negative_eigenvalues": nneg, "barrier_hartree": barrier,
                                               "pass": nneg == 1 and barrier > 0}
    return {"schema": "TOE.CHEM.C07.COMPARISON.v1", "criteria": c, "missing": missing,
            "complete": not missing, "all_pass": not missing and all(x["pass"] for x in c.values())}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--result", nargs="+", required=True)
    ap.add_argument("--ref", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    res = {}
    for p in a.result:
        d = json.loads(Path(p).read_text())
        res.update({m: d[m] for m in MOLS if m in d})
    out = compare(res, json.loads(Path(a.ref).read_text()))
    Path(a.out).write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
