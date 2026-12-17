"""C10 comparison: implements the criteria of chemistry/C10-PREREGISTRATION.md unchanged.

The reference file (JSON) is ingested after the run:
  {"dH298_kJmol": {"R1": .., "R2": .., "R3": .., "R4": .., "R5": ..},   # from ATcT
   "barrier_kJmol": .., "saddle_r_A": ..,                                # Peterson et al. 1994
   "rate_D_H2": {"A_cm3_s": .., "Ea_over_R_K": ..},                      # measured Arrhenius fit
   "sources": {...}}
"""
import argparse
import json
import math
from pathlib import Path

from c10 import RATE_TEMPERATURES, REACTIONS, SPECIES

TOL_DH = 4.2          # kJ/mol, per reaction
TOL_BARRIER = 0.4     # kJ/mol
TOL_SADDLE_R = 0.003  # A
RATE_FACTOR = 2.0
N_INTERNAL = {n: 3 * len(SPECIES[n][0]) - (5 if len(SPECIES[n][0]) == 2 or n == "CO2" else 6)
              for n in SPECIES}


def unavailable(why):
    return {"pass": False, "reason": why}


def _ref(ref, *keys):
    """A reference number, or None when the reference file lacks it."""
    v = ref
    for k in keys:
        if not isinstance(v, dict) or v.get(k) is None:
            return None
        v = v[k]
    return v


def compare(res, ref):
    c = {}
    s1, s3 = res.get("stage1", {}), res.get("stage3")
    if (set(s1) != set(SPECIES) or not s3
            or not s3.get("h2", {}).get("wavenumbers")
            or not s3.get("saddle", {}).get("wavenumbers_HHH")):
        c["1_stationary_points"] = unavailable("stage 1 or stage 3 incomplete")
    else:
        mins = {n: {"converged": s1[n]["converged"], "n_modes": len(s1[n]["wavenumbers"]),
                    "lowest_cm": min(s1[n]["wavenumbers"])} for n in SPECIES}
        ok = all(m["converged"] and m["n_modes"] == N_INTERNAL[n] and m["lowest_cm"] > 0
                 for n, m in mins.items())
        h2 = s3["h2"]["wavenumbers"]
        sad = s3["saddle"]["wavenumbers_HHH"]
        n_neg = sum(1 for w in sad if w < 0)
        ok3 = (s3["h2"]["converged"] and s3["saddle"]["converged"] and len(h2) == 1 and h2[0] > 0
               and len(sad) == 4 and n_neg == 1)
        c["1_stationary_points"] = {"minima": mins, "saddle_wavenumbers": sad,
                                    "saddle_negative_modes": n_neg, "pass": ok and ok3}
    ref_barrier, ref_r = _ref(ref, "barrier_kJmol"), _ref(ref, "saddle_r_A")
    saddle_r = ((s3 or {}).get("saddle") or {}).get("r_A")
    if "stage4" not in res:
        c["2_barrier"] = unavailable("stage 4 missing")
    elif saddle_r is None:
        c["2_barrier"] = unavailable("saddle structure missing")
    elif ref_barrier is None or ref_r is None:
        c["2_barrier"] = unavailable("reference barrier or saddle distance missing")
    else:
        dv = res["stage4"]["barrier_kJmol"] - ref_barrier
        dr = saddle_r - ref_r
        c["2_barrier"] = {"barrier_kJmol": res["stage4"]["barrier_kJmol"], "delta_kJmol": dv,
                          "saddle_r_A": saddle_r, "delta_r_A": dr,
                          "pass": abs(dv) <= TOL_BARRIER and abs(dr) <= TOL_SADDLE_R}
    d = res.get("derived")
    if not d or set(d.get("reactions", {})) != set(REACTIONS):
        c["3_reaction_enthalpies"] = unavailable("derived enthalpies missing")
    elif any(_ref(ref, "dH298_kJmol", r) is None for r in REACTIONS):
        c["3_reaction_enthalpies"] = unavailable("reference enthalpies missing")
    else:
        per = {r: {"computed": d["reactions"][r]["dH298_kJmol"],
                   "delta": d["reactions"][r]["dH298_kJmol"] - ref["dH298_kJmol"][r]}
               for r in REACTIONS}
        for r in per:
            per[r]["pass"] = abs(per[r]["delta"]) <= TOL_DH
        c["3_reaction_enthalpies"] = {"reactions": per, "pass": all(p["pass"] for p in per.values())}
    rates = (d or {}).get("rate_D_H2", {})
    if len(rates) != len(RATE_TEMPERATURES):
        c["4_rate"] = unavailable("rate constants missing")
    elif _ref(ref, "rate_D_H2", "A_cm3_s") is None or _ref(ref, "rate_D_H2", "Ea_over_R_K") is None:
        c["4_rate"] = unavailable("reference rate fit missing")
    else:
        a, b = ref["rate_D_H2"]["A_cm3_s"], ref["rate_D_H2"]["Ea_over_R_K"]
        per = {}
        for T in RATE_TEMPERATURES:
            k = rates[str(T)]["k_cm3_s"]
            k_exp = a * math.exp(-b / T)
            per[str(T)] = {"computed": k, "measured_fit": k_exp, "ratio": k / k_exp,
                           "pass": 1 / RATE_FACTOR <= k / k_exp <= RATE_FACTOR}
        c["4_rate"] = {"temperatures": per, "pass": all(p["pass"] for p in per.values())}
    return c


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("result")
    ap.add_argument("reference")
    ap.add_argument("--out")
    a = ap.parse_args()
    res = json.loads(Path(a.result).read_text(encoding="utf-8"))
    ref = json.loads(Path(a.reference).read_text(encoding="utf-8"))
    c = compare(res, ref)
    text = json.dumps({"criteria": c, "passed": all(v["pass"] for v in c.values())}, indent=1)
    if a.out:
        Path(a.out).write_text(text, encoding="utf-8")
    print(text)


if __name__ == "__main__":
    main()
