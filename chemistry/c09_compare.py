"""C09 comparison: implements the criteria of chemistry/C09-PREREGISTRATION.md unchanged."""
import argparse
import json
from pathlib import Path

E_SPREAD = 1e-6        # Eh
CC_SPREAD = 0.001      # A
SYM_TOL = 0.001        # A
ANGLE_TOL = 0.1        # deg
TOL_R = 0.005          # A
HOMA_AROMATIC, HOMA_CONTROL = 0.9, 0.5
MAYER_SPREAD, MAYER_ALT = 0.01, 0.3
N_INTERNAL = {"benzene": 30, "butadiene": 24, "ethylene": 12}


def unavailable(why):
    return {"pass": False, "reason": why}


def spread(xs):
    return max(xs) - min(xs)


def compare(res, ref):
    c = {}
    dz, tz = res.get("dz", {}), res.get("tz", {})
    runs = dz.get("benzene", {}).get("runs", [])
    others = [r for m in ("butadiene", "ethylene") for r in dz.get(m, {}).get("runs", [])]
    if len(runs) != 6:
        c["1_agreement"] = unavailable("benzene runs missing")
    else:
        ok = all(r.get("converged") for r in runs + others) and len(others) == 3
        e = [r["energy_mp2"] for r in runs if r.get("converged")]
        cc = [max(r["structure"]["cc_A"]) for r in runs if r.get("converged")]
        c["1_agreement"] = {"all_converged": ok, "spread_E_h": spread(e) if e else None,
                            "spread_cc_A": spread(cc) if cc else None,
                            "pass": ok and spread(e) <= E_SPREAD and spread(cc) <= CC_SPREAD}
    ev = {m: dz.get(m, {}).get("internal_eigenvalues") for m in N_INTERNAL}
    if any(v is None for v in ev.values()) or any(m not in tz for m in N_INTERNAL):
        c["2_minimum"] = unavailable("Hessians or cc-pVTZ structures missing")
    else:
        ok = all(len(ev[m]) == n and min(ev[m]) > 0 for m, n in N_INTERNAL.items())
        tzc = all(tz[m]["converged"] for m in N_INTERNAL)
        c["2_minimum"] = {"smallest_eigenvalue": {m: min(v) for m, v in ev.items()},
                          "tz_converged": tzc, "pass": ok and tzc}
    b = tz.get("benzene")
    if not b:
        c["3_symmetry"] = unavailable("benzene cc-pVTZ structure missing")
        c["4_bond_lengths"] = unavailable("benzene cc-pVTZ structure missing")
    else:
        s = b["structure"]
        ang = max(abs(a - 120.0) for a in s["ring_angles_deg"]) if s["ring_angles_deg"] else None
        ok = (len(s["cc_A"]) == 6 and len(s["ch_A"]) == 6 and len(s["ring_angles_deg"]) == 6)
        c["3_symmetry"] = {"spread_cc_A": spread(s["cc_A"]), "spread_ch_A": spread(s["ch_A"]),
                           "planarity_A": s["planarity_A"], "max_angle_dev_deg": ang,
                           "pass": ok and spread(s["cc_A"]) <= SYM_TOL and spread(s["ch_A"]) <= SYM_TOL
                           and s["planarity_A"] <= SYM_TOL and ang <= ANGLE_TOL}
        rcc, rch = sum(s["cc_A"]) / len(s["cc_A"]), sum(s["ch_A"]) / len(s["ch_A"])
        ref_cc, ref_ch = ref["r_CC_A"]["value"], ref["r_CH_A"]["value"]
        c["4_bond_lengths"] = {"r_CC_A": rcc, "ref_CC_A": ref_cc, "dev_CC_A": rcc - ref_cc,
                               "r_CH_A": rch, "ref_CH_A": ref_ch, "dev_CH_A": rch - ref_ch,
                               "pass": abs(rcc - ref_cc) <= TOL_R and abs(rch - ref_ch) <= TOL_R}
    d = tz.get("butadiene")
    if not b or not d:
        c["5a_structural_homa"] = unavailable("cc-pVTZ structures missing")
    else:
        hb, hd = b["structure"]["homa"], d["structure"]["homa"]
        c["5a_structural_homa"] = {"benzene": hb, "butadiene": hd,
                                   "pass": hb >= HOMA_AROMATIC and hd <= HOMA_CONTROL}
    if not b or not d or "mayer_cc" not in b or "mayer_cc" not in d:
        # Amendment 1: a structure can be stored before its Mayer calculation fails.
        c["5b_electronic_mayer"] = unavailable("Mayer bond orders missing")
    else:
        mb = b["mayer_cc"]
        pairs, md = d["structure"]["cc_pairs"], d["mayer_cc"]
        deg = {}
        for i, j in pairs:
            deg[i] = deg.get(i, 0) + 1
            deg[j] = deg.get(j, 0) + 1
        term = [m for (i, j), m in zip(pairs, md) if min(deg[i], deg[j]) == 1]
        cent = [m for (i, j), m in zip(pairs, md) if min(deg[i], deg[j]) == 2]
        alt = sum(term) / len(term) - sum(cent) / len(cent) if term and cent else None
        c["5b_electronic_mayer"] = {"benzene": mb, "benzene_spread": spread(mb), "butadiene": md,
                                    "butadiene_alternation": alt,
                                    "pass": len(mb) == 6 and spread(mb) <= MAYER_SPREAD
                                    and alt is not None and alt >= MAYER_ALT}
    h = res.get("homodesmotic_kjmol")
    c["5c_energetic"] = unavailable("energies missing") if h is None else {"homodesmotic_kjmol": h, "pass": h > 0}
    return {"schema": "TOE.CHEM.C09.COMPARISON.v1", "criteria": c,
            "all_pass": all(v["pass"] for v in c.values())}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--result", required=True)
    ap.add_argument("--ref", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    out = compare(json.loads(Path(a.result).read_text()), json.loads(Path(a.ref).read_text()))
    Path(a.out).write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
