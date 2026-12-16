"""C08 comparison: implements the criteria of chemistry/C08-PREREGISTRATION.md unchanged."""
import argparse
import json
from pathlib import Path

ASYMPTOTE_FRACTION = 0.05   # |E_int| at the last scan point below 5% of |E_int| at the minimum
CBS_CP_GAP_KJMOL = 0.3
TOL_D0_KJMOL = 1.0
BASES = ("aug-cc-pvdz", "aug-cc-pvtz", "aug-cc-pvqz")
SCAN_A = (0.0, 0.5, 1.0, 2.0, 4.0, 7.0)   # the registered shifts (c08.py); +7 A is the endpoint


def unavailable(why):
    return {"pass": False, "reason": why}


def compare(res, ref):
    c = {}
    mono, dim = res.get("monomer"), res.get("dimer")
    if not mono or not dim:
        c["1_minimum"] = unavailable("monomer or dimer geometry missing")
    elif "internal_eigenvalues" not in mono or "internal_eigenvalues" not in dim:
        # Amendment 3: a structure kept without its Hessian cannot show it is a minimum.
        c["1_minimum"] = unavailable("monomer or dimer Hessian missing")
    else:
        evd, evm = dim["internal_eigenvalues"], mono["internal_eigenvalues"]
        conv = bool(mono.get("converged")) and bool(dim.get("converged"))
        c["1_minimum"] = {"dimer_eigenvalues": evd, "monomer_eigenvalues": evm,
                          "dimer_harmonic_cm": dim["harmonic_cm"], "optimisations_converged": conv,
                          "pass": conv and len(evd) == 12 and len(evm) == 3 and all(v > 0 for v in evd + evm)}
    scan = res.get("scan")
    if not scan:
        c["2_dissociation"] = unavailable("scan missing")
    elif tuple(p.get("shift_A") for p in scan) != SCAN_A:
        # Amendment 2: a scan stopped early keeps its points, but its last point is not the
        # registered +7 A endpoint, so the criterion cannot be met.
        c["2_dissociation"] = {**unavailable("scan incomplete: not every registered shift was computed"),
                               "shifts_A": [p.get("shift_A") for p in scan],
                               "eint_cp_kjmol": [p.get("eint_cp_kjmol") for p in scan]}
    else:
        e = [p["eint_cp_kjmol"] for p in scan]
        mono_inc = all(b > a for a, b in zip(e, e[1:]))
        c["2_dissociation"] = {"eint_cp_kjmol": e, "R_OO_A": [p["R_OO_A"] for p in scan],
                               "monotone": mono_inc, "last_fraction": abs(e[-1]) / abs(e[0]) if e[0] else None,
                               "pass": mono_inc and e[0] < 0 and abs(e[-1]) < ASYMPTOTE_FRACTION * abs(e[0])}
    s = res.get("summary") or {}
    if "mp2_cbs_cp_kjmol" not in s:
        c["3_basis_control"] = unavailable("interaction energies missing")
    else:
        bsse = [abs(s[b]["mp2_unc_kjmol"] - s[b]["mp2_cp_kjmol"]) for b in BASES]
        gap = abs(s["mp2_cbs_cp_kjmol"] - s["mp2_cbs_unc_kjmol"])
        c["3_basis_control"] = {"bsse_mp2_kjmol": dict(zip(BASES, bsse)), "cbs_cp_unc_gap_kjmol": gap,
                                "pass": bsse[0] > bsse[1] > bsse[2] and gap <= CBS_CP_GAP_KJMOL}
    if "D0_kjmol" not in s:
        c["4_D0"] = unavailable("binding energies missing")
    else:
        d0, ref0 = s["D0_kjmol"], ref["D0_kjmol"]["value"]
        c["4_D0"] = {"computed_kjmol": d0, "reference_kjmol": ref0, "deviation_kjmol": d0 - ref0,
                     "De_kjmol": s["De_kjmol"], "delta_zpe_kjmol": s["delta_zpe_kjmol"],
                     "pass": abs(d0 - ref0) <= TOL_D0_KJMOL}
    return {"schema": "TOE.CHEM.C08.COMPARISON.v1", "criteria": c,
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
