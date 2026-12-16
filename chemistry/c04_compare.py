"""C04 comparison: computed H2 and He2 observables against the pre-registered references.

Implements criteria 1 to 5 of chemistry/C04-PREREGISTRATION.md unchanged. Inputs: the c04.py
result files and a reference file (schema TOE.CHEM.C04.REF.v1) ingested separately.
"""
import argparse
import json
from pathlib import Path

TOL_D0_CM = 15.0
TOL_NU01_CM = 10.0
TOL_RE_A = 0.002
BINDING_FACTOR = 3.0


def compare(h2, he2, ref):
    """Return the comparison record for the computed H2 and He2 results and the references."""
    out = {"schema": "TOE.CHEM.C04.COMPARISON.v1", "criteria": {}, "reported": {}}
    crit = out["criteria"]
    if h2 is not None:
        u = h2["units"]
        w = u["hartree_to_wavenumber"]
        d0 = h2["D_0_hartree"] * w
        nu = h2["nu_01_hartree"] * w
        re_a = h2["r_e_bohr"] * u["bohr_to_angstrom"]
        for key, comp, refv, tol, unit in [
                ("1_H2_D0", d0, ref["H2_D0_cm"]["value"], TOL_D0_CM, "cm^-1"),
                ("2_H2_fundamental", nu, ref["H2_nu01_cm"]["value"], TOL_NU01_CM, "cm^-1"),
                ("3_H2_re", re_a, ref["H2_re_A"]["value"], TOL_RE_A, "angstrom")]:
            dev = comp - refv
            crit[key] = {"computed": comp, "reference": refv, "deviation": dev, "tolerance": tol,
                         "unit": unit, "pass": abs(dev) <= tol}
        out["reported"]["H2_De_cm"] = h2["D_e_hartree"] * w
    if he2 is not None:
        u = he2["units"]
        to_nev = u["hartree_to_ev"] * 1e9
        levels = he2["isotopologues"]["4He2"]["bound_levels_hartree"]
        crit["4_He2_one_bound_level"] = {"computed_count": len(levels), "required": 1,
                                         "pass": len(levels) == 1}
        refb = ref["He2_binding_neV"]["value"]
        if levels:
            b = -levels[0] * to_nev
            ok = refb / BINDING_FACTOR <= b <= refb * BINDING_FACTOR
        else:
            b, ok = None, False
        crit["5_He2_binding"] = {"computed_neV": b, "reference_neV": refb,
                                 "window_neV": [refb / BINDING_FACTOR, refb * BINDING_FACTOR],
                                 "pass": ok}
        h2k = u["hartree_to_wavenumber"] / 0.6950348   # cm^-1 per kelvin (CODATA k/hc)
        out["reported"].update({
            "He2_well_depth_K": he2["well_depth_hartree"] * h2k,
            "He2_r_min_A": he2["r_min_bohr"] * u["bohr_to_angstrom"],
            "He2_C6_au": he2["tail_C6_C8"][0],
            "3He4He_bound_level_count": len(he2["isotopologues"]["3He4He"]["bound_levels_hartree"]),
            "4He2_levels_neV": [e * to_nev for e in levels]})
    if not crit:
        raise ValueError("no result supplied: nothing was compared")
    out["all_pass"] = all(c["pass"] for c in crit.values())
    return out


def load(p, molecule):
    """The section for `molecule` of a c04.py result file (which may hold both), with units."""
    if not p:
        return None
    d = json.loads(Path(p).read_text())
    part = dict(d[molecule])
    part["units"] = d["units"]
    return part


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--h2")
    ap.add_argument("--he2")
    ap.add_argument("--ref", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()

    if not (a.h2 or a.he2):
        ap.error("give --h2, --he2 or both")

    res = compare(load(a.h2, "H2"), load(a.he2, "He2"), json.loads(Path(a.ref).read_text()))
    Path(a.out).write_text(json.dumps(res, indent=1))
    print(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
