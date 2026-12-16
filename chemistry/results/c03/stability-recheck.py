"""Re-run the C03 UHF step (with the final stability check) for every recorded sector."""
import json, sys
sys.path.insert(0, "/mnt/d/Writing/Physics Book/ToE-g10/chemistry")
from pyscf import lib
lib.num_threads(1)
import c03
rec = json.load(open("/mnt/d/Writing/Physics Book/ToE-g10r/chemistry/results/c03/c03-result.json"))
out = []
for kind, charge in (("neutral", 0), ("cation", 1)):
    for z, sp in rec[kind].items():
        for sec in sp["sectors"]:
            mf, stable = c03.uhf_sector(int(z), charge, sec["two_s"])
            d = float(mf.e_tot) - sec["uhf_hartree"]
            row = {"kind": kind, "Z": int(z), "two_s": sec["two_s"], "selected": sec["two_s"] == sp["two_s"],
                   "stable": stable, "uhf_diff": d}
            out.append(row); print(json.dumps(row), flush=True)
bad = [r for r in out if not r["stable"] or abs(r["uhf_diff"]) > 1e-7]
print("SUMMARY sectors", len(out), "unstable_or_mismatched", bad, flush=True)
json.dump(out, open("/mnt/c/Users/r_p_n/AppData/Local/Temp/claude/s/921882424493/scratchpad/c03stab/stability.json", "w"), indent=1)
