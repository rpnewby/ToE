"""Diagnostic only (not part of the registered comparison): does the C04 nuclear solver find a
4He2 level when the computed potential is deepened? Uses the recorded He2 curve and tail fit."""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent            # chemistry/results/c04
sys.path.insert(0, str(HERE.parents[1]))          # chemistry/, for c04
import c04

d = json.loads((HERE / "c04-he2.json").read_text())["He2"]
r = [p["r_bohr"] for p in d["points"]]
v = [p["interaction_hartree"] for p in d["points"]]
mu = d["isotopologues"]["4He2"]["reduced_mass_me"]
tail = tuple(d["tail_C6_C8"])
H2K = 315775.02
for f in (1.00, 1.04, 1.06, 1.08, 1.10):
    lv = c04.bound_levels(r, [f * x for x in v], mu, c04.NUC_RMAX["He2"], c04.NUC_STEP["He2"],
                          tail=(f * tail[0], f * tail[1]), k=4)
    print(f"scale {f:.2f} depth {f*d['well_depth_hartree']*H2K:.3f} K levels_neV",
          [x * 27.211386245988e9 for x in lv], flush=True)
