"""C03 (Z = 1..18): conventional reference ground states, ionisation energies and shell closure.

Pre-registered in chemistry/C03-PREREGISTRATION.md before any C03 energy was computed or any
empirical target was ingested. Classification: CONVENTIONAL_REFERENCE_ONLY (conditional; C00 held).

No orbital occupations, configurations, term symbols or periodic-group labels are inputs. The
only inputs per species are the nuclear charge Z and the electron count. The spin sector is
chosen by energy: every 2S of the right parity from the minimum up to MAX_2S is computed and the
lowest energy is kept.
"""
import argparse
import json
import math
import platform
from pathlib import Path

SYMBOLS = ["H", "He", "Li", "Be", "B", "C", "N", "O", "F", "Ne", "Na", "Mg", "Al", "Si", "P",
           "S", "Cl", "Ar", "K"]
Z_RANGE = range(1, 19)          # C03 targets
Z_GUARD = 19                    # computed only so the detector can be applied at Z = 18
BASIS = "def2-tzvpp"
MAX_2S = 6
SCF_TOL = 1e-10
CLOSURE_RATIO = 0.5             # pre-registered; see C03-PREREGISTRATION.md


def spin_candidates(nelec, max_2s=MAX_2S):
    """All 2S of the parity of nelec, from the minimum up to min(nelec, max_2s)."""
    if nelec <= 0:
        return [0]
    start = nelec % 2
    return list(range(start, min(nelec, max_2s) + 1, 2))


def lowest(results):
    """The lowest-energy entry among converged results; raises if none converged."""
<<<<<<< HEAD
    ok = [r for r in results if r.get("converged") and math.isfinite(r["energy_hartree"])]
=======
    ok = [r for r in results if r.get("converged") and r.get("energy_hartree") is not None
          and math.isfinite(r["energy_hartree"])]
>>>>>>> origin/main
    if not ok:
        raise RuntimeError("no converged spin sector")
    return min(ok, key=lambda r: r["energy_hartree"])


def ionisation_energies(neutral, cation):
    """IE(Z) = E(cation) - E(neutral), per Z, in the energies' own unit."""
    return {z: cation[z] - neutral[z] for z in neutral if z in cation}


def closures(ie, ratio=CLOSURE_RATIO):
    """Z is a shell closure iff IE(Z + 1) < ratio * IE(Z). Needs IE at Z + 1."""
    return sorted(z for z in ie if z + 1 in ie and ie[z + 1] < ratio * ie[z])


<<<<<<< HEAD
def species_energy(z, charge):
    """Lowest energy over spin sectors: UHF (with stability check), then UCCSD(T)."""
    from pyscf import gto, scf, cc
=======
def uhf_sector(z, charge, two_s):
    """UHF for one spin sector with up to three stability-driven restarts; the final solution is
    stability-checked too. Returns (mf, stable)."""
    from pyscf import gto, scf
    mol = gto.M(atom=f"{SYMBOLS[z - 1]} 0 0 0", charge=charge, spin=two_s, basis=BASIS,
                unit="Bohr", verbose=0)
    mf = scf.UHF(mol)
    mf.conv_tol = SCF_TOL
    mf.max_cycle = 200
    mf.kernel()
    stable = False
    for attempt in range(4):
        mo, _, stable, _ = mf.stability(return_status=True)
        if stable or attempt == 3:
            break
        mf.kernel(mf.make_rdm1(mo, mf.mo_occ))
    return mf, bool(stable)


def species_energy(z, charge):
    """Lowest energy over spin sectors: UHF (with stability check), then UCCSD(T)."""
>>>>>>> origin/main
    nelec = z - charge
    if nelec == 0:
        return {"energy_hartree": 0.0, "two_s": 0, "method": "zero-electron", "converged": True,
                "sectors": []}
    sectors = []
    for two_s in spin_candidates(nelec):
<<<<<<< HEAD
        mol = gto.M(atom=f"{SYMBOLS[z - 1]} 0 0 0", charge=charge, spin=two_s, basis=BASIS,
                    unit="Bohr", verbose=0)
        mf = scf.UHF(mol)
        mf.conv_tol = SCF_TOL
        mf.max_cycle = 200
        mf.kernel()
        for _ in range(3):
            mo, _, stable, _ = mf.stability(return_status=True)
            if stable:
                break
            dm = mf.make_rdm1(mo, mf.mo_occ)
            mf.kernel(dm)
        entry = {"two_s": two_s, "uhf_hartree": float(mf.e_tot), "converged": bool(mf.converged),
                 "s2": float(mf.spin_square()[0])}
        if mf.converged and nelec > 1:
=======
        mf, stable = uhf_sector(z, charge, two_s)
        entry = {"two_s": two_s, "uhf_hartree": float(mf.e_tot), "converged": bool(mf.converged),
                 "uhf_stable": stable, "s2": float(mf.spin_square()[0])}
        if mf.converged and not stable:
            # Still unstable after three restarts: kept as a failed sector, never selected.
            entry.update({"converged": False, "energy_hartree": None, "method": "UHF",
                          "failure": "UHF unstable after three restarts"})
            sectors.append(entry)
            continue
        if mf.converged and nelec > 1:
            from pyscf import cc       # imported only where coupled cluster runs
>>>>>>> origin/main
            mycc = cc.UCCSD(mf)
            mycc.conv_tol = 1e-9
            mycc.kernel()
            entry["converged"] = bool(mycc.converged)
<<<<<<< HEAD
            t = float(mycc.ccsd_t()) if mycc.converged else float("nan")
            entry["energy_hartree"] = float(mycc.e_tot) + t
=======
            # An unconverged sector keeps its record with no energy (JSON null), never NaN.
            entry["energy_hartree"] = (float(mycc.e_tot) + float(mycc.ccsd_t())
                                       if mycc.converged else None)
>>>>>>> origin/main
            entry["method"] = "UCCSD(T)"
        else:
            entry["energy_hartree"] = float(mf.e_tot)
            entry["method"] = "UHF"
        sectors.append(entry)
<<<<<<< HEAD
    best = dict(lowest(sectors))
=======
    return select_species(sectors)


def select_species(sectors):
    """The species record: the lowest converged sector with every sector attached, or, if no
    sector converged, an explicit failure record (no energy) that keeps the sectors."""
    try:
        best = dict(lowest(sectors))
    except RuntimeError:
        best = {"energy_hartree": None, "two_s": None, "method": None, "converged": False,
                "failure": "no converged spin sector"}
>>>>>>> origin/main
    best["sectors"] = sectors
    return best


def run():
    import pyscf
    from pyscf.data import nist
    pyscf.lib.num_threads(1)
    zs = list(Z_RANGE) + [Z_GUARD]
    neutral = {z: species_energy(z, 0) for z in zs}
    cation = {z: species_energy(z, 1) for z in zs}
<<<<<<< HEAD
    ie_h = ionisation_energies({z: neutral[z]["energy_hartree"] for z in zs},
                               {z: cation[z]["energy_hartree"] for z in zs})
=======
    # A failed species leaves its ionisation energy (and closures needing it) unavailable.
    ie_h = ionisation_energies(
        {z: neutral[z]["energy_hartree"] for z in zs if neutral[z]["energy_hartree"] is not None},
        {z: cation[z]["energy_hartree"] for z in zs if cation[z]["energy_hartree"] is not None})
>>>>>>> origin/main
    ie_ev = {z: v * nist.HARTREE2EV for z, v in ie_h.items()}
    return {
        "schema": "TOE.CHEM.C03.v1", "classification": "CONVENTIONAL_REFERENCE_ONLY",
        "native_status": "BLOCKED_C00_HELD",
        "preregistration": "chemistry/C03-PREREGISTRATION.md",
        "software": {"python": platform.python_version(), "pyscf": pyscf.__version__},
        "inputs": {"basis": BASIS, "max_2s": MAX_2S, "scf_tol": SCF_TOL,
                   "hamiltonian": "nonrelativistic electronic Coulomb, clamped point nucleus",
                   "unit_map": "pyscf.data.nist.HARTREE2EV (imported CODATA)",
                   "closure_ratio": CLOSURE_RATIO, "z_range": [1, 18], "z_guard": Z_GUARD},
        "neutral": {str(z): neutral[z] for z in zs},
        "cation": {str(z): cation[z] for z in zs},
<<<<<<< HEAD
        "ionisation_ev": {str(z): ie_ev[z] for z in zs},
=======
        "ionisation_ev": {str(z): ie_ev.get(z) for z in zs},
>>>>>>> origin/main
        "ground_two_s": {str(z): neutral[z]["two_s"] for z in zs},
        "closures_detected": closures(ie_ev),
        "limitations": ["finite basis", "clamped nucleus", "no relativistic or radiative terms",
                        "UHF reference (spin contamination recorded as s2)",
                        "not empirical comparison: targets are compared in a separate step"],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    with args.output.open("x", encoding="utf-8") as out:
        json.dump(run(), out, indent=2, allow_nan=False)
        out.write("\n")


if __name__ == "__main__":
    main()
