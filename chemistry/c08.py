"""C08: the water dimer, a noncovalent interaction with dissociation and basis controls (G10).

Conditional reference calculation (C00 held). Pre-registered in C08-PREREGISTRATION.md. No target
geometry or energy enters: the dimer is optimised from seeded random relative orientations of two
generic water monomers, and only c08_compare.py, afterwards, reads the measured dissociation
energy.

Stages (each written to the result file):
1. Geometry: MP2/aug-cc-pVTZ (frozen core) minima of the monomer and of the dimer from 3 starts,
   BFGS on analytic gradients; at the lowest dimer and at the monomer, central-difference
   Hessians of analytic gradients, internal and mass-weighted (harmonic frequencies, ZPE).
2. Interaction energy at the lowest dimer geometry, counterpoise-corrected (CP) and uncorrected:
   MP2 in aug-cc-pV{D,T,Q}Z, CCSD(T) in aug-cc-pVTZ; MP2 extrapolated from T and Q
   (Hartree-Fock at Q, correlation by X^-3), plus CCSD(T) - MP2 in aug-cc-pVTZ.
3. Deformation energy of the monomers (CCSD(T)/aug-cc-pVTZ), D_e and D_0.
4. Dissociation: CP-corrected CCSD(T)/aug-cc-pVDZ interaction energy with monomer B translated
   rigidly along the O-O axis by 0, 0.5, 1, 2, 4 and 7 angstrom.
"""
import argparse
import itertools
import json
import math
import platform
from pathlib import Path

import numpy as np

from c07 import BOHR, internal_basis

GEOM_BASIS = "aug-cc-pvtz"
BASES = ("aug-cc-pvdz", "aug-cc-pvtz", "aug-cc-pvqz")   # MP2 series; CCSD(T) in BASES[1]
SCAN_BASIS = "aug-cc-pvdz"
SCF_TOL = 1e-11
CC_TOL = 1e-10
GTOL = 3e-5
MAXITER = 150
HESS_STEP = 2e-3
SEED = 8
N_STARTS = 3
SCAN_A = (0.0, 0.5, 1.0, 2.0, 4.0, 7.0)
MAX_MEMORY = 12000
MASS = {"O": 15.99491461957, "H": 1.00782503223}       # amu, most abundant isotopes
HARTREE_KJMOL = 2625.4996394798254
CM_KJMOL = 0.01196265663                                # kJ/mol per cm^-1
# sqrt(Eh / (bohr^2 amu)) / (2 pi c), in cm^-1
FREQ_CM = math.sqrt(4.3597447222071e-18 / ((5.29177210903e-11) ** 2 * 1.66053906660e-27)) / (2 * math.pi * 2.99792458e10)
MONO = ("O", "H", "H")
DIMER = MONO + MONO


class EnergyError(RuntimeError):
    pass


def checked(value, converged, what):
    value = float(value)
    if not converged or not math.isfinite(value):
        raise EnergyError(f"{what}: not converged or not finite ({value})")
    return value


def molecule(symbols, x_bohr, basis, ghosts=()):
    """Atoms at x (bohr); indices in `ghosts` carry basis functions but no nucleus or electrons."""
    from pyscf import gto
    xyz = np.asarray(x_bohr, float).reshape(-1, 3)
    atoms = [[("ghost-" + s) if k in ghosts else s, tuple(p)] for k, (s, p) in enumerate(zip(symbols, xyz))]
    return gto.M(atom=atoms, unit="Bohr", basis=basis, verbose=0, max_memory=MAX_MEMORY)


def n_frozen(symbols, ghosts=()):
    return sum(1 for k, s in enumerate(symbols) if s == "O" and k not in ghosts)


def scf_of(mol, what):
    from pyscf import scf
    mf = scf.RHF(mol)
    mf.conv_tol = SCF_TOL
    checked(mf.kernel(), mf.converged, f"{what} RHF")
    return mf


def mp2_energy_gradient(symbols, x):
    from pyscf import mp
    mf = scf_of(molecule(symbols, x, GEOM_BASIS), "MP2 geometry")
    m = mp.MP2(mf, frozen=n_frozen(symbols))
    m.kernel()
    e = checked(m.e_tot, True, "MP2")
    g = np.asarray(m.nuc_grad_method().kernel(), float).reshape(-1)
    if not np.all(np.isfinite(g)):
        raise EnergyError("MP2 gradient not finite")
    return e, g


def energies(symbols, x, basis, ghosts=(), ccsd_t=False):
    """{"hf", "mp2", ["ccsd_t"]} total energies at x in `basis`, with ghosts."""
    from pyscf import mp, cc
    mf = scf_of(molecule(symbols, x, basis, ghosts), f"{basis} {ghosts}")
    nfc = n_frozen(symbols, ghosts)
    m = mp.MP2(mf, frozen=nfc)
    m.kernel()
    out = {"hf": float(mf.e_tot), "mp2": checked(m.e_tot, True, "MP2")}
    if ccsd_t:
        from pyscf.cc import ccsd_t as cct
        c = cc.CCSD(mf, frozen=nfc)
        c.conv_tol = CC_TOL
        c.kernel()
        e = checked(c.e_tot, c.converged, f"CCSD {basis} {ghosts}")
        out["ccsd_t"] = e + float(cct.kernel(c, c.ao2mo()))
    return out


def generic_monomer():
    """O at the origin, O-H 1.0 A at 100 degrees: a generic start, not a target."""
    t = math.radians(100.0)
    return np.array([[0, 0, 0], [1.0, 0, 0], [math.cos(t), math.sin(t), 0]]) / BOHR


def random_rotation(rng):
    q = rng.normal(size=4)
    q /= np.linalg.norm(q)
    a, b, c, d = q
    return np.array([[a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)],
                     [2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)],
                     [2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d]])


def dimer_starts():
    """Two generic monomers in seeded random orientations, O-O 2.9 A along a random direction;
    rejected if any intermolecular distance is below 1.5 A."""
    rng = np.random.default_rng(SEED)
    m = generic_monomer()
    out = []
    while len(out) < N_STARTS:
        a = m @ random_rotation(rng).T
        d = rng.normal(size=3)
        d /= np.linalg.norm(d)
        b = m @ random_rotation(rng).T + d * 2.9 / BOHR
        if min(np.linalg.norm(p - q) for p in a for q in b) * BOHR >= 1.5:
            out.append(np.vstack([a, b]).reshape(-1))
    return out


def optimise(fg, x0, log):
    from scipy.optimize import minimize
    res = minimize(fg, np.asarray(x0, float), jac=True, method="BFGS",
                   options={"gtol": GTOL, "maxiter": MAXITER})
    log(f"  converged={res.success} nit={res.nit} E={res.fun:.10f}")
    return res


def hessian(grad, x, step=HESS_STEP):
    x = np.asarray(x, float)
    H = np.zeros((len(x), len(x)))
    for k in range(len(x)):
        e = np.zeros(len(x))
        e[k] = step
        H[:, k] = (grad(x + e) - grad(x - e)) / (2 * step)
    return (H + H.T) / 2


def internal_eigenvalues(H, x):
    V = internal_basis(x)
    return [float(v) for v in np.linalg.eigvalsh(V.T @ H @ V)]


def harmonic_cm(H, x, symbols):
    """Harmonic wavenumbers (cm^-1) from the Cartesian Hessian (Eh/bohr^2), translations and
    rotations projected out in mass-weighted coordinates; imaginary ones as negative numbers."""
    m = np.repeat([MASS[s] for s in symbols], 3)
    Hm = H / np.sqrt(np.outer(m, m))
    xyz = np.asarray(x, float).reshape(-1, 3)
    w = np.array([MASS[s] for s in symbols])
    com = (w[:, None] * xyz).sum(0) / w.sum()
    tr = []
    for k in range(3):
        t = np.zeros_like(xyz)
        t[:, k] = 1
        tr.append((t * np.sqrt(w)[:, None]).reshape(-1))
        ax = np.zeros(3)
        ax[k] = 1
        tr.append((np.cross(ax, xyz - com) * np.sqrt(w)[:, None]).reshape(-1))
    q, _ = np.linalg.qr(np.array(tr).T)
    full, _ = np.linalg.qr(np.hstack([q, np.eye(len(m))]))
    V = full[:, 6:]
    lam = np.linalg.eigvalsh(V.T @ Hm @ V)
    return [float(np.sign(l) * math.sqrt(abs(l)) * FREQ_CM) for l in lam]


def zpe_kjmol(freqs):
    return 0.5 * sum(f for f in freqs if f > 0) * CM_KJMOL


def mp2_cbs(t, q):
    """t, q: {"hf", "mp2"} in aug-cc-pVTZ and aug-cc-pVQZ."""
    ct, cq = t["mp2"] - t["hf"], q["mp2"] - q["hf"]
    return q["hf"] + (4 ** 3 * cq - 3 ** 3 * ct) / (4 ** 3 - 3 ** 3)


def interaction(symbols, x, basis, ccsd_t, log):
    """Dimer, monomers in the dimer basis (CP) and in their own basis (uncorrected)."""
    nA = 3
    AB = energies(symbols, x, basis, ccsd_t=ccsd_t)
    A_cp = energies(symbols, x, basis, ghosts=tuple(range(nA, 6)), ccsd_t=ccsd_t)
    B_cp = energies(symbols, x, basis, ghosts=tuple(range(nA)), ccsd_t=ccsd_t)
    xa, xb = np.asarray(x).reshape(-1, 3)[:nA].reshape(-1), np.asarray(x).reshape(-1, 3)[nA:].reshape(-1)
    A = energies(MONO, xa, basis, ccsd_t=ccsd_t)
    B = energies(MONO, xb, basis, ccsd_t=ccsd_t)
    out = {"dimer": AB, "A_cp": A_cp, "B_cp": B_cp, "A": A, "B": B}
    log(f"  {basis} done")
    return out


def eint(d, key, cp):
    a, b = ("A_cp", "B_cp") if cp else ("A", "B")
    return d["dimer"][key] - d[a][key] - d[b][key]


def run(res, log=print):
    """Fill `res` stage by stage, so a failure keeps everything computed before it."""
    # Stage 1: monomer and dimer geometries.
    fg_m = lambda x: mp2_energy_gradient(MONO, x)
    rm = optimise(fg_m, generic_monomer().reshape(-1), log)
    # Amendment 3: store the optimised monomer before its Hessian, so a failure there keeps it.
    res["monomer"] = {"converged": bool(rm.success), "energy_mp2": float(rm.fun),
                      "x_bohr": [float(v) for v in rm.x]}
    Hm = hessian(lambda x: fg_m(x)[1], rm.x)
    res["monomer"].update({"internal_eigenvalues": internal_eigenvalues(Hm, rm.x),
                           "harmonic_cm": harmonic_cm(Hm, rm.x, MONO)})
    fg_d = lambda x: mp2_energy_gradient(DIMER, x)
    runs = []
    for k, x0 in enumerate(dimer_starts()):
        log(f"dimer start {k}")
        try:
            r = optimise(fg_d, x0, log)
            runs.append({"start": k, "converged": bool(r.success), "energy_mp2": float(r.fun),
                         "x_bohr": [float(v) for v in r.x]})
        except EnergyError as e:
            log(f"  failed: {e}")
            runs.append({"start": k, "converged": False, "error": str(e)})
    res["dimer_runs"] = runs
    conv = [r for r in runs if r["converged"]]
    if not conv:
        res["dimer"] = None
        return
    best = min(conv, key=lambda r: r["energy_mp2"])
    xd = np.array(best["x_bohr"])
    Hd = hessian(lambda x: fg_d(x)[1], xd)
    res["dimer"] = dict(best, internal_eigenvalues=internal_eigenvalues(Hd, xd),
                        harmonic_cm=harmonic_cm(Hd, xd, DIMER))
    # Stage 2: interaction energies.
    # Stored as each basis completes, so a later failure keeps the earlier bases (Amendment 1).
    I = res["interaction_raw"] = {}
    summary = res["interaction_by_basis"] = {}
    for b in BASES:
        d = I[b] = interaction(DIMER, xd, b, b == BASES[1], log)
        summary[b] = {"mp2_cp_kjmol": eint(d, "mp2", True) * HARTREE_KJMOL,
                      "mp2_unc_kjmol": eint(d, "mp2", False) * HARTREE_KJMOL}
        if "ccsd_t" in d["dimer"]:
            summary[b]["ccsd_t_cp_kjmol"] = eint(d, "ccsd_t", True) * HARTREE_KJMOL
    summary = dict(summary)
    def comp(cp):
        a, b = ("A_cp", "B_cp") if cp else ("A", "B")
        t, q = I[BASES[1]], I[BASES[2]]
        e = mp2_cbs(t["dimer"], q["dimer"]) - mp2_cbs(t[a], q[a]) - mp2_cbs(t[b], q[b])
        return e * HARTREE_KJMOL
    delta = (eint(I[BASES[1]], "ccsd_t", True) - eint(I[BASES[1]], "mp2", True)) * HARTREE_KJMOL
    summary["mp2_cbs_cp_kjmol"], summary["mp2_cbs_unc_kjmol"] = comp(True), comp(False)
    summary["delta_ccsd_t_kjmol"] = delta
    summary["eint_cp_kjmol"] = comp(True) + delta
    res["summary"] = summary
    # Stage 3: deformation, D_e, D_0.
    xs = xd.reshape(-1, 3)
    em = energies(MONO, np.array(res["monomer"]["x_bohr"]), BASES[1], ccsd_t=True)["ccsd_t"]
    ea = energies(MONO, xs[:3].reshape(-1), BASES[1], ccsd_t=True)["ccsd_t"]
    eb = energies(MONO, xs[3:].reshape(-1), BASES[1], ccsd_t=True)["ccsd_t"]
    edef = (ea + eb - 2 * em) * HARTREE_KJMOL
    de = -summary["eint_cp_kjmol"] - edef
    dzpe = zpe_kjmol(res["dimer"]["harmonic_cm"]) - 2 * zpe_kjmol(res["monomer"]["harmonic_cm"])
    summary.update({"deformation_kjmol": edef, "De_kjmol": de, "delta_zpe_kjmol": dzpe,
                    "D0_kjmol": de - dzpe})
    # Stage 4: dissociation scan.
    oo = xs[3] - xs[0]
    u = oo / np.linalg.norm(oo)
    scan = res["scan"] = []
    for dr in SCAN_A:
        x = xs.copy()
        x[3:] += u * dr / BOHR
        d = interaction(DIMER, x.reshape(-1), SCAN_BASIS, True, log)
        scan.append({"shift_A": dr, "R_OO_A": float(np.linalg.norm(x[3] - x[0]) * BOHR),
                     "eint_cp_kjmol": eint(d, "ccsd_t", True) * HARTREE_KJMOL})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    import pyscf
    import scipy
    res = {"schema": "TOE.CHEM.C08.RESULT.v1",
           "versions": {"pyscf": pyscf.__version__, "numpy": np.__version__,
                        "scipy": scipy.__version__, "python": platform.python_version()}}
    try:
        run(res, lambda s: print(s, flush=True))
    except EnergyError as e:
        # A failed evaluation ends the run; everything computed so far is kept and the
        # criteria that need the missing stages fail as unavailable.
        res["error"] = str(e)
        print(f"stopped: {e}", flush=True)
    Path(a.out).write_text(json.dumps(res, indent=1, allow_nan=False))


if __name__ == "__main__":
    main()
