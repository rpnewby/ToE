"""C04 (H2 and He2): conventional reference potential curves and their bound states.

Pre-registered in chemistry/C04-PREREGISTRATION.md before any C04 energy was computed or any
empirical target was ingested. Classification: CONVENTIONAL_REFERENCE_ONLY (conditional; C00 held).

Inputs: the nuclear charges, electron counts, nuclear masses and the internuclear distance. No
bond lengths, well depths, vibrational constants or dissociation energies are inputs. The
electronic energy E(R) is computed on a fixed grid of R; the nuclear motion is then solved on that
curve (J = 0), and the observables are read off the computed levels.

Electronic protocol (both molecules): correlation energy extrapolated to the basis-set limit from
aug-cc-pVQZ and aug-cc-pV5Z with the two-point X^-3 formula, added to the aug-cc-pV5Z SCF
energy. H2: full configuration interaction, computed as CISD (identical for two electrons). He2:
CCSD(T), with the Boys-Bernardi counterpoise correction at every R.
"""
import argparse
import json
import math
import platform
from pathlib import Path

import numpy as np

BASES = ("aug-cc-pvqz", "aug-cc-pv5z")
CARDINAL = {"aug-cc-pvqz": 4, "aug-cc-pv5z": 5}
SCF_TOL = 1e-11

# Nuclear-to-electron mass ratios, CODATA 2018 (proton, alpha particle, helion).
MASS_RATIO = {"p": 1836.15267343, "alpha": 7294.29954142, "helion": 5495.88528007}

# Fixed R grids, bohr.
H2_GRID = ([round(0.40 + 0.05 * i, 2) for i in range(53)]          # 0.40 .. 3.00
           + [round(3.2 + 0.2 * i, 1) for i in range(25)]          # 3.2 .. 8.0
           + [round(8.5 + 0.5 * i, 1) for i in range(12)])         # 8.5 .. 14.0
HE2_GRID = ([round(4.0 + 0.25 * i, 2) for i in range(4)]           # 4.00 .. 4.75
            + [round(5.0 + 0.1 * i, 1) for i in range(16)]         # 5.0 .. 6.5
            + [round(6.75 + 0.25 * i, 2) for i in range(14)]       # 6.75 .. 10.0
            + [round(10.5 + 0.5 * i, 1) for i in range(8)])        # 10.5 .. 14.0
H2_LIMIT_R = 100.0              # bohr
# RHF at H2_LIMIT_R from the default guess does not converge; it is reached by continuation,
# each step starting from the previous density, and must be stable (C04 amendment 3).
H2_CONTINUATION = (14.0, 20.0, 30.0, 50.0, 70.0)
HE2_TAIL_FIT = (9.0, 14.0)      # fit -C6/R^6 - C8/R^8 on this range; used beyond the grid

# Nuclear-motion grid, bohr. Second-order finite differences: on an H2-like Morse curve the
# step-0.0025 error is under 0.1 cm^-1 in D_0 and the fundamental (tests/test_c04.py).
NUC_STEP = {"H2": 0.0025, "He2": 0.005}
NUC_RMAX = {"H2": 20.0, "He2": 3000.0}


def cbs_correlation(e_x, e_y, x, y):
    """Two-point X^-3 extrapolation of correlation energies from cardinal numbers x < y."""
    return (y ** 3 * e_y - x ** 3 * e_x) / (y ** 3 - x ** 3)


def reduced_mass(m1, m2):
    return m1 * m2 / (m1 + m2)


def fit_tail(r, v, lo, hi):
    """Least-squares C6, C8 with V = -C6/R^6 - C8/R^8 on lo <= R <= hi."""
    r = np.asarray(r, float)
    v = np.asarray(v, float)
    m = (r >= lo - 1e-9) & (r <= hi + 1e-9)
    a = np.column_stack([-r[m] ** -6, -r[m] ** -8])
    (c6, c8), *_ = np.linalg.lstsq(a, v[m], rcond=None)
    return float(c6), float(c8)


def potential_on(grid, r, v, tail=None):
    """Cubic spline of (r, v) on grid; beyond r[-1] the tail (C6, C8) or the last value."""
    from scipy.interpolate import CubicSpline
    s = CubicSpline(np.asarray(r, float), np.asarray(v, float))
    out = s(grid)
    beyond = grid > r[-1]
    if tail is None:
        out[beyond] = v[-1]
    else:
        c6, c8 = tail
        out[beyond] = -c6 / grid[beyond] ** 6 - c8 / grid[beyond] ** 8
    return out


def bound_levels(r, v, mu, rmax, step, tail=None, k=6):
    """J = 0 levels below zero of -1/(2 mu) d^2/dR^2 + V(R) by second-order finite differences
    on [r[0], rmax] with Dirichlet ends. V is measured from its dissociation limit (V -> 0).
    Returns the sorted negative eigenvalues (hartree)."""
    from scipy.sparse import diags
    from scipy.sparse.linalg import eigsh
    grid = np.arange(r[0], rmax + step / 2, step)
    pot = potential_on(grid, r, v, tail)
    kin = 1.0 / (2.0 * mu * step ** 2)
    h = diags([pot + 2 * kin, -kin * np.ones(len(grid) - 1), -kin * np.ones(len(grid) - 1)],
              [0, 1, -1], format="csc")
    vals = eigsh(h, k=k, sigma=float(np.min(pot)) - 1e-6, which="LM", return_eigenvectors=False)
    return sorted(float(e) for e in vals if e < 0)


def curve_minimum(r, v):
    """Location and value of the minimum of the cubic spline through (r, v)."""
    from scipy.interpolate import CubicSpline
    from scipy.optimize import minimize_scalar
    s = CubicSpline(np.asarray(r, float), np.asarray(v, float))
    i = int(np.argmin(v))
    lo, hi = r[max(i - 1, 0)], r[min(i + 1, len(r) - 1)]
    res = minimize_scalar(lambda x: float(s(x)), bounds=(lo, hi), method="bounded",
                          options={"xatol": 1e-8})
    return float(res.x), float(res.fun)


# ---- electronic structure (pyscf) ----

def checked(value, converged, what):
    """A solver energy, accepted only if the solver converged and the value is finite; otherwise
    the run stops, so no failed point can enter a curve (C04 amendment 2)."""
    value = float(value)
    if not converged or not math.isfinite(value):
        raise RuntimeError(f"{what}: not converged or not finite ({value})")
    return value


def h2_scf(rb, basis, dm0=None, require_stable=False):
    """Converged RHF for H2 at R = rb bohr, optionally from the density dm0."""
    from pyscf import gto, scf
    mol = gto.M(atom=f"H 0 0 0; H 0 0 {rb}", unit="Bohr", basis=basis, verbose=0)
    mf = scf.RHF(mol)
    mf.conv_tol = SCF_TOL
    mf.max_cycle = 300
    checked(mf.kernel(dm0), mf.converged, f"H2 RHF R={rb} {basis}")
    if require_stable:
        _, _, stable, _ = mf.stability(return_status=True)
        if not stable:
            raise RuntimeError(f"H2 RHF R={rb} {basis}: converged to an unstable solution")
    return mf


def h2_energy(rb, basis, dm0=None, require_stable=False):
    """(SCF, correlated) energies of H2 at R = rb bohr: RHF reference, then CISD on its orbitals,
    which for two electrons is the full configuration interaction within the basis (C04
    amendment 1)."""
    from pyscf import ci
    mf = h2_scf(rb, basis, dm0, require_stable)
    c = ci.CISD(mf)
    c.conv_tol = 1e-12
    c.kernel()
    return float(mf.e_tot), checked(c.e_tot, c.converged, f"H2 CISD R={rb} {basis}")


def h2_limit_energy(basis):
    """h2_energy at H2_LIMIT_R, with RHF reached by stable continuation (amendment 3)."""
    dm = None
    for rb in H2_CONTINUATION:
        dm = h2_scf(rb, basis, dm, require_stable=True).make_rdm1()
    return h2_energy(H2_LIMIT_R, basis, dm, require_stable=True)


def he_ccsdt(atoms, basis):
    """(SCF, CCSD(T)) energies; atoms as pyscf atom string (ghosts allowed)."""
    from pyscf import gto, scf, cc
    mol = gto.M(atom=atoms, unit="Bohr", basis=basis, verbose=0)
    mf = scf.RHF(mol)
    mf.conv_tol = SCF_TOL
    e_scf = checked(mf.kernel(), mf.converged, f"RHF {atoms} {basis}")
    mycc = cc.CCSD(mf)
    mycc.conv_tol = 1e-10
    e_ccsd = checked(mycc.kernel()[0], mycc.converged, f"CCSD {atoms} {basis}")
    e_t = checked(mycc.ccsd_t(), True, f"(T) {atoms} {basis}")
    return e_scf, e_scf + e_ccsd + e_t


def cbs(values_by_basis):
    """CBS energy from {basis: (scf, total)}: SCF(5Z) + extrapolated correlation."""
    q, f = values_by_basis["aug-cc-pvqz"], values_by_basis["aug-cc-pv5z"]
    corr = cbs_correlation(q[1] - q[0], f[1] - f[0], 4, 5)
    return f[0] + corr


def run_h2(log):
    # Dissociation limit: the same protocol at H2_LIMIT_R (FCI is size-consistent, so this is the
    # protocol's own R -> infinity value, consistent with the curve).
    limit = cbs({b: h2_limit_energy(b) for b in BASES})
    points = []
    for rb in H2_GRID:
        per = {b: h2_energy(rb, b) for b in BASES}
        e = cbs(per)
        points.append({"r_bohr": rb, "energy_hartree": e,
                       "by_basis": {b: {"scf": s, "full_ci": t} for b, (s, t) in per.items()}})
        log(f"H2 R={rb} E={e:.10f}")
    r = [p["r_bohr"] for p in points]
    v = [p["energy_hartree"] - limit for p in points]
    mu = reduced_mass(MASS_RATIO["p"], MASS_RATIO["p"])
    levels = bound_levels(r, v, mu, NUC_RMAX["H2"], NUC_STEP["H2"], k=4)
    re_b, ve = curve_minimum(r, v)
    return {"limit_hartree": limit, "points": points, "reduced_mass_me": mu, "levels_hartree": levels,
            "r_e_bohr": re_b, "D_e_hartree": -ve,
            "D_0_hartree": -levels[0], "nu_01_hartree": levels[1] - levels[0]}


def run_he2(log):
    points = []
    for rb in HE2_GRID:
        per_dimer, per_mono = {}, {}
        for b in BASES:
            per_dimer[b] = he_ccsdt(f"He 0 0 0; He 0 0 {rb}", b)
            per_mono[b] = he_ccsdt(f"He 0 0 0; ghost-He 0 0 {rb}", b)
        e_dimer, e_mono = cbs(per_dimer), cbs(per_mono)
        interaction = e_dimer - 2 * e_mono       # counterpoise-corrected (symmetric dimer)
        points.append({"r_bohr": rb, "interaction_hartree": interaction,
                       "dimer": {b: list(x) for b, x in per_dimer.items()},
                       "monomer_in_dimer_basis": {b: list(x) for b, x in per_mono.items()}})
        log(f"He2 R={rb} V={interaction:.4e}")
    r = [p["r_bohr"] for p in points]
    v = [p["interaction_hartree"] for p in points]
    tail = fit_tail(r, v, *HE2_TAIL_FIT)
    rm, vm = curve_minimum(r, v)
    out = {"points": points, "tail_C6_C8": list(tail), "r_min_bohr": rm, "well_depth_hartree": -vm,
           "isotopologues": {}}
    for name, (a, b) in {"4He2": ("alpha", "alpha"), "3He4He": ("helion", "alpha")}.items():
        mu = reduced_mass(MASS_RATIO[a], MASS_RATIO[b])
        levels = bound_levels(r, v, mu, NUC_RMAX["He2"], NUC_STEP["He2"], tail=tail, k=4)
        out["isotopologues"][name] = {"reduced_mass_me": mu, "bound_levels_hartree": levels}
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--only", choices=["H2", "He2"])
    args = ap.parse_args()
    import pyscf
    from pyscf import lib
    from pyscf.data import nist
    lib.num_threads(1)
    log = lambda s: print(s, flush=True)
    result = {"schema": "TOE.CHEM.C04.v1", "classification": "CONVENTIONAL_REFERENCE_ONLY",
              "c00": "held", "bases": list(BASES), "mass_ratios_codata2018": MASS_RATIO,
              "units": {"hartree_to_wavenumber": nist.HARTREE2WAVENUMBER,
                        "hartree_to_ev": nist.HARTREE2EV, "bohr_to_angstrom": nist.BOHR},
              "software": {"python": platform.python_version(), "pyscf": pyscf.__version__,
                           "numpy": np.__version__}}
    if args.only in (None, "H2"):
        result["H2"] = run_h2(log)
    if args.only in (None, "He2"):
        result["He2"] = run_he2(log)
    Path(args.out).write_text(json.dumps(result, indent=1))


if __name__ == "__main__":
    main()
