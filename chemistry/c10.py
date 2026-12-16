"""C10: a small reaction network: reaction enthalpies, the H + H2 barrier and the D + H2 rate (G10).

Conditional reference calculation (C00 held). Pre-registered in C10-PREREGISTRATION.md. No
reference value enters this file: c10_compare.py, afterwards, reads the reference enthalpies,
barrier, saddle distance and measured rate constants.

Stages (each written to the result file as it completes):
1. MP2/aug-cc-pVTZ (frozen core; UMP2 for triplet O2) minima of H2, N2, O2, CO, CO2, H2O, NH3
   and CH4, BFGS on analytic gradients from fixed starting structures; central-difference
   Cartesian Hessians of analytic gradients; harmonic frequencies with the most abundant isotopes.
2. CCSD(T)/aug-cc-pVTZ and /aug-cc-pVQZ (frozen core; UHF-UCCSD(T) for O2) energies at those
   structures; complete-basis-set estimate: HF at aug-cc-pVQZ plus correlation extrapolated as
   X^-3 from X = 3, 4.
3. H + H2: UCCSD(T)/aug-cc-pVTZ minimum of H2 and the collinear symmetric stationary point of H3
   (one-dimensional minimisation along the symmetric line), with Cartesian Hessians from energy
   differences; the full-space Hessian decides whether the H3 point is a first-order saddle.
4. Barrier: UCCSD(T) at aug-cc-pVTZ and aug-cc-pVQZ at the stage-3 structures, extrapolated as in
   stage 2, plus the full-CI correction FCI - UCCSD(T) at aug-cc-pVDZ.
5. Derived (function `derive`, NumPy only): reaction enthalpies and Gibbs energies at 298.15 K
   and 1 bar (ideal gas, rigid rotor, harmonic oscillator), equilibrium constants of R1, and the
   conventional transition-state-theory rate constant of D + H2 -> HD + H with Wigner's
   tunnelling factor.
"""
import argparse
import json
import math
import platform
from pathlib import Path

import numpy as np

SCF_TOL = 1e-11
CC_TOL = 1e-10
GTOL = 3e-5            # Eh/bohr
MAXITER = 150
HESS_STEP = 2e-3       # bohr, gradient differences
EHESS_STEP = 5e-3      # bohr, energy differences
R_TOL = 1e-5           # A, one-dimensional minimisations
MAX_MEMORY = 20000     # MB
BOHR = 0.52917721092   # A per bohr (PySCF's value)
BASIS_GEOM = "aug-cc-pvtz"
BASES_CC = ("aug-cc-pvtz", "aug-cc-pvqz")   # X = 3, 4
BASIS_FCI = "aug-cc-pvdz"

# CODATA 2018 exact or recommended constants (SI).
H_PLANCK = 6.62607015e-34
K_B = 1.380649e-23
C_CM = 2.99792458e10   # cm/s
N_A = 6.02214076e23
AMU = 1.66053906660e-27
E_H = 4.3597447222071e-18
R_GAS = K_B * N_A
P_STD = 1e5            # Pa, 1 bar
HARTREE_KJMOL = E_H * N_A / 1000
T_STD = 298.15

MASS = {"H": 1.00782503223, "D": 2.01410177812, "C": 12.0, "N": 14.00307400443,
        "O": 15.99491461957}

# name: (atoms with starting positions in A, spin multiplicity, frozen core orbitals,
#        rotational symmetry number). Starting structures are rough textbook shapes; shape
# finding was tested in C06 and C07 and is not repeated.
_S = math.sin(math.radians(52.25))
_C = math.cos(math.radians(52.25))
_T = 1.09 / math.sqrt(3)
SPECIES = {
    "H2": ([("H", (0, 0, 0)), ("H", (0, 0, 0.74))], 1, 0, 2),
    "N2": ([("N", (0, 0, 0)), ("N", (0, 0, 1.10))], 1, 2, 2),
    "O2": ([("O", (0, 0, 0)), ("O", (0, 0, 1.21))], 3, 2, 2),
    "CO": ([("C", (0, 0, 0)), ("O", (0, 0, 1.13))], 1, 2, 1),
    "CO2": ([("O", (0, 0, -1.16)), ("C", (0, 0, 0)), ("O", (0, 0, 1.16))], 1, 3, 2),
    "H2O": ([("O", (0, 0, 0)), ("H", (0.96 * _S, 0, 0.96 * _C)), ("H", (-0.96 * _S, 0, 0.96 * _C))],
            1, 1, 2),
    "NH3": ([("N", (0, 0, 0.0)), ("H", (0.94, 0, -0.38)), ("H", (-0.47, 0.814, -0.38)),
             ("H", (-0.47, -0.814, -0.38))], 1, 1, 3),
    "CH4": ([("C", (0, 0, 0)), ("H", (_T, _T, _T)), ("H", (-_T, -_T, _T)), ("H", (-_T, _T, -_T)),
             ("H", (_T, -_T, -_T))], 1, 1, 12),
}
ELEC_DEGENERACY = {"O2": 3, "H": 2, "D": 2, "TS": 2}

# Reactions: stoichiometric coefficients (products positive).
REACTIONS = {
    "R1": {"N2": -1, "H2": -3, "NH3": 2},
    "R2": {"CO": -1, "H2O": -1, "CO2": 1, "H2": 1},
    "R3": {"CH4": -1, "H2O": -1, "CO": 1, "H2": 3},
    "R4": {"CH4": -1, "O2": -2, "CO2": 1, "H2O": 2},
    "R5": {"H2": -2, "O2": -1, "H2O": 2},
}
RATE_TEMPERATURES = (700.0, 1000.0, 1500.0)
K_TEMPERATURES = (298.15, 700.0)


class EnergyError(RuntimeError):
    pass


def checked(value, converged, what):
    value = float(value)
    if not converged or not math.isfinite(value):
        raise EnergyError(f"{what}: not converged or not finite ({value})")
    return value


# ---------------------------------------------------------------- electronic structure (PySCF)

def molecule(symbols, x_bohr, basis, spin):
    from pyscf import gto
    xyz = np.asarray(x_bohr, float).reshape(-1, 3)
    return gto.M(atom=[[s, tuple(p)] for s, p in zip(symbols, xyz)], unit="Bohr", basis=basis,
                 spin=spin, verbose=0, max_memory=MAX_MEMORY)


def hf(mol, what):
    from pyscf import scf
    if mol.spin == 0:
        mf = scf.RHF(mol)
        mf.conv_tol = SCF_TOL
        mf.max_cycle = 200
        checked(mf.kernel(), mf.converged, f"{what} HF")
        return mf
    # Open shells: UHF started from the ROHF density at the same structure, a deterministic
    # choice that varies continuously with the structure (following instabilities does not).
    ro = scf.ROHF(mol)
    ro.conv_tol = SCF_TOL
    ro.max_cycle = 200
    checked(ro.kernel(), ro.converged, f"{what} ROHF")
    mf = scf.UHF(mol)
    mf.conv_tol = SCF_TOL
    mf.max_cycle = 200
    checked(mf.kernel(ro.make_rdm1()), mf.converged, f"{what} UHF")
    return mf


def mp2_energy_gradient(name, x, basis=None):
    from pyscf import mp
    atoms, mult, nfc, _ = SPECIES[name]
    mol = molecule([a for a, _ in atoms], x, basis or BASIS_GEOM, mult - 1)
    mf = hf(mol, name)
    m = (mp.MP2 if mol.spin == 0 else mp.UMP2)(mf, frozen=nfc or None)
    m.kernel()
    e = checked(m.e_tot, True, f"{name} MP2")
    g = np.asarray(m.nuc_grad_method().kernel(), float).reshape(-1)
    if not np.all(np.isfinite(g)):
        raise EnergyError(f"{name} MP2 gradient not finite")
    return e, g


def ccsd_t(symbols, x, basis, spin, nfc, what):
    """HF and CCSD(T) energies (Eh); UHF-based for open shells."""
    from pyscf import cc
    mol = molecule(symbols, x, basis, spin)
    mf = hf(mol, what)
    e_hf = float(mf.e_tot)
    if mol.nelectron - 2 * nfc < 2:
        return {"hf": e_hf, "ccsd_t": e_hf}
    m = (cc.CCSD if mol.spin == 0 else cc.UCCSD)(mf, frozen=nfc or None)
    m.conv_tol = CC_TOL
    m.max_cycle = 200
    m.kernel()
    e = checked(m.e_tot, m.converged, f"{what} CCSD")
    et = checked(m.ccsd_t(), True, f"{what} (T)")
    return {"hf": e_hf, "ccsd_t": e + et}


def fci_energy(symbols, x, basis, spin, what):
    from pyscf import fci, scf
    mol = molecule(symbols, x, basis, spin)
    mf = scf.ROHF(mol)
    mf.conv_tol = SCF_TOL
    checked(mf.kernel(), mf.converged, f"{what} ROHF")
    s = fci.FCI(mf)
    s.conv_tol = 1e-10
    s.max_cycle = 300
    e, _ = s.kernel()
    return checked(e, s.converged, f"{what} FCI")


def cbs(e3, e4):
    """HF at X = 4; correlation extrapolated as X^-3 from X = 3, 4."""
    c3, c4 = e3["ccsd_t"] - e3["hf"], e4["ccsd_t"] - e4["hf"]
    return e4["hf"] + (64 * c4 - 27 * c3) / 37


# ---------------------------------------------------------------- geometry and vibrations

def start(name):
    atoms = SPECIES[name][0]
    return [a for a, _ in atoms], (np.array([p for _, p in atoms], float) / BOHR).reshape(-1)


def h3_collinear(r_A):
    """Collinear symmetric H3 with both H-H distances r (A), centred at the origin."""
    return ["H", "H", "H"], (np.array([[0, 0, -r_A], [0, 0, 0], [0, 0, r_A]]) / BOHR).reshape(-1)


def h2_at(r_A):
    return ["H", "H"], (np.array([[0, 0, 0], [0, 0, r_A]]) / BOHR).reshape(-1)


def distances(x_bohr):
    xyz = np.asarray(x_bohr, float).reshape(-1, 3) * BOHR
    n = len(xyz)
    return [float(np.linalg.norm(xyz[i] - xyz[j])) for i in range(n) for j in range(i + 1, n)]


def hessian_from_gradient(grad, x, step=HESS_STEP):
    x = np.asarray(x, float)
    m = len(x)
    H = np.zeros((m, m))
    for k in range(m):
        e = np.zeros(m)
        e[k] = step
        H[:, k] = (grad(x + e) - grad(x - e)) / (2 * step)
    return (H + H.T) / 2


def hessian_from_energy(energy, x, step=EHESS_STEP):
    x = np.asarray(x, float)
    m = len(x)
    e0 = energy(x)
    H = np.zeros((m, m))
    E = lambda d: energy(x + d)
    for i in range(m):
        ei = np.zeros(m)
        ei[i] = step
        H[i, i] = (E(ei) - 2 * e0 + E(-ei)) / step ** 2
        for j in range(i):
            ej = np.zeros(m)
            ej[j] = step
            H[i, j] = H[j, i] = (E(ei + ej) - E(ei - ej) - E(-ei + ej) + E(-ei - ej)) / (4 * step ** 2)
    return H


def rigid_motions(x_bohr, masses):
    """Orthonormal basis (columns) of mass-weighted translations and rotations; 5 for a linear
    structure, 6 otherwise (decided by the rank)."""
    xyz = np.asarray(x_bohr, float).reshape(-1, 3)
    m = np.asarray(masses, float)
    com = (m[:, None] * xyz).sum(0) / m.sum()
    sq = np.sqrt(np.repeat(m, 3))
    vs = []
    for k in range(3):
        t = np.zeros_like(xyz)
        t[:, k] = 1
        vs.append(t.reshape(-1) * sq)
    for k in range(3):
        axis = np.zeros(3)
        axis[k] = 1
        vs.append(np.cross(axis, xyz - com).reshape(-1) * sq)
    u, s, _ = np.linalg.svd(np.array(vs).T, full_matrices=False)
    return u[:, s > 1e-6 * s.max()]


def frequencies(x_bohr, masses, H):
    """Harmonic wavenumbers (cm^-1) of the Cartesian Hessian H (Eh/bohr^2), translations and
    rotations projected out; an imaginary mode is returned as a negative number. Ascending."""
    inv = 1 / np.sqrt(np.repeat(np.asarray(masses, float), 3))
    Hm = H * inv[:, None] * inv[None, :]
    R = rigid_motions(x_bohr, masses)
    full, _ = np.linalg.qr(np.hstack([R, np.eye(len(H))]))
    V = full[:, R.shape[1]:]
    lam = np.linalg.eigvalsh(V.T @ Hm @ V)
    conv = E_H / ((BOHR * 1e-10) ** 2 * AMU)          # Eh/(bohr^2 amu) -> s^-2
    return [float(math.copysign(math.sqrt(abs(l) * conv) / (2 * math.pi * C_CM), l)) for l in lam]


def moments(x_bohr, masses):
    """Principal moments of inertia (amu A^2), ascending."""
    xyz = np.asarray(x_bohr, float).reshape(-1, 3) * BOHR
    m = np.asarray(masses, float)
    r = xyz - (m[:, None] * xyz).sum(0) / m.sum()
    I = sum(mi * (ri @ ri * np.eye(3) - np.outer(ri, ri)) for mi, ri in zip(m, r))
    return [float(v) for v in np.linalg.eigvalsh(I)]


def optimise(fg, x0, log):
    from scipy.optimize import minimize
    res = minimize(fg, np.asarray(x0, float), jac=True, method="BFGS",
                   options={"gtol": GTOL, "maxiter": MAXITER})
    log(f"  converged={res.success} nit={res.nit} E={res.fun:.10f}")
    return res


def minimise_1d(f, lo, hi):
    from scipy.optimize import minimize_scalar
    r = minimize_scalar(f, bounds=(lo, hi), method="bounded", options={"xatol": R_TOL})
    return float(r.x), float(r.fun), bool(r.success)


# ---------------------------------------------------------------- thermochemistry (NumPy only)

def thermo(masses, x_bohr, wavenumbers, sigma, g_elec, T):
    """Ideal-gas RRHO quantities at T and 1 bar: zero-point energy, H(T) - E0 above the zero-point
    level, entropy (J/mol/K) and the translational partition function per volume (m^-3), the
    rotational and vibrational partition functions (vibrations counted from the zero-point
    level). Imaginary modes are excluded."""
    kT = K_B * T
    m = sum(masses) * AMU
    real = [w for w in wavenumbers if w > 0]
    zpe = 0.5 * sum(H_PLANCK * C_CM * w for w in real)                 # J per molecule
    x = [H_PLANCK * C_CM * w / kT for w in real]
    e_vib = sum(kT * xi / math.expm1(xi) for xi in x)
    s_vib = R_GAS * sum(xi / math.expm1(xi) - math.log(-math.expm1(-xi)) for xi in x)
    q_vib = math.prod(1 / -math.expm1(-xi) for xi in x)
    q_tr_v = (2 * math.pi * m * kT / H_PLANCK ** 2) ** 1.5
    s_tr = R_GAS * (math.log(q_tr_v * kT / P_STD) + 2.5)
    I = [i * AMU * 1e-20 for i in moments(x_bohr, masses)]
    if len(masses) == 1:
        q_rot, e_rot, s_rot = 1.0, 0.0, 0.0
    elif I[0] < 1e-6 * I[2]:                                              # linear
        q_rot = 8 * math.pi ** 2 * I[2] * kT / (sigma * H_PLANCK ** 2)
        e_rot, s_rot = kT, R_GAS * (math.log(q_rot) + 1)
    else:
        q_rot = (math.sqrt(math.pi) / sigma) * math.prod(
            math.sqrt(8 * math.pi ** 2 * i * kT / H_PLANCK ** 2) for i in I)
        e_rot, s_rot = 1.5 * kT, R_GAS * (math.log(q_rot) + 1.5)
    h = 1.5 * kT + e_rot + e_vib + kT                                     # + pV
    s = s_tr + s_rot + s_vib + R_GAS * math.log(g_elec)
    return {"zpe_kJmol": zpe * N_A / 1000, "h_thermal_kJmol": h * N_A / 1000,
            "s_JmolK": s, "q_trans_per_m3": q_tr_v, "q_rot": q_rot, "q_vib": q_vib,
            "g_elec": g_elec}


def species_thermo(res, name, T):
    st = res["stage1"][name]
    atoms = SPECIES[name][0]
    return thermo([MASS[a] for a, _ in atoms], st["x_bohr"], st["wavenumbers"], SPECIES[name][3],
                  ELEC_DEGENERACY.get(name, 1), T)


def reaction_thermo(res, rxn, T):
    """Delta_r H and Delta_r G (kJ/mol) at T, 1 bar, from CBS electronic energies, harmonic
    zero-point energies and RRHO thermal terms."""
    dH = dG = 0.0
    for name, nu in REACTIONS[rxn].items():
        e = res["stage2"][name]["cbs"] * HARTREE_KJMOL
        t = species_thermo(res, name, T)
        h = e + t["zpe_kJmol"] + t["h_thermal_kJmol"]
        dH += nu * h
        dG += nu * (h - T * t["s_JmolK"] / 1000)
    return dH, dG


def tst_rate(res, T):
    """Conventional TST with Wigner tunnelling for D + H2 -> HD + H (cm^3 molecule^-1 s^-1).
    The saddle is D-H-H at the H3 structure; symmetry numbers in the rotational partition
    functions (H2: 2, D-H-H: 1) supply the reaction-path degeneracy 2."""
    s3, b = res["stage3"], res["stage4"]
    kT = K_B * T
    ts_m = [MASS["D"], MASS["H"], MASS["H"]]
    h2_m = [MASS["H"], MASS["H"]]
    ts = thermo(ts_m, s3["saddle"]["x_bohr"], s3["saddle"]["wavenumbers_DHH"], 1, 2, T)
    h2 = thermo(h2_m, s3["h2"]["x_bohr"], s3["h2"]["wavenumbers"], 2, 1, T)
    d = thermo([MASS["D"]], [0, 0, 0], [], 1, 2, T)
    v = b["barrier_kJmol"] * 1000 / N_A                                   # J per molecule
    e0 = v + (ts["zpe_kJmol"] - h2["zpe_kJmol"]) * 1000 / N_A
    ratio = (ts["q_trans_per_m3"] * ts["q_rot"] * ts["q_vib"] * ts["g_elec"]) / (
        d["q_trans_per_m3"] * d["g_elec"] * h2["q_trans_per_m3"] * h2["q_rot"] * h2["q_vib"])
    nu_im = abs(min(s3["saddle"]["wavenumbers_DHH"]))
    kappa = 1 + (H_PLANCK * C_CM * nu_im / kT) ** 2 / 24
    k = kappa * kT / H_PLANCK * ratio * math.exp(-e0 / kT) * 1e6           # m^3 -> cm^3
    return {"k_cm3_s": k, "kappa_wigner": kappa, "e0_kJmol": e0 * N_A / 1000}


def derive(res):
    out = {"reactions": {}, "equilibrium_R1": {}, "rate_D_H2": {}}
    for rxn in REACTIONS:
        dH, dG = reaction_thermo(res, rxn, T_STD)
        out["reactions"][rxn] = {"dH298_kJmol": dH, "dG298_kJmol": dG}
    for T in K_TEMPERATURES:
        _, dG = reaction_thermo(res, "R1", T)
        out["equilibrium_R1"][str(T)] = {"dG_kJmol": dG, "K": math.exp(-dG * 1000 / (R_GAS * T))}
    if "stage4" in res:
        for T in RATE_TEMPERATURES:
            out["rate_D_H2"][str(T)] = tst_rate(res, T)
    return out


# ---------------------------------------------------------------- run

def run(res, log=print, save=lambda: None):
    res["stage1"] = {}
    for name in SPECIES:
        atoms, mult, nfc, _ = SPECIES[name]
        sym, x0 = start(name)
        log(f"stage 1 {name}")
        fg = lambda x, n=name: mp2_energy_gradient(n, x)
        o = optimise(fg, x0, log)
        if not o.success:
            # Amendment 1: an unconverged structure is recorded and stops the run; nothing is
            # computed from it.
            res["stage1"][name] = {"converged": False, "energy_mp2": float(o.fun),
                                   "x_bohr": [float(v) for v in o.x], "message": str(o.message)}
            save()
            raise EnergyError(f"{name} MP2 optimisation not converged: {o.message}")
        H = hessian_from_gradient(lambda x, n=name: mp2_energy_gradient(n, x)[1], o.x)
        w = frequencies(o.x, [MASS[a] for a in sym], H)
        log(f"  wavenumbers {[round(v, 1) for v in w]}")
        res["stage1"][name] = {"converged": bool(o.success), "energy_mp2": float(o.fun),
                               "x_bohr": [float(v) for v in o.x], "distances_A": distances(o.x),
                               "wavenumbers": w}
        save()
    res["stage2"] = {}
    for name in SPECIES:
        atoms, mult, nfc, _ = SPECIES[name]
        sym = [a for a, _ in atoms]
        x = res["stage1"][name]["x_bohr"]
        e = {b: ccsd_t(sym, x, b, mult - 1, nfc, f"{name}/{b}") for b in BASES_CC}
        res["stage2"][name] = dict(e, cbs=cbs(*(e[b] for b in BASES_CC)))
        log(f"stage 2 {name} CBS {res['stage2'][name]['cbs']:.8f}")
        save()

    tz = BASES_CC[0]
    e_h2 = lambda x: ccsd_t(["H", "H"], x, tz, 0, 0, "H2")["ccsd_t"]
    e_h3 = lambda x: ccsd_t(["H", "H", "H"], x, tz, 1, 0, "H3")["ccsd_t"]
    r2, _, ok2 = minimise_1d(lambda r: e_h2(h2_at(r)[1]), 0.65, 0.85)
    r3, _, ok3 = minimise_1d(lambda r: e_h3(h3_collinear(r)[1]), 0.85, 1.05)
    x2, x3 = h2_at(r2)[1], h3_collinear(r3)[1]
    if not (ok2 and ok3):
        res["stage3"] = {"h2": {"r_A": r2, "converged": ok2}, "saddle": {"r_A": r3, "converged": ok3}}
        save()
        raise EnergyError("stage 3 one-dimensional minimisation not converged")
    H2h = hessian_from_energy(e_h2, x2)
    H3h = hessian_from_energy(e_h3, x3)
    res["stage3"] = {
        "h2": {"r_A": r2, "converged": ok2, "x_bohr": [float(v) for v in x2],
               "wavenumbers": frequencies(x2, [MASS["H"]] * 2, H2h)},
        "saddle": {"r_A": r3, "converged": ok3, "x_bohr": [float(v) for v in x3],
                   "wavenumbers_HHH": frequencies(x3, [MASS["H"]] * 3, H3h),
                   "wavenumbers_DHH": frequencies(x3, [MASS["D"], MASS["H"], MASS["H"]], H3h)}}
    log(f"stage 3 r(H2)={r2:.5f} r(H3)={r3:.5f} HHH {res['stage3']['saddle']['wavenumbers_HHH']}")
    save()

    e = {}
    for b in BASES_CC:
        e[b] = {"H": ccsd_t(["H"], [0, 0, 0], b, 1, 0, f"H/{b}"),
                "H2": ccsd_t(["H", "H"], x2, b, 0, 0, f"H2/{b}"),
                "H3": ccsd_t(["H", "H", "H"], x3, b, 1, 0, f"H3/{b}")}
    dz = BASIS_FCI
    fci_corr = (fci_energy(["H", "H", "H"], x3, dz, 1, "H3/FCI")
                - ccsd_t(["H", "H", "H"], x3, dz, 1, 0, "H3/aVDZ")["ccsd_t"])
    c = {s: cbs(*(e[b][s] for b in BASES_CC)) for s in ("H", "H2", "H3")}
    v_cc = (c["H3"] - c["H"] - c["H2"]) * HARTREE_KJMOL
    res["stage4"] = {"energies": e, "cbs": c, "fci_correction_Eh": fci_corr,
                     "barrier_ccsd_t_cbs_kJmol": v_cc,
                     "barrier_kJmol": v_cc + fci_corr * HARTREE_KJMOL}
    log(f"stage 4 barrier {res['stage4']['barrier_kJmol']:.4f} kJ/mol (FCI corr {fci_corr:.2e} Eh)")
    save()
    res["derived"] = derive(res)
    save()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    import pyscf
    import scipy
    res = {"schema": "TOE.CHEM.C10.RESULT.v1",
           "versions": {"pyscf": pyscf.__version__, "numpy": np.__version__,
                        "scipy": scipy.__version__, "python": platform.python_version()}}
    out = Path(a.out)

    def save():
        # Atomic checkpoint: write a temporary file, then replace the result file.
        tmp = out.with_name(out.name + ".tmp")
        tmp.write_text(json.dumps(res, indent=1, allow_nan=False))
        tmp.replace(out)

    try:
        run(res, lambda s: print(s, flush=True), save)
    except EnergyError as e:
        res["error"] = str(e)
        print(f"stopped: {e}", flush=True)
    save()


if __name__ == "__main__":
    main()
