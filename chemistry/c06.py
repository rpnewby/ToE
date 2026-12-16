"""C06: minimum-energy geometries of H2O and CO2 from several starting geometries (G10).

Conditional reference calculation (C00 held). Pre-registered in C06-PREREGISTRATION.md. No
target geometry enters: each molecule is optimised from a fixed grid of starting bond lengths
and angles, and the minima found are compared with each other and only afterwards, by
c06_compare.py, with measured geometries.

Method: CCSD(T)/cc-pVTZ, frozen core, energies only. Geometry is a triatomic A-B-C with the
central atom B at the origin, A on +z at r1, C at r2 in the xz-plane at angle theta from A
(internal coordinates r1, r2, theta). The gradient is a central finite difference of the energy
in these coordinates; the optimiser is SciPy BFGS. At each minimum a finite-difference Hessian
in the same coordinates decides whether it is a minimum (all eigenvalues positive).
"""
import argparse
import json
import math
import platform
from pathlib import Path

import numpy as np

BASIS = "cc-pvtz"
SCF_TOL = 1e-11
CC_TOL = 1e-10
STEP_R = 1e-3                      # angstrom, finite-difference step in r1, r2
STEP_T = math.radians(0.1)         # finite-difference step in theta
GTOL = 2e-5                        # Eh per angstrom / per radian, BFGS gradient tolerance
MAXITER = 60

MOLECULES = {
    # name: (outer atom A, central atom B, outer atom C, frozen core orbitals)
    "H2O": ("H", "O", "H", 1),
    "CO2": ("O", "C", "O", 3),
}
# Starting grid: bond lengths (r1, r2 = r1 + 0.02, so no start is symmetric) and angles.
STARTS = {
    "H2O": {"r": (0.85, 1.10), "theta_deg": (70.0, 100.0, 130.0, 160.0, 175.0)},
    "CO2": {"r": (1.05, 1.30), "theta_deg": (110.0, 140.0, 165.0, 178.0)},
}


def checked(value, converged, what):
    value = float(value)
    if not converged or not math.isfinite(value):
        raise RuntimeError(f"{what}: not converged or not finite ({value})")
    return value


def cartesian(q):
    """Atom positions (angstrom) for internal coordinates q = (r1, r2, theta)."""
    r1, r2, t = q
    return [(0.0, 0.0, r1), (0.0, 0.0, 0.0), (r2 * math.sin(t), 0.0, r2 * math.cos(t))]


def bond_angle_deg(theta):
    """The bond angle in [0, 180] for any theta (the geometry depends only on cos theta)."""
    return math.degrees(math.acos(max(-1.0, min(1.0, math.cos(theta)))))


def energy(name, q):
    """CCSD(T)/cc-pVTZ frozen-core energy at internal coordinates q."""
    from pyscf import gto, scf, cc
    from pyscf.cc import ccsd_t
    a, b, c, nfc = MOLECULES[name]
    xyz = cartesian(q)
    mol = gto.M(atom=[[a, xyz[0]], [b, xyz[1]], [c, xyz[2]]], unit="Angstrom", basis=BASIS,
                verbose=0)
    mf = scf.RHF(mol)
    mf.conv_tol = SCF_TOL
    e_scf = checked(mf.kernel(), mf.converged, f"{name} RHF {q}")
    mycc = cc.CCSD(mf, frozen=nfc)
    mycc.conv_tol = CC_TOL
    mycc.kernel()
    e_ccsd = checked(mycc.e_tot, mycc.converged, f"{name} CCSD {q}")
    del e_scf
    return e_ccsd + checked(ccsd_t.kernel(mycc, mycc.ao2mo()), True, f"{name} (T) {q}")


def steps():
    return np.array([STEP_R, STEP_R, STEP_T])


def gradient(f, q):
    h = steps()
    g = np.zeros(3)
    for k in range(3):
        e = np.zeros(3)
        e[k] = h[k]
        g[k] = (f(q + e) - f(q - e)) / (2 * h[k])
    return g


def hessian(f, q):
    """Central finite-difference Hessian in (r1, r2, theta)."""
    h = steps()
    f0 = f(q)
    H = np.zeros((3, 3))
    for i in range(3):
        ei = np.zeros(3)
        ei[i] = h[i]
        H[i, i] = (f(q + ei) - 2 * f0 + f(q - ei)) / h[i] ** 2
        for j in range(i + 1, 3):
            ej = np.zeros(3)
            ej[j] = h[j]
            H[i, j] = H[j, i] = (f(q + ei + ej) - f(q + ei - ej) - f(q - ei + ej)
                                 + f(q - ei - ej)) / (4 * h[i] * h[j])
    return H


def optimise(f, q0, log=print):
    from scipy.optimize import minimize
    res = minimize(f, np.asarray(q0, float), jac=lambda q: gradient(f, q), method="BFGS",
                   options={"gtol": GTOL, "maxiter": MAXITER})
    log(f"  converged={res.success} nit={res.nit} E={res.fun:.10f} q={list(res.x)}")
    return res


def start_points(name):
    s = STARTS[name]
    return [(r, r + 0.02, math.radians(t)) for r in s["r"] for t in s["theta_deg"]]


def run(name, log=print):
    f = lambda q: energy(name, q)
    out = []
    for q0 in start_points(name):
        log(f"{name} start r1={q0[0]} r2={q0[1]} theta={math.degrees(q0[2]):.1f}")
        start = {"r1_A": q0[0], "r2_A": q0[1], "theta_deg": math.degrees(q0[2])}
        try:
            res = optimise(f, q0, log)
        except RuntimeError as e:
            # Amendment 2: an energy that does not converge at any point of a start's path
            # ends that start, recorded as not converged; the remaining starts still run.
            log(f"  failed: {e}")
            out.append({"start": start, "converged": False, "error": str(e)})
            continue
        r1, r2, t = (float(v) for v in res.x)
        out.append({"start": start,
                    "converged": bool(res.success), "iterations": int(res.nit),
                    "energy_hartree": float(res.fun), "r1_A": r1, "r2_A": r2,
                    "angle_deg": bond_angle_deg(t), "grad_norm": float(np.linalg.norm(res.jac))})
    converged = [o for o in out if o["converged"]]
    if not converged:
        # Amendment 1: keep every run; the minimum checks are then unavailable and fail.
        return {"runs": out, "lowest": None}
    best = min(converged, key=lambda o: o["energy_hartree"])
    qb = np.array([best["r1_A"], best["r2_A"], math.radians(best["angle_deg"])])
    best_out = dict(best)
    try:
        H = hessian(f, qb)
        best_out["hessian_eigenvalues"] = [float(x) for x in np.linalg.eigvalsh(H)]
    except RuntimeError as e:
        # Amendment 2: a Hessian that cannot be evaluated leaves criterion 2 unavailable.
        best_out["hessian_eigenvalues"] = None
        best_out["hessian_error"] = str(e)
    return {"runs": out, "lowest": best_out}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", choices=sorted(MOLECULES))
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    import pyscf
    import scipy
    res = {"schema": "TOE.CHEM.C06.RESULT.v1", "basis": BASIS, "method": "CCSD(T), frozen core",
           "versions": {"pyscf": pyscf.__version__, "numpy": np.__version__,
                        "scipy": scipy.__version__, "python": platform.python_version()}}
    for name in ([a.only] if a.only else sorted(MOLECULES)):
        res[name] = run(name, lambda s: print(s, flush=True))
    Path(a.out).write_text(json.dumps(res, indent=1, allow_nan=False))


if __name__ == "__main__":
    main()
