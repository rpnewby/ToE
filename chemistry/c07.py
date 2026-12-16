"""C07: three-dimensional minima of NH3 and CH4, their stability and symmetry (G10).

Conditional reference calculation (C00 held). Pre-registered in C07-PREREGISTRATION.md. No
target geometry, angle or symmetry enters: starts are drawn from a seeded random generator and
from near-planar arrangements, and minima are compared with each other and only afterwards, by
c07_compare.py, with measured geometries.

Method: CCSD/cc-pVTZ, frozen core, analytic nuclear gradients (PySCF). Optimisation: SciPy
BFGS on Cartesian coordinates in bohr. Hessian: central differences of analytic gradients,
restricted to the internal (non-translation, non-rotation) subspace.
"""
import argparse
import itertools
import json
import math
import platform
from pathlib import Path

import numpy as np

BASIS = "cc-pvtz"
SCF_TOL = 1e-11
CC_TOL = 1e-10
GTOL = 3e-5            # Eh/bohr, BFGS gradient tolerance
MAXITER = 100
HESS_STEP = 2e-3       # bohr
BOHR = 0.52917721092   # angstrom per bohr (CODATA 2010, PySCF's value)
SEED = 7
N_RANDOM = 6

MOLECULES = {"NH3": ("N", 3), "CH4": ("C", 4)}   # central atom, number of H


class EnergyError(RuntimeError):
    pass


def checked(value, converged, what):
    value = float(value)
    if not converged or not math.isfinite(value):
        raise EnergyError(f"{what}: not converged or not finite ({value})")
    return value


def energy_gradient(name, x):
    """CCSD/cc-pVTZ frozen-core energy (Eh) and gradient (Eh/bohr) at Cartesian x (bohr)."""
    from pyscf import gto, scf, cc
    centre, nh = MOLECULES[name]
    xyz = np.asarray(x, float).reshape(-1, 3)
    atoms = [[centre, tuple(xyz[0])]] + [["H", tuple(p)] for p in xyz[1:]]
    mol = gto.M(atom=atoms, unit="Bohr", basis=BASIS, verbose=0)
    mf = scf.RHF(mol)
    mf.conv_tol = SCF_TOL
    checked(mf.kernel(), mf.converged, f"{name} RHF")
    m = cc.CCSD(mf, frozen=1)
    m.conv_tol = CC_TOL
    m.kernel()
    e = checked(m.e_tot, m.converged, f"{name} CCSD")
    g = np.asarray(m.nuc_grad_method().kernel(), float).reshape(-1)
    # Amendment 1: the gradient needs converged lambda equations, which PySCF reports
    # separately from the CCSD energy and does not enforce.
    if not getattr(m, "converged_lambda", False):
        raise EnergyError(f"{name} CCSD lambda equations not converged")
    if not np.all(np.isfinite(g)):
        raise EnergyError(f"{name} gradient not finite")
    return e, g


def random_start(rng, nh):
    """Hydrogens in uniformly random directions at lengths 0.95-1.25 A; no two H closer than
    1.3 A (rejection sampling)."""
    while True:
        v = rng.normal(size=(nh, 3))
        v /= np.linalg.norm(v, axis=1)[:, None]
        r = rng.uniform(0.95, 1.25, size=nh)
        h = v * r[:, None]
        if min(np.linalg.norm(a - b) for a, b in itertools.combinations(h, 2)) >= 1.3:
            return (np.vstack([np.zeros(3), h]) / BOHR).reshape(-1)


def planar_start(rng, nh):
    """Hydrogens nearly in a plane through the centre, evenly spaced in angle, lengths
    1.00, 1.02, ... A, with z noise of at most 0.02 A."""
    ang = 2 * math.pi * np.arange(nh) / nh
    r = 1.0 + 0.02 * np.arange(nh)
    h = np.stack([r * np.cos(ang), r * np.sin(ang), rng.uniform(-0.02, 0.02, size=nh)], axis=1)
    return (np.vstack([np.zeros(3), h]) / BOHR).reshape(-1)


def starts(name):
    nh = MOLECULES[name][1]
    rng = np.random.default_rng(SEED)
    out = [("random", random_start(rng, nh)) for _ in range(N_RANDOM)]
    out += [("near-planar", planar_start(rng, nh)) for _ in range(2)]
    return out


def geometry(x):
    """Bond lengths (A) centre-H and H-centre-H angles (deg), each sorted, and the distance
    of the centre from the plane of the hydrogens (A) when there are three."""
    xyz = np.asarray(x, float).reshape(-1, 3) * BOHR
    c, hs = xyz[0], xyz[1:]
    d = [float(np.linalg.norm(h - c)) for h in hs]
    angles = []
    for a, b in itertools.combinations(hs, 2):
        u, v = a - c, b - c
        angles.append(math.degrees(math.acos(max(-1.0, min(1.0, u @ v / np.linalg.norm(u) / np.linalg.norm(v))))))
    out = {"bonds_A": sorted(d), "angles_deg": sorted(angles)}
    if len(hs) == 3:
        n = np.cross(hs[1] - hs[0], hs[2] - hs[0])
        out["pyramid_height_A"] = float(abs((c - hs[0]) @ n / np.linalg.norm(n)))
    return out


def internal_basis(x):
    """Orthonormal basis of the complement of translations and rotations at x."""
    xyz = np.asarray(x, float).reshape(-1, 3)
    n = len(xyz)
    com = xyz.mean(axis=0)
    tr = []
    for k in range(3):
        t = np.zeros((n, 3))
        t[:, k] = 1
        tr.append(t.reshape(-1))
    for k in range(3):
        axis = np.zeros(3)
        axis[k] = 1
        tr.append(np.cross(axis, xyz - com).reshape(-1))
    q, _ = np.linalg.qr(np.array(tr).T)
    full, _ = np.linalg.qr(np.hstack([q, np.eye(3 * n)]))
    return full[:, 6:]


def hessian_internal(grad, x, step=HESS_STEP):
    """Eigenvalues (Eh/bohr^2) of the central-difference Hessian of `grad`, restricted to the
    internal subspace."""
    x = np.asarray(x, float)
    m = len(x)
    H = np.zeros((m, m))
    for k in range(m):
        e = np.zeros(m)
        e[k] = step
        H[:, k] = (grad(x + e) - grad(x - e)) / (2 * step)
    H = (H + H.T) / 2
    V = internal_basis(x)
    return [float(v) for v in np.linalg.eigvalsh(V.T @ H @ V)]


def optimise(fg, x0, log=print):
    from scipy.optimize import minimize
    res = minimize(fg, np.asarray(x0, float), jac=True, method="BFGS",
                   options={"gtol": GTOL, "maxiter": MAXITER})
    log(f"  converged={res.success} nit={res.nit} E={res.fun:.10f}")
    return res


def planar_stationary(name, x, fg, log=print):
    """Optimise with every z coordinate fixed at 0 (the plane through the centre), starting from
    x flattened. Returns the planar point, its energy and the full Hessian eigenvalues there."""
    from scipy.optimize import minimize
    xyz = np.asarray(x, float).reshape(-1, 3)
    p0 = xyz[:, :2].reshape(-1)
    def f2(p):
        full = np.hstack([p.reshape(-1, 2), np.zeros((len(xyz), 1))]).reshape(-1)
        e, g = fg(full)
        return e, g.reshape(-1, 3)[:, :2].reshape(-1)
    res = minimize(f2, p0, jac=True, method="BFGS", options={"gtol": GTOL, "maxiter": MAXITER})
    full = np.hstack([res.x.reshape(-1, 2), np.zeros((len(xyz), 1))]).reshape(-1)
    log(f"  planar converged={res.success} nit={res.nit} E={res.fun:.10f}")
    return res, full


def run(name, log=print):
    fg = lambda x: energy_gradient(name, x)
    grad = lambda x: energy_gradient(name, x)[1]
    out = []
    for kind, x0 in starts(name):
        log(f"{name} start {kind} {geometry(x0)}")
        try:
            res = optimise(fg, x0, log)
        except EnergyError as e:
            log(f"  failed: {e}")
            out.append({"start": kind, "start_geometry": geometry(x0), "converged": False,
                        "error": str(e)})
            continue
        out.append({"start": kind, "start_geometry": geometry(x0), "converged": bool(res.success),
                    "iterations": int(res.nit), "energy_hartree": float(res.fun),
                    "grad_max": float(np.max(np.abs(res.jac))), "geometry": geometry(res.x),
                    "x_bohr": [float(v) for v in res.x]})
    conv = [o for o in out if o["converged"]]
    if not conv:
        return {"runs": out, "lowest": None}
    best = dict(min(conv, key=lambda o: o["energy_hartree"]))
    try:
        best["hessian_internal_eigenvalues"] = hessian_internal(grad, best["x_bohr"])
    except EnergyError as e:
        best["hessian_internal_eigenvalues"] = None
        best["hessian_error"] = str(e)
    result = {"runs": out, "lowest": best}
    if name == "NH3":
        try:
            res, xp = planar_stationary(name, best["x_bohr"], fg, log)
            result["planar"] = {"converged": bool(res.success), "energy_hartree": float(res.fun),
                                "geometry": geometry(xp),
                                "hessian_internal_eigenvalues": hessian_internal(grad, xp)}
        except EnergyError as e:
            result["planar"] = {"converged": False, "error": str(e)}
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", choices=sorted(MOLECULES))
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    import pyscf
    import scipy
    res = {"schema": "TOE.CHEM.C07.RESULT.v1", "basis": BASIS, "method": "CCSD, frozen core",
           "versions": {"pyscf": pyscf.__version__, "numpy": np.__version__,
                        "scipy": scipy.__version__, "python": platform.python_version()}}
    for name in ([a.only] if a.only else sorted(MOLECULES)):
        res[name] = run(name, lambda s: print(s, flush=True))
    Path(a.out).write_text(json.dumps(res, indent=1, allow_nan=False))


if __name__ == "__main__":
    main()
