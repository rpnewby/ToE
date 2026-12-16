"""C09: benzene, delocalisation and three definitions of aromaticity (G10).

Conditional reference calculation (C00 held). Pre-registered in C09-PREREGISTRATION.md. No target
geometry or energy enters: benzene is optimised from Kekule-alternated and puckered starts,
1,3-butadiene (the non-aromatic control) from starts with equal C-C bonds, and only
c09_compare.py, afterwards, reads the reference bond lengths.

Stages (each written to the result file as it completes):
1. MP2/cc-pVDZ (frozen core) minima of benzene (6 starts), trans-1,3-butadiene (2 starts) and
   ethylene (1 start), BFGS on analytic gradients; central-difference Hessians of analytic
   gradients at each molecule's lowest structure, restricted to internal motions.
2. MP2/cc-pVTZ re-optimisation of each molecule from its lowest cc-pVDZ structure.
3. At the cc-pVTZ structures: bond lengths, ring angles, planarity, HOMA (structural
   definition), Mayer bond orders of the RHF/cc-pVTZ density (electronic definition), and the
   homodesmotic stabilisation 3 E(butadiene) - E(benzene) - 3 E(ethylene) at MP2/cc-pVTZ
   (energetic definition).
"""
import argparse
import itertools
import json
import math
import platform
from pathlib import Path

import numpy as np

from c07 import BOHR, internal_basis

SCF_TOL = 1e-11
GTOL = 3e-5
MAXITER = 150
HESS_STEP = 2e-3
SEED = 9
MAX_MEMORY = 12000
BASES = ("cc-pvdz", "cc-pvtz")
HARTREE_KJMOL = 2625.4996394798254
# HOMA (Krygowski 1993), definition constants for C-C bonds, not targets.
HOMA_R_OPT = 1.388
HOMA_ALPHA = 257.7
CC_MAX = 1.65     # A, bond detection
CH_MAX = 1.25


class EnergyError(RuntimeError):
    pass


def checked(value, converged, what):
    value = float(value)
    if not converged or not math.isfinite(value):
        raise EnergyError(f"{what}: not converged or not finite ({value})")
    return value


def molecule(symbols, x_bohr, basis):
    from pyscf import gto
    xyz = np.asarray(x_bohr, float).reshape(-1, 3)
    return gto.M(atom=[[s, tuple(p)] for s, p in zip(symbols, xyz)], unit="Bohr", basis=basis,
                 verbose=0, max_memory=MAX_MEMORY)


def rhf(mol, what):
    from pyscf import scf
    mf = scf.RHF(mol)
    mf.conv_tol = SCF_TOL
    checked(mf.kernel(), mf.converged, f"{what} RHF")
    return mf


def mp2_energy_gradient(symbols, x, basis):
    from pyscf import mp
    mf = rhf(molecule(symbols, x, basis), basis)
    m = mp.MP2(mf, frozen=symbols.count("C"))
    m.kernel()
    e = checked(m.e_tot, True, "MP2")
    g = np.asarray(m.nuc_grad_method().kernel(), float).reshape(-1)
    if not np.all(np.isfinite(g)):
        raise EnergyError("MP2 gradient not finite")
    return e, g


# ---- starts (angstrom, converted to bohr) ----

def _hydrogens(carbons, bonds, n_h):
    """Planar hydrogens at 1.09 A: one opposite the C neighbours' mean direction, or two at
    +-120 degrees from a single C neighbour."""
    out = []
    for i, c in enumerate(carbons):
        nbrs = [carbons[j] for a, b in bonds for j in ((b,) if a == i else (a,) if b == i else ())]
        us = [(n - c) / np.linalg.norm(n - c) for n in nbrs]
        if n_h[i] == 1:
            d = -sum(us)
            out.append(c + 1.09 * d / np.linalg.norm(d))
        elif n_h[i] == 2:
            u = us[0]
            for s in (1, -1):
                t = math.radians(120) * s
                r = np.array([[math.cos(t), -math.sin(t), 0], [math.sin(t), math.cos(t), 0], [0, 0, 1]])
                out.append(c + 1.09 * (r @ u))
    return out


def kekule_benzene(a, b):
    """Planar hexagon with 120 degree angles and sides alternating a, b (closes exactly)."""
    p, carbons = np.zeros(3), []
    for k in range(6):
        carbons.append(p.copy())
        t = math.radians(60 * k)
        p = p + (a if k % 2 == 0 else b) * np.array([math.cos(t), math.sin(t), 0.0])
    carbons = np.array(carbons) - np.mean(carbons, axis=0)
    hs = [c + 1.09 * c / np.linalg.norm(c) for c in carbons]
    return ("C",) * 6 + ("H",) * 6, np.vstack([carbons, hs])


def butadiene_equal():
    """s-trans zigzag with every C-C 1.40 A and 120 degree angles."""
    L = 1.40
    d = [np.array([L, 0, 0]), L * np.array([math.cos(math.pi / 3), math.sin(math.pi / 3), 0]), np.array([L, 0, 0])]
    carbons = [np.zeros(3)]
    for v in d:
        carbons.append(carbons[-1] + v)
    carbons = np.array(carbons)
    hs = _hydrogens(carbons, [(0, 1), (1, 2), (2, 3)], [2, 1, 1, 2])
    return ("C",) * 4 + ("H",) * 6, np.vstack([carbons, hs])


def ethylene_equal():
    carbons = np.array([[0.0, 0, 0], [1.40, 0, 0]])
    hs = _hydrogens(carbons, [(0, 1)], [2, 2])
    return ("C",) * 2 + ("H",) * 4, np.vstack([carbons, hs])


def starts():
    """{molecule: (symbols, [x0 in bohr])}, seeded."""
    rng = np.random.default_rng(SEED)
    sym_b, k1 = kekule_benzene(1.34, 1.48)
    _, k2 = kekule_benzene(1.48, 1.34)
    pucker = np.zeros_like(k1)
    pucker[:6, 2] = 0.15 * np.array([1, -1, 1, -1, 1, -1])
    noisy = lambda x, s: x + rng.normal(scale=s, size=x.shape)
    benz = [k1, k2, noisy(k1, 0.05), noisy(k2, 0.05), noisy(k1 + pucker, 0.05), noisy(k2 + pucker, 0.05)]
    sym_d, d0 = butadiene_equal()
    buta = [noisy(d0, 0.05), noisy(d0, 0.05)]
    sym_e, e0 = ethylene_equal()
    eth = [noisy(e0, 0.03)]
    to_bohr = lambda xs: [np.asarray(x, float).reshape(-1) / BOHR for x in xs]
    return {"benzene": (sym_b, to_bohr(benz)), "butadiene": (sym_d, to_bohr(buta)),
            "ethylene": (sym_e, to_bohr(eth))}


# ---- structure analysis (angstrom) ----

def bonds(symbols, x_bohr):
    xyz = np.asarray(x_bohr, float).reshape(-1, 3) * BOHR
    cc, ch = [], []
    for i, j in itertools.combinations(range(len(symbols)), 2):
        d = float(np.linalg.norm(xyz[i] - xyz[j]))
        pair = {symbols[i], symbols[j]}
        if pair == {"C"} and d < CC_MAX:
            cc.append((i, j, d))
        elif pair == {"C", "H"} and d < CH_MAX:
            ch.append((i, j, d))
    return cc, ch


def homa(lengths):
    return 1.0 - HOMA_ALPHA / len(lengths) * sum((HOMA_R_OPT - r) ** 2 for r in lengths)


def ring_angles(symbols, x_bohr, cc):
    xyz = np.asarray(x_bohr, float).reshape(-1, 3)
    out = []
    for i in range(len(symbols)):
        nb = [b if a == i else a for a, b, _ in cc if i in (a, b)]
        if len(nb) == 2:
            u, v = xyz[nb[0]] - xyz[i], xyz[nb[1]] - xyz[i]
            out.append(math.degrees(math.acos(max(-1.0, min(1.0, u @ v / np.linalg.norm(u) / np.linalg.norm(v))))))
    return out


def planarity(x_bohr):
    """Largest distance (A) of an atom from the least-squares plane."""
    xyz = np.asarray(x_bohr, float).reshape(-1, 3) * BOHR
    c = xyz - xyz.mean(axis=0)
    n = np.linalg.svd(c)[2][-1]
    return float(np.max(np.abs(c @ n)))


def structure(symbols, x_bohr):
    cc, ch = bonds(symbols, x_bohr)
    out = {"cc_A": [d for _, _, d in cc], "ch_A": [d for _, _, d in ch],
           "cc_pairs": [[i, j] for i, j, _ in cc], "planarity_A": planarity(x_bohr),
           "ring_angles_deg": ring_angles(symbols, x_bohr, cc)}
    out["homa"] = homa(out["cc_A"]) if out["cc_A"] else None
    return out


def mayer(symbols, x_bohr, basis, pairs):
    """Mayer bond orders of the RHF density for the given atom pairs."""
    mol = molecule(symbols, x_bohr, basis)
    mf = rhf(mol, "Mayer")
    ps = mf.make_rdm1() @ mf.get_ovlp()
    sl = mol.aoslice_by_atom()
    out = []
    for i, j in pairs:
        a, b = slice(sl[i][2], sl[i][3]), slice(sl[j][2], sl[j][3])
        out.append(float(np.sum(ps[a, b] * ps[b, a].T)))
    return out


# ---- the run ----

def optimise(fg, x0, log):
    from scipy.optimize import minimize
    res = minimize(fg, np.asarray(x0, float), jac=True, method="BFGS",
                   options={"gtol": GTOL, "maxiter": MAXITER})
    log(f"  converged={res.success} nit={res.nit} E={res.fun:.10f}")
    return res


def hessian_internal(grad, x, step=HESS_STEP):
    x = np.asarray(x, float)
    H = np.zeros((len(x), len(x)))
    for k in range(len(x)):
        e = np.zeros(len(x))
        e[k] = step
        H[:, k] = (grad(x + e) - grad(x - e)) / (2 * step)
    H = (H + H.T) / 2
    V = internal_basis(x)
    return [float(v) for v in np.linalg.eigvalsh(V.T @ H @ V)]


def run(res, log=print, save=lambda: None):
    """Fill `res` stage by stage, so a failure keeps everything computed before it. `save` is
    called after every completed start and stage (Amendment 2), so a killed run keeps them too."""
    st = starts()
    dz, tz = BASES
    res["dz"], res["tz"] = {}, {}
    for name, (symbols, xs) in st.items():
        fg = lambda x, s=symbols: mp2_energy_gradient(s, x, dz)
        runs = res["dz"].setdefault(name, {"runs": []})["runs"]
        for k, x0 in enumerate(xs):
            log(f"{name} start {k} ({dz})")
            try:
                r = optimise(fg, x0, log)
                runs.append({"start": k, "converged": bool(r.success), "energy_mp2": float(r.fun),
                             "x_bohr": [float(v) for v in r.x], "structure": structure(symbols, r.x)})
            except EnergyError as e:
                log(f"  failed: {e}")
                runs.append({"start": k, "converged": False, "error": str(e)})
            save()
    for name, (symbols, _) in st.items():
        conv = [r for r in res["dz"][name]["runs"] if r["converged"]]
        if not conv:
            continue
        best = min(conv, key=lambda r: r["energy_mp2"])
        log(f"{name} Hessian ({dz})")
        res["dz"][name]["lowest_start"] = best["start"]
        res["dz"][name]["internal_eigenvalues"] = hessian_internal(
            lambda x, s=symbols: mp2_energy_gradient(s, x, dz)[1], np.array(best["x_bohr"]))
        save()
    for name, (symbols, _) in st.items():
        if "lowest_start" not in res["dz"][name]:
            continue
        x0 = next(r for r in res["dz"][name]["runs"] if r["start"] == res["dz"][name]["lowest_start"])["x_bohr"]
        log(f"{name} ({tz})")
        r = optimise(lambda x, s=symbols: mp2_energy_gradient(s, x, tz), x0, log)
        s = structure(symbols, r.x)
        res["tz"][name] = {"converged": bool(r.success), "energy_mp2": float(r.fun),
                           "x_bohr": [float(v) for v in r.x], "structure": s}
        save()
        res["tz"][name]["mayer_cc"] = mayer(symbols, r.x, tz, s["cc_pairs"])
        save()
    t = res["tz"]
    if all(m in t for m in ("benzene", "butadiene", "ethylene")):
        res["homodesmotic_kjmol"] = (3 * t["butadiene"]["energy_mp2"] - t["benzene"]["energy_mp2"]
                                     - 3 * t["ethylene"]["energy_mp2"]) * HARTREE_KJMOL


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    import pyscf
    import scipy
    res = {"schema": "TOE.CHEM.C09.RESULT.v1",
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
