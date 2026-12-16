"""C05 (LiH and HF): conventional reference polarity, dipole moment and bond length.

Pre-registered in chemistry/C05-PREREGISTRATION.md before any C05 energy was computed or any
empirical target was ingested. Classification: CONVENTIONAL_REFERENCE_ONLY (conditional; C00 held).

Inputs: nuclear charges, electron counts, nuclear masses and a fixed grid of internuclear
distances. No charges, electronegativities, dipole moments or bond lengths are inputs. The
molecule lies on the z axis with the heavy atom at the origin and H at +z, so the sign of the
dipole's z component gives the polarity: positive means the H end is positive.

Electronic protocol: RHF, then all-electron CCSD(T), basis aug-cc-pVQZ. The dipole is the
finite-field derivative -dE/dF of the CCSD(T) energy (four-point central difference, F = 0.002
au), nuclear and electronic parts together. Nuclear motion (J = 0) on the computed curve gives
the v = 0 wavefunction, and the reported dipole is its average <0|mu(R)|0>, the quantity
measured by molecular-beam Stark spectroscopy.
"""
import argparse
import json
import platform
from pathlib import Path

import numpy as np

from c04 import curve_minimum, potential_on, reduced_mass

BASIS = "aug-cc-pvqz"
SCF_TOL = 1e-11
FIELD = 0.002
NUC_STEP = 0.001

# Atomic masses in u, AME2020; nuclear mass = atomic mass - Z electron masses.
ATOMIC_MASS_U = {"H": 1.00782503224, "Li": 7.0160034366, "F": 18.998403162}
Z = {"H": 1, "Li": 3, "F": 9}

# Grids reach at least six ground-state widths either side of the minimum (estimated from typical
# hydride force constants), so the Dirichlet ends do not perturb v = 0 (tests/test_c05.py).
HEAVY = {"LiH": "Li", "HF": "F"}       # the heavy atom of each molecule (C05 amendment 1)

GRIDS = {"LiH": [round(1.8 + 0.1 * i, 1) for i in range(31)],      # 1.8 .. 4.8 bohr
         "HF": [round(1.0 + 0.05 * i, 2) for i in range(33)]}      # 1.0 .. 2.6 bohr


def nuclear_mass_me(el, amu2au):
    return ATOMIC_MASS_U[el] * amu2au - Z[el]


def four_point_derivative(e_m2, e_m1, e_p1, e_p2, h):
    """dE/dF from E(-2h), E(-h), E(h), E(2h): error O(h^4)."""
    return (8 * (e_p1 - e_m1) - (e_p2 - e_m2)) / (12 * h)


def vibrational_ground(r, v, mu, step=NUC_STEP):
    """Lowest J = 0 level and its normalised wavefunction on [r[0], r[-1]] (Dirichlet ends)."""
    from scipy.sparse import diags
    from scipy.sparse.linalg import eigsh
    grid = np.arange(r[0], r[-1] + step / 2, step)
    pot = potential_on(grid, r, v)
    kin = 1.0 / (2.0 * mu * step ** 2)
    off = -kin * np.ones(len(grid) - 1)
    h = diags([pot + 2 * kin, off, off], [0, 1, -1], format="csc")
    vals, vecs = eigsh(h, k=1, sigma=float(np.min(pot)) - 1e-6, which="LM")
    psi = vecs[:, 0]
    psi = psi / np.sqrt(np.sum(psi ** 2) * step)
    return float(vals[0]), grid, psi


def vibrational_average(r, values, grid, psi, step=NUC_STEP):
    """<psi| f(R) |psi> with f the cubic spline through (r, values)."""
    from scipy.interpolate import CubicSpline
    f = CubicSpline(np.asarray(r, float), np.asarray(values, float))(grid)
    return float(np.sum(psi ** 2 * f) * step)


def energy_in_field(heavy, rb, field):
    """CCSD(T) energy with a uniform field along z (E = E0 + F * sum_i z_i - F * sum_A Z_A z_A)."""
    from pyscf import gto, scf, cc
    mol = gto.M(atom=f"{heavy} 0 0 0; H 0 0 {rb}", unit="Bohr", basis=BASIS, verbose=0)
    mol.set_common_orig((0, 0, 0))
    zint = mol.intor("int1e_r", comp=3)[2]
    nuc_dip = sum(mol.atom_charge(i) * mol.atom_coord(i)[2] for i in range(mol.natm))
    mf = scf.RHF(mol)
    mf.conv_tol = SCF_TOL
    h0 = mf.get_hcore()
    mf.get_hcore = lambda *a: h0 + field * zint
    mf.energy_nuc = lambda *a: mol.energy_nuc() - field * nuc_dip
    mf.kernel()
    if not mf.converged:
        raise RuntimeError(f"RHF not converged: {heavy}H R={rb} F={field}")
    mycc = cc.CCSD(mf)
    mycc.conv_tol = 1e-10
    mycc.kernel()
    if not mycc.converged:
        raise RuntimeError(f"CCSD not converged: {heavy}H R={rb} F={field}")
    return float(mycc.e_tot + mycc.ccsd_t())


def run_molecule(name, log):
    from pyscf.data import nist
    heavy = HEAVY[name]
    points = []
    for rb in GRIDS[name]:
        e = {f: energy_in_field(heavy, rb, f * FIELD) for f in (-2, -1, 0, 1, 2)}
        mu_z = -four_point_derivative(e[-2], e[-1], e[1], e[2], FIELD)
        points.append({"r_bohr": rb, "energy_hartree": e[0], "dipole_z_au": mu_z,
                       "field_energies": {str(k): v for k, v in e.items()}})
        log(f"{name} R={rb} E={e[0]:.10f} mu_z={mu_z:+.5f}")
    r = [p["r_bohr"] for p in points]
    v = [p["energy_hartree"] for p in points]
    mus = [p["dipole_z_au"] for p in points]
    red = reduced_mass(nuclear_mass_me(heavy, nist.AMU2AU), nuclear_mass_me("H", nist.AMU2AU))
    vmin = min(v)
    e0, grid, psi = vibrational_ground(r, [x - vmin for x in v], red)
    re_b, _ = curve_minimum(r, v)
    from scipy.interpolate import CubicSpline
    mu_re = float(CubicSpline(np.asarray(r), np.asarray(mus))(re_b))
    return {"points": points, "reduced_mass_me": red, "r_e_bohr": re_b, "dipole_z_at_re_au": mu_re,
            "dipole_z_v0_au": vibrational_average(r, mus, grid, psi), "v0_energy_above_min_hartree": e0}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--only", choices=list(GRIDS))
    args = ap.parse_args()
    import pyscf
    from pyscf import lib
    from pyscf.data import nist
    lib.num_threads(1)
    log = lambda s: print(s, flush=True)
    result = {"schema": "TOE.CHEM.C05.v1", "classification": "CONVENTIONAL_REFERENCE_ONLY",
              "c00": "held", "basis": BASIS, "field_au": FIELD, "atomic_mass_u_ame2020": ATOMIC_MASS_U,
              "orientation": "heavy atom at origin, H at +z; dipole_z > 0 means the H end is positive",
              "units": {"au_to_debye": nist.AU2DEBYE, "bohr_to_angstrom": nist.BOHR},
              "software": {"python": platform.python_version(), "pyscf": pyscf.__version__,
                           "numpy": np.__version__}}
    for name in ([args.only] if args.only else list(GRIDS)):
        result[name] = run_molecule(name, log)
    Path(args.out).write_text(json.dumps(result, indent=1))


if __name__ == "__main__":
    main()
