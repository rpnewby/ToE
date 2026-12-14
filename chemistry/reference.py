"""Bounded conventional references and a separate unverified candidate lane."""
import argparse
import hashlib
import json
import math
import platform
from pathlib import Path
import re
import numpy as np


def atomic_ground(atom, charge, spin, basis):
    from pyscf import gto, scf, fci
    mol = gto.M(atom=f"{atom} 0 0 0", charge=charge, spin=spin,
                basis=basis, unit="Bohr", verbose=0)
    if mol.nelectron == 0:
        return {"energy_hartree": 0.0, "method": "zero-electron clamped atom"}
    mf = (scf.ROHF if spin else scf.RHF)(mol)
    mf.conv_tol = 1e-11
    hf = float(mf.kernel())
    if not mf.converged or not math.isfinite(hf):
        raise RuntimeError("atomic SCF failed")
    result = {"energy_hartree": hf, "hf_energy_hartree": hf, "method": "ROHF" if spin else "RHF"}
    if mol.nelectron > 1:
        solver = fci.FCI(mf)
        solver.conv_tol = 1e-10
        energy, _ = solver.kernel()
        if not solver.converged or not math.isfinite(energy):
            raise RuntimeError("atomic FCI failed")
        result.update(energy_hartree=float(energy), method="FCI")
    return result


def h2_energy(distance, basis):
    from pyscf import gto, scf, fci
    mol = gto.M(atom=f"H 0 0 0; H 0 0 {distance}", unit="Bohr",
                basis=basis, charge=0, spin=0, verbose=0)
    mf = scf.RHF(mol)
    mf.conv_tol = 1e-11
    hf = float(mf.kernel())
    if not mf.converged or not math.isfinite(hf):
        raise RuntimeError("molecular SCF failed")
    solver = fci.FCI(mf)
    solver.conv_tol = 1e-10
    energy, _ = solver.kernel()
    if not solver.converged or not math.isfinite(energy):
        raise RuntimeError("molecular FCI failed")
    return float(energy)


def baseline():
    import pyscf
    import scipy
    import h5py
    pyscf.lib.num_threads(1)
    basis = "cc-pvdz"
    h = atomic_ground("H", 0, 1, basis)
    hp = atomic_ground("H", 1, 0, basis)
    he = atomic_ground("He", 0, 0, basis)
    hep = atomic_ground("He", 1, 1, basis)
    # Fixed, coarse exploratory grid in bohr; no experimental geometry.
    distances = [0.7, 1.0, 1.3, 1.6, 2.0, 3.0, 6.0]
    scan = []
    for distance in distances:
        e = h2_energy(distance, basis)
        scan.append({"distance_bohr": distance, "energy_hartree": e,
                     "relative_to_two_atoms_hartree": e - 2*h["energy_hartree"]})
    minimum = min(scan, key=lambda p: p["energy_hartree"])
    return {
        "schema": "TOE.CHEM.REFERENCE.v1", "classification": "CONVENTIONAL_REFERENCE_ONLY",
        "native_status": "BLOCKED_NO_SOURCE_BOUND_PHYSICS_BRIDGE",
        "software": {"python": platform.python_version(), "pyscf": pyscf.__version__,
                     "numpy": np.__version__, "scipy": scipy.__version__, "h5py": h5py.__version__},
        "inputs": {"basis": basis, "nuclear_model": "clamped point nuclei",
                   "hamiltonian": "nonrelativistic electronic Coulomb",
                   "states": {"H": [0, 1], "H+": [1, 0], "He": [0, 0], "He+": [1, 1],
                              "H2": [0, 0]}, "state_fields": ["charge", "2S"],
                   "distances_bohr": distances, "scf_tol": 1e-11, "fci_tol": 1e-10,
                   "threads": 1},
        "limitations": ["finite basis", "fixed nuclei", "no relativistic or radiative corrections",
                        "no basis-superposition correction", "not empirical comparison",
                        "not a continuous geometry optimisation"],
        "C01": {"H": h, "H+": hp, "ionisation_hartree": hp["energy_hartree"]-h["energy_hartree"],
                "analytic_clamped_ground_hartree": -0.5,
                "analytic_error_hartree": h["energy_hartree"]+0.5},
        "C02": {"He": he, "He+": hep, "ionisation_hartree": hep["energy_hartree"]-he["energy_hartree"],
                "correlation_hartree": he["energy_hartree"]-he["hf_energy_hartree"]},
        "C04": {"H2_scan": scan, "grid_minimum": minimum,
                "He2_status": "DEFERRED_DIFFUSE_BASIS_AND_DISPERSION_CONTROLS"}
    }


def validate_candidate(data):
    """Check representability only; source/proof claims are NOT authenticated."""
    if data.get("units") != "hartree":
        raise ValueError("explicit hartree units required")
    source = data.get("source", {})
    if not isinstance(source, dict) or not isinstance(source.get("object_id"), str) or not source["object_id"].strip():
        raise ValueError("source object_id required")
    if not isinstance(source.get("sha256"), str) or not re.fullmatch(r"[0-9a-f]{64}", source["sha256"]):
        raise ValueError("source sha256 required")
    if not isinstance(source.get("premises"), list) or not all(isinstance(p, str) and p.strip() for p in source["premises"]):
        raise ValueError("explicit premise list required")
    h1, h2 = np.asarray(data["h1"]), np.asarray(data["h2"])
    if h1.ndim != 2 or not 1 <= h1.shape[0] <= 8 or h1.shape[0] != h1.shape[1]:
        raise ValueError("square h1, 1..8 orbitals required")
    n = h1.shape[0]
    if h2.shape != (n,)*4:
        raise ValueError("h2 must have shape (n,n,n,n)")
    for h in (h1, h2):
        if h.dtype.kind not in "fiu" or not np.isfinite(h).all():
            raise ValueError("only finite real numeric integrals supported")
    # Require the real Coulomb chemist's-integral symmetries. Do not repair.
    if not np.allclose(h1,h1.T,rtol=0,atol=1e-10):
        raise ValueError("h1 non-Hermitian")
    for perm in ((1,0,2,3),(0,1,3,2),(2,3,0,1)):
        if not np.allclose(h2,h2.transpose(perm),rtol=0,atol=1e-10):
            raise ValueError("h2 symmetry incompatible with adapter")
    nelec = data.get("nelec")
    if not isinstance(nelec,list) or len(nelec)!=2 or any(type(x) is not int or not 0<=x<=n for x in nelec) or sum(nelec)==0:
        raise ValueError("explicit nonempty spin populations within orbital capacity required")
    constant = data.get("constant_energy_hartree")
    if type(constant) not in (int,float) or not math.isfinite(constant):
        raise ValueError("explicit finite constant energy required")
    return h1.astype(float), h2.astype(float), tuple(nelec), float(constant)


def candidate(raw):
    import pyscf
    from pyscf import fci
    data = json.loads(raw)
    h1,h2,nelec,constant = validate_candidate(data)
    pyscf.lib.num_threads(1)
    solver = fci.direct_spin1.FCI()
    solver.conv_tol = 1e-10
    e,_ = solver.kernel(h1,h2,h1.shape[0],nelec,ecore=constant)
    if not solver.converged or not math.isfinite(e):
        raise RuntimeError("candidate FCI failed")
    return {"schema":"TOE.CHEM.CANDIDATE.v1",
            "classification":"CANDIDATE_NUMERICAL_EVIDENCE_UNVERIFIED_SOURCE",
            "input_sha256":hashlib.sha256(raw).hexdigest(),"source":data["source"],
            "pyscf":pyscf.__version__,"energy_hartree":float(e),
            "limitations":["finite real spin-independent one/two-body Hamiltonian",
                           "fermionic FCI representation imported", "no source or proof verification",
                           "no chemical observable map verified"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args=parser.parse_args()
    result=candidate(args.candidate.read_bytes()) if args.candidate else baseline()
    with args.output.open("x", encoding="utf-8") as out:
        json.dump(result, out, indent=2, allow_nan=False)
        out.write("\n")


if __name__ == "__main__":
    main()
