# C06 pre-registration: H2O and CO2 minimum-energy geometries from several starts (G10)

Registered 16 December 2026, before any C06 geometry was computed.

## Status

Conditional reference calculation. Classification `CONVENTIONAL_REFERENCE_ONLY`. C00 is held:
the Coulomb Hamiltonian, nuclear charges and the basis are imported premises, not derived. A
pass or a failure says how well this conventional protocol reproduces measured geometries. It
says nothing native.

## Question

Does the minimum-energy geometry of each molecule come out the same from every starting geometry
in a fixed grid? Does it match the measured equilibrium geometry? Is H2O bent and CO2 linear?
No target bond length or angle enters the computation.

## Protocol (`c06.py`)

- **Method:** CCSD(T)/cc-pVTZ on an RHF reference, frozen core: O 1s for H2O; C 1s and both
  O 1s for CO2. Every SCF and CCSD energy must converge and be finite, or the run stops.
- **Coordinates:** internal coordinates (r1, r2, θ). The central atom (O, or C) is at the
  origin. The optimiser can break the symmetry of the starts, or restore it, freely.
- **Optimisation:**
  - The gradient is a central finite difference of the energy, with steps 0.001 Å and 0.1°.
  - SciPy BFGS runs with a gradient tolerance of 2×10⁻⁵ Eh per Å or per radian, at most 60
    iterations.
- **Starts:** r2 = r1 + 0.02 Å, so no start is symmetric.
  - H2O: r1 ∈ {0.85, 1.10} Å, θ ∈ {70°, 100°, 130°, 160°, 175°} (10 starts).
  - CO2: r1 ∈ {1.05, 1.30} Å, θ ∈ {110°, 140°, 165°, 178°} (8 starts).
- **Minimum check:** at the lowest optimised point, a central finite-difference Hessian in
  (r1, r2, θ). All eigenvalues positive means a minimum.
- **Reported geometry:** the bond length is the mean of r1 and r2 at the lowest point, and the
  angle is folded into [0°, 180°].

### Why this method

PySCF 2.8's analytic CCSD(T) gradient (`pyscf.grad.ccsd_t`), as called in a pre-registration
check on H2O/cc-pVDZ, did not agree with finite differences of the CCSD(T) energy. Its analytic
CCSD gradient did agree, to 10⁻⁷ Eh/bohr. So energies are differentiated numerically. The
frozen core is the standard choice for a basis without core-correlating functions. It was
chosen after C05, where LiH's bond length failed with all electrons correlated in such a basis;
this is disclosed.

## Comparison (`c06_compare.py`)

The empirical targets are ingested in a separate later step, with source and units, and are
never fed to `c06.py`. Named source: the experimental equilibrium geometries (r_e, θ_e) in the
NIST CCCBDB and the primary papers it cites.

For each molecule:

1. **Agreement:** every start converges, and across all runs every bond length lies within
   0.002 Å and the angle within 0.5°.
2. **Minimum:** all Hessian eigenvalues at the lowest point are positive.
3. **Bond length:** |r − r_e| ≤ 0.005 Å.
4. **Shape:**
   - H2O: |θ − θ_e| ≤ 1.0°.
   - CO2: linear, θ ≥ 179.0°.

C06 passes iff all eight criteria pass.

## Disclosure

The equilibrium geometries of H2O and CO2 are textbook knowledge. Published CCSD(T)/cc-pVTZ
geometries are known to the author to lie within these tolerances, but only roughly; criteria
3 and 4 are therefore a reproduction check, not a blind prediction. Criteria 1 and 2 test
whether the protocol finds one minimum from every start.

A failure on any criterion is recorded and kept; the protocol is not changed to make it pass.

## Amendments

### Amendment 1 (16 December 2026, review of the registration; no C06 result had been read)

- **Incomplete comparisons:** `c06_compare.py` passed a comparison that covered only one
  molecule. C06 now passes only when both molecules are compared and all eight criteria pass.
  A partial comparison is reported as incomplete (`complete: false`, `missing`).
- **No converged start:** if no start of a molecule converged, `c06.py` raised an error at the
  choice of the lowest point and lost every run. It now keeps all runs and records no lowest
  point. Criterion 1 then fails, and criteria 2–4 for that molecule fail as unavailable.
- **Running jobs:** the runs already started from the registration commit keep the original
  code. Their output is identical under the amended code unless no start converges, in which
  case that run stops with an error and is repeated with the amended code.

### Amendment 2 (16 December 2026, after the first CO2 run stopped; no CO2 geometry was read)

- **What happened:** the registered CO2 run (from commit 33cae12) stopped during its first start
  (r1 = 1.05 Å, θ = 110°). A BFGS line search evaluated a trial point far from the start, at
  internal coordinates (1.752, 1.691, 2.295 rad), and CCSD did not converge there. Under the
  registered protocol the whole run then stops. This is recorded as a failure of the registered
  protocol to complete on CO2 and is kept (`results/c06/`).
  The H2O run from the same commit finished all 10 starts; Amendments 1 and 2 do not change
  its output.
- **Change:** an energy that fails to converge anywhere on a start's path now ends that start
  only. The start is recorded as not converged, with the error, and the remaining starts run.
  A Hessian that cannot be evaluated leaves criterion 2 failed as unavailable.
- **Effect on the criteria:** none is relaxed. Criterion 1 still requires every start to
  converge, so a start ended this way fails criterion 1 for that molecule. No optimiser setting,
  step size, convergence threshold or start was changed.
