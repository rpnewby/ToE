# C08 pre-registration: the water dimer, with dissociation and basis controls (G10)

Registered 16 December 2026, before any C08 result was computed.

## Status

Conditional reference calculation. Classification `CONVENTIONAL_REFERENCE_ONLY`. C00 is held:
the Coulomb Hamiltonian, nuclear charges, isotope masses and the basis sets are imported
premises, not derived. A result says how well this conventional protocol reproduces a measured
noncovalent binding energy. It says nothing native.

## Question

Starting from random relative orientations of two generic water monomers, does the protocol
find a bound minimum? Does the interaction vanish on dissociation? Does it behave as basis-set
theory requires? Does it reproduce the measured dissociation energy D₀?

## Protocol (`c08.py`)

1. **Geometry:**
   - **Optimisation:** MP2/aug-cc-pVTZ with the O 1s orbitals frozen, using analytic gradients
     and SciPy BFGS on Cartesian coordinates. The gradient tolerance is 3×10⁻⁵ Eh/bohr, with at
     most 150 iterations.
   - **Monomer start:** a generic geometry (O–H 1.0 Å, 100°), not a target.
   - **Dimer starts:** 3 seeded starts (`default_rng(8)`), each placing two generic monomers in
     random orientations with O–O 2.9 Å along a random direction. Any start with an
     intermolecular distance below 1.5 Å is rejected.
   - **Hessians:** at the monomer and at the lowest converged dimer, central differences of
     analytic gradients (step 0.002 bohr). Internal eigenvalues are taken with translations and
     rotations projected out. Harmonic wavenumbers come from the mass-weighted Hessian, with
     ¹⁶O and ¹H masses.
2. **Interaction energy** at the lowest dimer geometry, counterpoise-corrected (CP, monomers in
   the dimer basis) and uncorrected (monomers in their own basis):
   - MP2 in aug-cc-pVDZ, aug-cc-pVTZ and aug-cc-pVQZ, and CCSD(T) in aug-cc-pVTZ, all frozen
     core.
   - The complete-basis estimate is MP2 extrapolated from TZ and QZ (Hartree–Fock at QZ,
     correlation as X⁻³), plus the CP CCSD(T) − MP2 difference in aug-cc-pVTZ.
3. **Binding energies:**
   - D_e = −E_int(CP) − E_def, where E_def is the CCSD(T)/aug-cc-pVTZ energy needed to deform
     both monomers from their own minimum to their geometry in the dimer.
   - D₀ = D_e − ΔZPE, from harmonic zero-point energies.
4. **Dissociation:** the CP CCSD(T)/aug-cc-pVDZ interaction energy, with monomer B translated
   rigidly along the O–O axis by 0, 0.5, 1, 2, 4 and 7 Å.

**Failure handling:** a failed SCF or CCSD convergence ends that dimer start, or, outside the
starts, ends the run. Everything computed so far is kept, and criteria needing missing stages
fail as unavailable.

## Criteria (`c08_compare.py`)

The reference is ingested in a separate later step and never read by `c08.py`. The named
source is the measured D₀ of Rocher-Casterline, Ch'ng, Mollner and Reisler, J. Chem. Phys. 134,
211101 (2011).

1. **Minimum:** the monomer optimisation and the lowest dimer's optimisation both converged
   (Amendment 1), and every internal Hessian eigenvalue is positive, all 12 for the lowest dimer
   and all 3 for the monomer.
2. **Dissociation:** the scan energies rise strictly with separation from a negative value at
   the minimum. At the last point (+7 Å) their magnitude is below 5% of the value at the
   minimum. This allows for the slow dipole–dipole tail, which is still a few tenths of a
   kJ/mol at 10 Å. A fixed absolute threshold was considered and rejected for that reason
   before registration.
3. **Basis control:** the MP2 basis-set superposition error |E_unc − E_CP| decreases strictly
   from aug-cc-pVDZ to TZ to QZ. The CP and uncorrected extrapolated MP2 interaction energies
   agree within 0.3 kJ/mol.
4. **Dissociation energy:** |D₀ − D₀(ref)| ≤ 1.0 kJ/mol.

C08 passes iff all four criteria pass. Agreement between the three dimer starts is reported but
is not a criterion: the water dimer has several stationary points.

## Disclosure

- **Known answers:** the water dimer's D₀ (about 13.2 kJ/mol) and D_e (about 21 kJ/mol) are
  known to the author. Criterion 4 is a reproduction check, not a blind prediction.
- **Approximations:**
  - Harmonic zero-point energies at MP2/aug-cc-pVTZ omit anharmonicity. This is an expected
    error of a few tenths of a kJ/mol in ΔZPE, and the 1.0 kJ/mol tolerance was set with that
    in mind.
  - CCSD(T) is not extrapolated beyond aug-cc-pVTZ.
- **Lessons from C06 and C07:** the failure handling and the lambda-free gradient method (MP2,
  whose analytic gradient needs no amplitude equations) follow those experiences.
- **Checks before registration:** 6 logic tests, and a run of the whole pipeline with small
  basis sets.

A failure on any criterion is recorded and kept; the protocol is not changed to make it pass.

## Amendments

### Amendment 1 (16 December 2026, before any C08 result was read)

Codex's review of the registration found two gaps, and both are fixed in `c08.py` and
`c08_compare.py`:

- **Convergence in criterion 1:** criterion 1 ignored the recorded `converged` flags, so a
  monomer optimisation stopped at its iteration limit could still pass on positive curvature at
  a nonstationary geometry. It now also requires both optimisations to have converged.
- **Keeping partial results:** the failure handling promised to keep everything computed so
  far, but interaction energies were stored only once all three bases finished, and the scan
  only once every point finished. Both are now stored as each step completes. The basis-level
  summary is stored before the deformation calculations. In the comparison, criterion 3 needs
  only the interaction energies and criterion 4 only the binding energies.

**Provenance:**
- The C08 run started from the registration commit (dce9211) before this amendment, and its
  log so far records only the monomer optimisation (converged) and the start of the dimer
  optimisations. It continues.
- The amended code computes the same quantities in the same order. It differs from the
  registration only in what a failed run keeps and in criterion 1's convergence requirement,
  which the comparison reads from the stored flags.
- If the running job stops on an error, C08 is run again from the amendment commit, and both
  logs are kept.
- **What happened:** the job was killed (SIGKILL, 16:05) after the monomer step, while the
  author ran a memory-heavy benzene timing test on the same machine. No result file was written.
  Its log is kept as `results/c08/stopped/c08-dce9211.log`. C08 was started again at 16:32 from
  8e018ae, whose `c08.py` and `c08_compare.py` are identical to the amendment commit's, and it
  runs alone.

### Amendment 2 (16 December 2026, before any C08 result was read)

Codex's review of Amendment 1 found that keeping partial scans opened a gap in criterion 2.
`c08_compare.py` accepted any scan of at least two points and read its last point as the
registered +7 Å endpoint. A scan stopped early by an energy failure could therefore pass on a
small value at a shorter separation. Criterion 2 now requires the scan to contain every
registered shift (0, 0.5, 1, 2, 4 and 7 Å) in order. A shorter scan fails, and its points are
still reported. The criterion's wording is unchanged; this makes the code read it as written.

**Provenance:** `c08.py` is unchanged, so the run started at 16:32 continues. Its comparison
uses this amended `c08_compare.py`. No C08 result file existed when the change was made.

### Amendment 3 (16 December 2026, before any C08 result was read)

Codex found that `c08.py` stored the optimised monomer only after its Hessian. A failure in the
Hessian would therefore lose a completed optimisation, against Amendment 1's rule that a failed
run keeps everything computed before the failure. The monomer is now stored as soon as its
optimisation ends, and its eigenvalues and harmonic wavenumbers are added after the Hessian. When
either Hessian is missing, criterion 1 reports itself unavailable instead of stopping the
comparison. No quantity, order of computation or criterion changes.

**Provenance:** the running job (started 16:32 from 8e018ae) completed the monomer Hessian
before this change; its log shows the dimer optimisations under way. This change affects only
what a failure at that step would keep, so it cannot affect that run, which continues. A rerun,
if one is needed, uses the amended code.
