# C10 pre-registration: a small reaction network

Committed before any C10 result is computed. C10 is a conditional reference calculation: C00
(the physics bridge) stays held, the electronic Hamiltonian, nuclear masses and units are
imported premises, and nothing here is native. Rule for G10 (owner, 15 December 2026):
conditional C01-C10 reference calculations continue, labelled conditional, with comparisons
pre-registered.

## Question

Given only the non-relativistic Born-Oppenheimer electronic Hamiltonian, does a standard
correlated calculation reproduce:

1. the enthalpies of five reactions among eight small molecules;
2. the classical barrier of the simplest reaction, H + H2 -> H2 + H;
3. the measured thermal rate constant of D + H2 -> HD + H?

Each step brings one explicit, named assumption: harmonic vibrations, the rigid rotor, the
ideal gas, and conventional transition-state theory with Wigner's tunnelling factor.

## Reactions

| | Reaction |
| --- | --- |
| R1 | N2 + 3 H2 -> 2 NH3 |
| R2 | CO + H2O -> CO2 + H2 |
| R3 | CH4 + H2O -> CO + 3 H2 |
| R4 | CH4 + 2 O2 -> CO2 + 2 H2O |
| R5 | 2 H2 + O2 -> 2 H2O |

## Protocol (`c10.py`)

PySCF 2.8.0. Electrons in all-electron Gaussian bases; core orbitals frozen in the correlation
treatment (1s of C, N and O).

1. **Structures and vibrations.**
   - MP2/aug-cc-pVTZ minima of H2, N2, O2 (triplet, UMP2), CO, CO2, H2O, NH3 and CH4.
   - BFGS on analytic gradients (gradient tolerance 3e-5 Eh/bohr) from fixed rough starting
     shapes. Shape finding was tested in C06 and C07 and is not repeated.
   - Cartesian Hessians by central differences of analytic gradients (step 2e-3 bohr).
   - Harmonic wavenumbers with translations and rotations projected out. Masses are those of
     the most abundant isotopes.
2. **Electronic energies.**
   - CCSD(T) at aug-cc-pVTZ and aug-cc-pVQZ, at the stage-1 structures.
   - Open shells use UHF started from the ROHF density at the same structure, followed by
     UCCSD(T). This is a deterministic choice that varies continuously with the structure.
   - Complete-basis-set estimate: HF at aug-cc-pVQZ, plus correlation extrapolated as X^-3 from
     X = 3, 4.
3. **H + H2 structures.**
   - UCCSD(T)/aug-cc-pVTZ (exact CCSD for H2).
   - The H2 minimum is found by a one-dimensional minimisation over the bond length.
   - The collinear symmetric H3 stationary point is found by a one-dimensional minimisation
     along the line r1 = r2 = r.
   - Cartesian Hessians come from energy differences (step 5e-3 bohr). The full-space Hessian
     decides whether the H3 point is a first-order saddle, so the symmetric collinear ansatz is
     tested, not assumed.
4. **Barrier.**
   - V = E(H3) - E(H) - E(H2), from UCCSD(T) at aug-cc-pVTZ and aug-cc-pVQZ at the stage-3
     structures, extrapolated as in stage 2.
   - Plus FCI - UCCSD(T) for H3 at aug-cc-pVDZ. For three electrons, FCI is exact within the
     basis.
5. **Derived (function `derive`, no further electronic structure).**
   - **Assumptions:** ideal gas at 1 bar; rigid rotor; harmonic oscillator; electronic
     degeneracy 3 for O2 and 2 for H, D and the H3 saddle.
   - **Reaction enthalpies** Delta_r H(298.15 K) from the CBS energies, harmonic zero-point
     energies and these thermal terms.
   - **Reported only:** Delta_r G(298.15 K), and the equilibrium constant of R1 at 298.15 K and
     700 K.
   - **Rate constant** of D + H2 -> HD + H at 700, 1000 and 1500 K, by conventional
     transition-state theory:
     - The saddle is D-H-H at the stage-3 H3 structure.
     - The barrier is the stage-4 classical barrier plus the harmonic zero-point difference.
     - Symmetry numbers 2 (H2) and 1 (D-H-H) in the rotational partition functions supply the
       reaction-path degeneracy 2.
     - Wigner's factor is kappa = 1 + (h c |nu_im| / k T)^2 / 24.

A failure stops the run and keeps every stage computed before it. The result file is written
atomically (a temporary file, then a rename) after every stage, so a run killed from outside
keeps its completed stages too.

## Criteria (`c10_compare.py`)

1. **Stationary points.**
   - Every stage-1 optimisation converges, with all harmonic wavenumbers real: 3N - 5 for the
     linear molecules, 3N - 6 otherwise.
   - Both stage-3 minimisations converge.
   - H2 has one real mode.
   - The H3 point has exactly one imaginary mode among its four.
2. **Barrier.**
   - The classical barrier lies within 0.4 kJ/mol of the Born-Oppenheimer reference (Peterson,
     Woon and Dunning 1994, 9.60 +- 0.02 kcal/mol).
   - The saddle H-H distance lies within 0.003 A of the reference saddle structure.
3. **Reaction enthalpies.** Each of R1-R5 lies within 4.2 kJ/mol (1 kcal/mol) of Delta_r H(298.15
   K) from Active Thermochemical Tables (ATcT) heats of formation. Each reaction is reported
   separately. The criterion passes only if all five do.
4. **Rate.**
   - At each of 700, 1000 and 1500 K, the computed D + H2 rate constant lies within a factor 2 of
     the measured Arrhenius fit from the flash-photolysis shock-tube study over 655-1979 K (OSTI
     6902675): k = 3.76e-10 exp(-4985 K / T) cm^3 molecule^-1 s^-1, quoted to +-28 %.
   - The values are ingested from that record, and its authorship is confirmed when it is
     ingested.

Reference values enter only `c10_compare.py`, through a reference file ingested after the run.
A criterion whose inputs are missing is reported unavailable and fails.

## Disclosed

- **The answers are known.** The barrier is 9.60 kcal/mol (about 40.2 kJ/mol) at a saddle with
  H-H about 0.930 A. The ATcT enthalpies give roughly R1 -91, R2 -41, R3 +206, R4 -803 and R5
  -484 kJ/mol. These were not used to choose methods or tolerances beyond the standard
  1 kcal/mol yardstick.
- **What the method leaves out:**
  - core-valence correlation;
  - scalar-relativistic and spin-orbit effects;
  - the diagonal Born-Oppenheimer correction;
  - anharmonic zero-point energy;
  - higher than (T) excitations for the molecules;
  - HF extrapolation.

  Each can shift a combustion enthalpy (R4) by 1-4 kJ/mol, so criterion 3 may fail on R4 or R5.
  A failure is recorded as a failure.
- **Conventional TST with Wigner's factor is a stated approximation.** Variational effects and
  multidimensional tunnelling are absent. At 700 K tunnelling is not small (kappa about 1.3 in
  a small-basis smoke test).
- **The H3 structure and Hessian use aug-cc-pVTZ only;** the barrier is extrapolated at those
  structures.
- **Smoke test.** The full pipeline was run with small bases (6-31G structures, cc-pVDZ energies
  in place of both X, FCI correction at STO-3G). All 8 optimisations converged, the H3 point
  had one imaginary mode, and every derived quantity was produced. One fix came from it: the
  open-shell HF is now seeded from ROHF instead of following UHF instabilities. Following
  instabilities had made the O2 energy surface discontinuous, and its optimisation stopped.

## Running

C10 runs after C08 and C09 finish, never alongside them. Concurrent heavy jobs killed the first
C08 run.

## Amendment 1 (16 December 2026, before C10 was run)

Codex found that an optimisation ending unconverged (BFGS at its iteration limit, or stopped by
lost precision) still fed its structure into the Hessian, the CCSD(T) energies and the
thermochemistry. Only criterion 1 would then fail, while results from a structure not shown
to be stationary would still be reported. An unconverged stage-1 optimisation or stage-3
minimisation now records what it reached, writes the checkpoint and stops the run, as a
failure does. No quantity or criterion changes. C10 has not been run, so it will be run from
this code.
