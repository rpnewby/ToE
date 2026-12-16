# C04 pre-registration: H2 and He2 (G10)

Registered on 16 Dec 2026, before any C04 energy was computed and before any empirical target
was ingested. The commit that adds this file fixes the protocol; later changes are recorded
below as amendments with their reason, and the original stays in history.

## Status

Conditional reference calculation. Classification `CONVENTIONAL_REFERENCE_ONLY`. C00 is held:
the Hamiltonian (nonrelativistic electronic Coulomb, clamped point nuclei, then nuclear motion
on the Born–Oppenheimer curve), the fermion statistics, the nuclear masses (CODATA 2018 ratios)
and the unit map (CODATA hartree to cm⁻¹ and eV, bohr to Å, through `pyscf.data.nist`) are
imported, not derived. Nothing here is a native GM or ToE derivation, and passing does not
release C00.

## What is computed (`chemistry/c04.py`)

- Inputs: nuclear charges, electron counts, nuclear masses and a fixed grid of internuclear
  distances R. No bond length, well depth, vibrational constant or dissociation energy is an
  input.
- Electronic energy on the grid. Basis-set limit: correlation energy extrapolated from
  aug-cc-pVQZ and aug-cc-pV5Z with the two-point X⁻³ formula, added to the aug-cc-pV5Z SCF
  energy.
  - H2: full configuration interaction on restricted Hartree–Fock orbitals (exact within each
    basis for two electrons). R from 0.40 to 14.0 bohr (90 points). The dissociation limit is the
    same protocol at R = 100 bohr.
  - He2: CCSD(T) with the Boys–Bernardi counterpoise correction at every R (dimer minus twice the
    monomer in the full dimer basis). R from 4.0 to 14.0 bohr (42 points). Beyond 14 bohr the curve
    is continued by −C6/R⁶ − C8/R⁸, with C6 and C8 fitted to the computed points from 9 to 14 bohr.
    This answers the earlier deferral: diffuse bases, dispersion through the correlation energy,
    and counterpoise control.
- Nuclear motion, J = 0: the radial equation on a cubic spline of the curve, solved by
  second-order finite differences (step 0.0025 bohr to 20 bohr for H2, 0.005 bohr to 3000 bohr
  for He2, Dirichlet ends). Reduced masses come from nuclear masses: proton for H2, alpha particle
  for ⁴He₂, alpha and helion for ³He⁴He.
- Observables. H2: the dissociation energy D₀ (limit minus the lowest level), the fundamental
  ν(0→1), and the curve minimum r_e. He2: the number and energies of bound J = 0 levels of ⁴He₂
  and of ³He⁴He, the well depth, r_min and C6.
- One thread throughout. Software versions are recorded in the result.

## Comparisons, fixed now

The empirical targets are ingested in a separate later step, with source, units and
uncertainties, and never fed to `c04.py`. Named sources:

- H2 D₀: Liu et al., J. Chem. Phys. 130, 174306 (2009).
- H2 fundamental: the Q₁(0) line, Dickenson et al., Phys. Rev. Lett. 110, 193601 (2013).
- H2 r_e: Huber and Herzberg (1979), as given in the NIST Chemistry WebBook.
- ⁴He₂ binding energy: Zeller et al., Proc. Natl. Acad. Sci. USA 113, 14651 (2016).

Criteria:

1. H2 D₀: pass iff |computed − measured| ≤ 15 cm⁻¹.
2. H2 fundamental: pass iff |computed − measured| ≤ 10 cm⁻¹.
3. H2 r_e: pass iff |computed − reference| ≤ 0.002 Å.
4. ⁴He₂: pass iff there is exactly one bound J = 0 level.
5. ⁴He₂ binding energy: pass iff the computed binding energy lies between one third and three
   times the measured value.

Reported, not pass criteria: ³He⁴He bound-level count; the He2 well depth, r_min and C6,
compared with the theoretical potential of Przybytek et al., Phys. Rev. Lett. 104, 183003 (2010),
which is a calculation, not a measurement.

Disclosure: the tolerances were chosen by someone who knows the expected size of the effects left
out (the Born–Oppenheimer, relativistic and radiative corrections to H2 are a few cm⁻¹; the ⁴He₂
binding energy is a small difference of large numbers and is very sensitive to the well depth).
They are fixed now, before computation, and applied unchanged.

A failure on any criterion is recorded and kept; the protocol is not changed to make it pass.
Basis or method changes after the results are seen are new protocols with their own
registration, and this one keeps its result.

## Amendments

Amendment 1 (16 Dec 2026, before any H2 energy was produced): the H2 full CI is computed as CISD on the same RHF orbitals, which for two electrons is the same wavefunction space, so the same energy. PySCF's FCI module at 160 orbitals ran for 42 minutes without finishing one grid point. Checked before the change: CISD and FCI agree to within 6×10⁻¹⁰ hartree with aug-cc-pVDZ and aug-cc-pVTZ at R = 0.8, 1.4, 4.0 and 10.0 bohr. He2 is unchanged and kept running.

Also (`c04_compare.py`, added while the computation was running and before any result existed, implements criteria 1 to 5 above unchanged.)

Amendment 2 (16 Dec 2026, from code review, before any C04 result was seen): every SCF, CISD
and CCSD energy is now accepted only if its solver converged and the value is finite; otherwise
the run stops (`checked`). The runs started before this change (H2 from ee5acf5, He2 from
22962f4) did not check convergence, so they were stopped with no curve or level computed and
restarted from this commit. The comparison now takes each molecule's section by name from a
result file that may hold both, and refuses to report a comparison when no result was supplied.
Protocol and criteria are unchanged.

Amendment 3 (16 Dec 2026, before any C04 result): with amendment 2's checks the H2 run stopped
at its first step, the limit point: RHF at R = 100 bohr from the default guess does not converge
(aug-cc-pVQZ, E = −0.4419 Eh at the iteration limit), so the unchecked runs before amendment 2
had used an unconverged reference there. A second-order solver converges to an unstable
solution (−0.4978 Eh), not the RHF ground state. The limit's RHF is now reached by continuation,
each step starting from the previous density, through R = 14, 20, 30, 50, 70 and 100 bohr, and
must be converged and stable at every step; a test gave −0.7202837860 (aug-cc-pVQZ) and
−0.7203901692 Eh (aug-cc-pV5Z) at R = 100, both stable. The correlated energy (CISD, which is
full CI for two electrons) does not depend on the orbitals; the RHF solution enters only through
the SCF/correlation split used by the extrapolation. Grid points, protocol and criteria are
unchanged. The H2 run restarts from this commit; the He2 run (amendment 2) is unaffected.
