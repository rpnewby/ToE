# C05 pre-registration: LiH and HF, polarity and dipole (G10)

Registered on 16 Dec 2026, before any C05 energy was computed and before any empirical target
was ingested. The commit that adds this file fixes the protocol; later changes are recorded
below as amendments with their reason, and the original stays in history.

## Status

Conditional reference calculation. Classification `CONVENTIONAL_REFERENCE_ONLY`. C00 is held:
the Hamiltonian (nonrelativistic electronic Coulomb, clamped point nuclei, then nuclear motion
on the Born–Oppenheimer curve), the fermion statistics, the atomic masses (AME2020) and the unit
map (`pyscf.data.nist`: atomic units to debye and ångström) are imported, not derived. Nothing
here is a native GM or ToE derivation, and passing does not release C00.

## What is computed (`chemistry/c05.py`)

- Inputs: nuclear charges, electron counts, nuclear masses and a fixed grid of internuclear
  distances R (LiH 1.8 to 4.8 bohr, 31 points; HF 1.0 to 2.6 bohr, 33 points). No charges,
  electronegativities, dipole moments or bond lengths are inputs.
- Orientation: the heavy atom at the origin, H at +z. A positive z dipole means the H end is
  positive.
- Electronic energy: RHF, then all-electron CCSD(T), basis aug-cc-pVQZ, at every R.
- Dipole: the finite-field derivative −dE/dF of the CCSD(T) energy in a uniform field along z
  (four-point central difference, F = 0.002 au), nuclear and electronic parts together.
- Nuclear motion, J = 0, on the computed curve (second-order finite differences, step 0.001 bohr,
  Dirichlet ends at the grid ends, which lie at least six ground-state widths from the minimum).
  The reported dipole is the v = 0 average ⟨0|μ(R)|0⟩, the quantity Stark spectroscopy measures.
  r_e is the minimum of the computed curve.
- One thread throughout. Software versions are recorded in the result.

## Comparisons, fixed now

The empirical targets are ingested in a separate later step, with source, units and
uncertainties, and never fed to `c05.py`. Named sources: the ground-state (v = 0) dipole
moments and their signs from molecular-beam measurements as compiled in the NIST Computational
Chemistry Comparison and Benchmark Database (experimental dipoles) and the primary papers it
cites; r_e from Huber and Herzberg (1979) as given in the NIST Chemistry WebBook.

1. Polarity: pass iff the computed sign of the dipole gives the measured polar end in both
   molecules (which end of LiH and of HF carries the positive charge).
2. LiH dipole magnitude, v = 0: pass iff |computed − measured| ≤ 0.05 D.
3. HF dipole magnitude, v = 0: pass iff |computed − measured| ≤ 0.05 D.
4. LiH r_e: pass iff |computed − reference| ≤ 0.005 Å.
5. HF r_e: pass iff |computed − reference| ≤ 0.005 Å.

Disclosures. The tolerances were chosen by someone who knows the typical accuracy of CCSD(T) with
quadruple-zeta bases for these molecules; they are fixed now and applied unchanged. Before
registration, the finite-field code was checked against PySCF's analytic RHF dipole with
aug-cc-pVDZ at one R per molecule (agreement to 10⁻⁵ au, same sign convention); that check
printed the RHF/aug-cc-pVDZ dipole signs, which therefore were seen before registration. The
polarity of these two molecules is also textbook knowledge. Criterion 1 is kept as a check that
the computation gets the signs right with no charge input, not as an unforeseen prediction.

A failure on any criterion is recorded and kept; the protocol is not changed to make it pass.
Basis or method changes after the results are seen are new protocols with their own
registration, and this one keeps its result.

## Amendments

Amendment 1 (16 Dec 2026, before any HF result): the heavy atom was taken as the molecule name
minus its last letter, which is right for LiH but gave H for HF, so the first HF run computed H2.
It was stopped after four grid points (H2 energies, no information about HF) and restarted with
the heavy atom named explicitly (`HEAVY`). LiH is unaffected and kept running. Protocol and
criteria are unchanged.
