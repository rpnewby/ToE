# C03 pre-registration: Z = 1 to 18 (G10)

Registered on 16 Dec 2026, before any C03 energy was computed and before any empirical target
was ingested. The commit that adds this file fixes the protocol; later changes are recorded
below as amendments with their reason, and the original stays in history.

## Status

Conditional reference calculation. Classification `CONVENTIONAL_REFERENCE_ONLY`. C00 is held:
the Hamiltonian (nonrelativistic electronic Coulomb, clamped point nucleus), the fermion
statistics and the unit map (CODATA hartree to eV, through `pyscf.data.nist.HARTREE2EV`) are
imported, not derived. Nothing here is a native GM or ToE derivation, and passing does not
release C00.

## What is computed (`chemistry/c03.py`)

- Species: the neutral atom and the singly charged cation for Z = 1 to 18, and for Z = 19 only
  so the closure rule can be applied at Z = 18.
- Inputs per species: Z and the electron count. No orbital occupations, configurations, term
  symbols or periodic-group labels.
- Spin sector chosen by energy: every 2S of the right parity from the minimum to
  min(electrons, 6); the lowest converged energy is kept, and every sector is recorded.
- Method: UHF with up to three stability-driven restarts, then UCCSD(T), basis def2-TZVPP,
  one thread. One-electron species: UHF (exact within the basis).
- Observables: ionisation energy IE(Z) = E(cation) − E(neutral) in eV, and the ground-state 2S of
  each neutral atom.

## Shell-closure rule

Z is a shell closure iff IE(Z + 1) < 0.5 · IE(Z).

Disclosure: the threshold 0.5 was chosen by someone who knows the empirical ionisation pattern.
It is fixed now, before computation, and the same rule is applied unchanged to the computed and
to the empirical values. It is a detector for large drops, not a fit.

## Comparisons, fixed now

The empirical targets are first ionisation energies from the NIST Atomic Spectra Database,
ingested in a separate later step with source version, units and uncertainties, and never fed to
`c03.py`.

1. Ionisation energies, Z = 1 to 18: pass iff the mean absolute deviation is at most 0.15 eV and
   the largest deviation is at most 0.30 eV.
2. Shell closures: pass iff the closure rule gives the same set of Z on the computed and on the
   empirical values.
3. Ground-state spin: reported, compared with the NIST ground-level term, not a pass criterion.

A failure on any criterion is recorded and kept; the protocol is not changed to make it pass.
Basis or method changes after the results are seen are new protocols with their own
registration, and this one keeps its result.

## Amendments

None. (`c03_compare.py`, added before any result existed, implements comparisons 1 to 3 above unchanged; Z = 19 is read from the same NIST source only for the closure rule at Z = 18, as on the computed side.)
<<<<<<< HEAD
=======

Amendment 1 (16 Dec 2026, after the run, from code review): failure handling only. An unconverged
spin sector is recorded with a null energy instead of NaN, a species with no converged sector is
recorded as an explicit failure instead of stopping the run, and the comparison lists any Z with no
ionisation energy and fails criteria 1 and 2 for it. Protocol, criteria and results are unchanged:
every sector converged in the recorded run, and re-running the comparison on it reproduces the
recorded comparison exactly.

Amendment 2 (16 Dec 2026, after the run, from code review): the UHF solution left by the third
stability restart is now stability-checked too, and a sector still unstable is recorded as a failed
sector with no energy and is never selected. Re-running the UHF step for all 117 recorded sectors
reproduces every recorded UHF energy exactly; two sectors stay unstable (neutral S at 2S = 4 and
Cl⁺ at 2S = 4), neither of them the selected ground state, so every selected species, ionisation
energy and comparison in the recorded result is unchanged (`results/c03/stability-recheck.json`).
>>>>>>> origin/main
