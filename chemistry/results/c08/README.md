# C08 results: the water dimer (G10)

Outcome: **FAILED** under `../../C08-PREREGISTRATION.md` (with Amendment 1). Two of four
criteria pass. Basis control fails by 0.10 kJ/mol and the dissociation energy by 0.05 kJ/mol.

Conditional reference calculation, `CONVENTIONAL_REFERENCE_ONLY`; C00 held. Nothing here is native.

## Runs

- **Method:**
  - Geometries: MP2/aug-cc-pVTZ, O 1s frozen, analytic gradients, BFGS.
  - Hessians: central differences of gradients.
  - Interaction energies: counterpoise-corrected and uncorrected MP2 in aug-cc-pVDZ, TZ and QZ, and CCSD(T)/aug-cc-pVTZ, extrapolated focal-point.
  - Deformation: CCSD(T)/aug-cc-pVTZ.
  - Dissociation scan: CP CCSD(T)/aug-cc-pVDZ.
- **Provenance:**
  - The run used commit 8e018ae (Amendment 1), started 16 December 2026, 16:32 UTC, and finished 17 December 2026, 01:43 UTC. Inputs are in `run-inputs.txt`, the log in `c08.log` and the result in `c08.json`.
  - The first run, from the registration commit, was killed by the memory limit and is kept in `stopped/`.
- **Reference:** `references.json`. It was ingested after the run finished and before the comparison, and `c08.py` never reads it. It gives the measured D₀ of Rocher-Casterline, Ch'ng, Mollner and Reisler, J. Chem. Phys. 134, 211101 (2011): 1105 ± 10 cm⁻¹, which is 13.219 kJ/mol.
- **Comparison:** `c08-comparison.json`, from `c08_compare.py` unchanged.

## Comparison

| Criterion | Result |
|---|---|
| 1 Minimum | pass: both optimisations converged; all 12 dimer internal eigenvalues positive (smallest 9.4×10⁻⁴) and all 3 monomer ones |
| 2 Dissociation | pass: CP E_int −18.30, −14.84, −9.26, −3.77, −1.08, −0.32 kJ/mol at shifts 0, 0.5, 1, 2, 4, 7 Å; strictly rising; the last point is 1.8% of the first (limit 5%) |
| 3 Basis control | **fail**: MP2 BSSE falls strictly (3.54, 1.97, 0.98 kJ/mol), but the CP and uncorrected extrapolated MP2 energies differ by 0.40 kJ/mol (−20.99 vs −21.39; limit 0.3) |
| 4 D₀, ±1.0 kJ/mol | **fail**: 12.17 vs 13.22 kJ/mol, deviation −1.05 |

## Values

- **Minimum:** R(O–O) 2.907 Å at the lowest dimer, start 1.
- **Agreement of starts (reported, not a criterion):** all three dimer starts converged, to MP2 energies within 9×10⁻⁷ Eh (0.002 kJ/mol).
- **Interaction energy:** CP MP2/CBS −20.99 kJ/mol, CCSD(T) − MP2 correction −0.12, so E_int(CP) −21.11 kJ/mol.
- **Dissociation energies:** deformation +0.15 kJ/mol gives D_e 20.97 kJ/mol. ΔZPE (harmonic) 8.80 kJ/mol gives D₀ 12.17 kJ/mol.
- **Harmonic wavenumbers (MP2/aug-cc-pVTZ):**
  - monomer 1628, 3822, 3947 cm⁻¹;
  - dimer intermolecular modes 126 to 630 cm⁻¹.

## Notes

- **D_e is close to the known value (about 21 kJ/mol):** the D₀ shortfall sits in ΔZPE.
  - The harmonic ΔZPE of 8.80 kJ/mol is larger than the roughly 8 kJ/mol that the measured D₀ and the known D_e imply.
  - The disclosure expected a harmonic error of a few tenths of a kJ/mol. It came out near 0.8, enough to cross the tolerance.
  - The likely cause is the soft intermolecular modes, which are strongly anharmonic.
  - This is a diagnosis, not a registered criterion.
- **Basis control:** the BSSE falls strictly as required. The extrapolated CP and uncorrected energies still differ by 0.40 kJ/mol, so the TZ/QZ extrapolation has not removed the BSSE to within the registered 0.3.
- **No changes after the result:** the protocol is not changed. Both failures are recorded as they are.
