# C09 results: benzene and three definitions of aromaticity (G10)

Outcome: **PASSED** under `../../C09-PREREGISTRATION.md` (with amendments 1 and 2): all 7
criteria pass. The three definitions of aromaticity agree: each calls benzene aromatic and the
control, 1,3-butadiene, not aromatic.

Conditional reference calculation, `CONVENTIONAL_REFERENCE_ONLY`; C00 held. Nothing here is native.

## Runs

- **Method:**
  - Minima: MP2/cc-pVDZ, C 1s frozen, from 6 Kekulé-alternated and puckered benzene starts, 2 equal-bond butadiene starts and 1 ethylene start.
  - Hessians: internal Hessians at the cc-pVDZ minima.
  - Re-optimisation: MP2/cc-pVTZ.
  - Measures: HOMA, RHF/cc-pVTZ Mayer bond orders, and the homodesmotic stabilisation 3E(butadiene) − E(benzene) − 3E(ethylene) at MP2/cc-pVTZ.
- **Provenance:**
  - The run used commit dcb1580, whose `c09.py` and `c09_compare.py` are identical to those merged on `main`. It started 17 December 2026, 01:43 UTC, and finished 05:00 UTC.
  - `run-inputs.txt` shows an empty commit field: the run's Linux shell could not read the Windows worktree's git metadata, so the hash is recorded here.
  - The log is in `c09.log` and the result in `c09.json`. All 12 optimisations converged.
- **Reference:** `references.json`. It was ingested after the run finished, and `c09.py` never reads it. It is the semi-experimental equilibrium structure of Gauss and Stanton, J. Phys. Chem. A 104, 2865 (2000): r_e(C–C) 1.3914 ± 0.0010 Å and r_e(C–H) 1.0802 ± 0.0020 Å.
- **Comparison:** `c09-comparison.json`, from `c09_compare.py` unchanged.

## Comparison

| Criterion | Result |
|---|---|
| 1 Agreement | pass: all 9 cc-pVDZ starts converge; the 6 benzene structures agree to 2.1×10⁻⁸ Eh, with longest C–C bonds within 3.1×10⁻⁵ Å (limits 10⁻⁶ Eh, 0.001 Å) |
| 2 Minimum | pass: all internal cc-pVDZ Hessian eigenvalues positive (smallest: benzene 0.0143, butadiene 0.0027, ethylene 0.0304); all 3 cc-pVTZ re-optimisations converge |
| 3 Symmetry | pass: the six C–C bonds agree within 1.7×10⁻⁷ Å and the six C–H within 2×10⁻¹³ Å; planar within 10⁻¹⁵ Å; ring angles 120° within 10⁻¹¹° |
| 4 Bond lengths, ±0.005 Å | pass: C–C 1.39364 Å (+0.0022 against 1.3914), C–H 1.08145 Å (+0.0013 against 1.0802) |
| 5a Structural (HOMA) | pass: benzene 0.992 (≥ 0.9), butadiene 0.240 (≤ 0.5) |
| 5b Electronic (Mayer) | pass: benzene's six C–C orders 1.37549, spread 7.9×10⁻⁷ (limit 0.01); butadiene terminal 1.814 against central 1.016, alternation 0.798 (limit 0.3) |
| 5c Energetic | pass: homodesmotic stabilisation +114.6 kJ/mol (positive) |

## Notes

- **Every start reaches one structure.** The Kekulé-alternated and chair-puckered starts all relax to a single planar D6h hexagon. Criterion 1 holds by two orders of magnitude, and criterion 3 to numerical precision.
- **Bond lengths:** both are slightly long against the semi-experimental r_e, by +0.0022 Å (C–C) and +0.0013 Å (C–H). That is within the ±0.005 Å tolerance and in the direction usual for MP2 with a triple-zeta basis.
- **Size of the energetic stabilisation:** 114.6 kJ/mol is a reported value, not a criterion (only its sign is registered). It is larger than common estimates of benzene's homodesmotic stabilisation. MP2 is known to overstate delocalisation energies, so the size should not be read as a measurement.
- **Known answers:** as disclosed, criteria 4 and 5(c) are reproduction checks, not blind predictions.
- **Reference label:** the indexed abstract of the reference labels its second distance "CN"; benzene has no C–N bond, and the value is the C–H distance.
