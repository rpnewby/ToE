# C07 results: NH3 and CH4 minima, stability and symmetry (G10)

Outcome: **PASSED** under `../../C07-PREREGISTRATION.md` (with Amendment 1). All ten criteria
pass.

Conditional reference calculation, `CONVENTIONAL_REFERENCE_ONLY`; C00 held. Nothing here is native.

## Runs

- **Method:** CCSD/cc-pVTZ, frozen core, analytic gradients with a lambda-convergence check.
- **Provenance:** both molecules ran from commit ebdc330 (Amendment 1). Inputs are in
  `run-inputs.txt`, logs in `NH3.log` and `CH4.log`, results in `c07-NH3.json` and
  `c07-CH4.json`. The runs from the registration commit, stopped under Amendment 1, are kept in
  `stopped/`.
- **References:** `references.json`, ingested before any C07 geometry was read. The comparison,
  `c07-comparison.json`, comes from `c07_compare.py` unchanged.

## Comparison

| Criterion | NH3 | CH4 |
|---|---|---|
| 1 Agreement of all 8 starts | pass: spreads 2.8×10⁻⁵ Å, 0.014°, 4.7×10⁻⁹ Eh | pass: 4.5×10⁻⁵ Å, 0.018°, 1.6×10⁻⁸ Eh |
| 2 True minimum | pass: 6 internal eigenvalues, all positive (smallest 0.117) | pass: 9, all positive (smallest 0.095) |
| 3 Symmetry | pass: bonds within 4×10⁻⁶ Å, angles within 0.002°, N 0.392 Å above the H plane | pass: bonds within 5×10⁻⁶ Å, every angle within 0.004° of arccos(−1/3) |
| 4 Bond length, ±0.005 Å | pass: 1.01184 vs 1.012 (−0.0002) | pass: 1.08770 vs 1.087 (+0.0007) |
| 5 NH3 angle, ±1.0° | pass: 105.95° vs 106.67° (−0.72°) | — |
| 6 NH3 inversion saddle | pass: exactly one negative eigenvalue at the planar point, barrier 0.00987 Eh (25.9 kJ/mol) | — |

## Notes

- **Shape-free starts:** six starts were random and two near-planar, and every one reached
  the same structure. The near-planar starts of NH3 found the pyramid, and those of CH4 the
  tetrahedron.
- **NH3 reference status:** the CCCBDB lists 1.012 Å and 106.67° for NH3 without an
  equilibrium label, citing Herzberg (1966). Criteria 4 and 5 for NH3 pass against those values;
  it is not established that they are r_e values.
- **The NH3 angle:** it sits 0.72° low, within the registered 1.0° tolerance.
- **Not a registered criterion:** the barrier is reported only as computed (CCSD/cc-pVTZ,
  no zero-point correction), not compared.
