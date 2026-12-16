# C06 results: H2O and CO2 minimum-energy geometries from several starts (G10)

Outcome: **FAILED** under `../../C06-PREREGISTRATION.md` (with Amendments 1 and 2). Seven of the
eight criteria pass; CO2 criterion 1 fails because one of its eight starts did not converge.

Conditional reference calculation, `CONVENTIONAL_REFERENCE_ONLY`; C00 held. Nothing here is native.

## Runs

- **H2O:** from registration commit 33cae12 (Amendments 1 and 2 leave its output unchanged:
  every start converged). Log `H2O.log`, result `c06-H2O.json`.
- **CO2:** the registered run from 33cae12 stopped in its first start (`stopped/`). It was
  rerun from 3c4b966 (Amendment 2), log `CO2.log`, result `c06-CO2.json`.
- **Inputs:** `run-inputs.txt`. References: `references.json`, ingested before any CO2
  geometry existed. Comparison: `c06-comparison.json`, from `c06_compare.py` unchanged.

## Comparison

| Criterion | H2O | CO2 |
|---|---|---|
| 1 Agreement of all starts | pass: 10/10 converged; spread 2.1×10⁻⁵ Å, 0.0045° | **FAIL**: 7/8 converged; the first start (r1 = 1.05 Å, θ = 110°) ended when CCSD did not converge at a line-search trial point |
| 2 True minimum (Hessian) | pass: eigenvalues 0.162, 1.93, 1.97 | pass: 0.175, 3.39, 3.92 |
| 3 Bond length, ±0.005 Å | pass: 0.95943 vs 0.958 (+0.0014) | pass: 1.16629 vs 1.162 (+0.0043) |
| 4 Shape | pass: 103.58° vs 104.4776° (−0.90°, tolerance 1.0°) | pass: 179.9998° (linear, ≥ 179°) |

The seven CO2 starts that converged all agree: to 7×10⁻⁶ Å in bond length, and all are linear.

## Notes

- **CO2 reference status:** the CCCBDB lists r(CO) = 1.162 Å without an equilibrium label,
  citing Herzberg (1966). It equals the bond length implied by the page's B = 0.39021 cm⁻¹, and
  the page does not say whether that is B_e or B_0. Criterion 3 for CO2 passes against this
  value; it is not established that it compares like with like.
- **H2O angle:** the angle passes within the registered tolerance, but sits 0.9° low. That is
  most of the 1.0° allowance.
- **What the failure means:** the registered protocol (unbounded BFGS line search with a
  strict convergence check on every energy) does not complete every start for CO2. This is a
  failure of the protocol's robustness, not of the minimum it finds. The criterion was not
  relaxed.
