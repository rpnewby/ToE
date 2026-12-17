# C10 results: reaction energetics and a rate (G10)

Outcome: **FAILED** under `../../C10-PREREGISTRATION.md` (with Amendment 1): 3 of 4 criteria
pass. Criterion 3 fails on three of the five reaction enthalpies (R1, R4 and R5). This outcome
does not depend on the saddle reference discussed below.

Conditional reference calculation, `CONVENTIONAL_REFERENCE_ONLY`; C00 held. Nothing here is native.

## Runs

- **Method:** as registered.
  - Minima and Hessians: MP2/aug-cc-pVTZ.
  - Molecular energies: CCSD(T) extrapolated to the basis-set limit.
  - Barrier: the H3 saddle and H2 at aug-cc-pVTZ, CCSD(T)/CBS barrier with an FCI correction.
  - Rate: conventional transition-state theory with Wigner's tunnelling factor.
- **Provenance:**
  - The run used commit 74d0a13, whose `c10.py` and `c10_compare.py` are identical to those merged on `main`. It started 17 December 2026, 04:59 UTC, and finished 06:49 UTC.
  - `run-inputs.txt` shows an empty commit field: the run's Linux shell could not read the Windows worktree's git metadata, so the hash is recorded here.
  - The log is in `c10.log` and the result in `c10.json`.
- **Reference:** `references.json`, ingested after the run and never read by `c10.py`.
  - **Enthalpies:** ATcT version 1.228, read from the ATcT site.
  - **Barrier:** 9.60 ± 0.02 kcal/mol (40.166 kJ/mol) from Peterson, Woon and Dunning (1994).
  - **Rate:** k = 3.76×10⁻¹⁰ exp(−4985 K/T) cm³ s⁻¹ (±28 %, 655–1979 K). The record (OSTI 6902675) was confirmed as Michael and Fisher, J. Phys. Chem. 94 (1990).
- **Comparison:** `c10-comparison.json`, from `c10_compare.py` unchanged.

## Comparison

| Criterion | Result |
|---|---|
| 1 Stationary points | pass: all 8 minima converge with all modes real; the H3 point has exactly one imaginary mode (1510i cm⁻¹) among its four |
| 2 Barrier | pass (see the saddle note): barrier 39.98 kJ/mol, −0.19 against 40.17 (limit 0.4); saddle H–H 0.93126 Å, +0.0015 against 0.92977 (limit 0.003) |
| 3 Reaction enthalpies, ±4.2 kJ/mol each | **fail**: R1 −95.41 (−4.34), R2 −38.03 (+3.13), R3 +206.87 (+1.09), R4 −811.30 (−8.73), R5 −490.07 (−6.47) against ATcT −91.07, −41.16, +205.78, −802.57, −483.60 |
| 4 Rate, within a factor 2 | pass: computed/measured 1.35 at 700 K, 0.97 at 1000 K and 0.98 at 1500 K |

## Notes

- **The saddle reference is secondary.**
  - The comparison names Peterson, Woon and Dunning (1994) for the saddle structure. Its abstract gives the barrier but not the geometry, and the full text and every other page found were behind bot challenges, which were not bypassed.
  - The value used, R = 1.757 a₀ (0.92977 Å), is the H3 saddle geometry that a later benchmark by Mielke, Schwenke and Peterson states and attributes to Woon and Dunning, J. Chem. Phys. 100, 2975 (1994). It was seen through a search index, not read from either paper.
  - **Strict reading:** if the saddle half of criterion 2 is taken as unavailable, criterion 2 fails and C10 passes 2 of 4. The outcome is FAILED either way.
- **A defect in the comparison, fixed after the result:**
  - With `saddle_r_A` missing, `c10_compare.py` raised an error instead of reporting the criterion unavailable, as the registration requires. The same held for any missing reference value.
  - A later tooling change makes each such criterion report "unavailable" and reads and writes the files as UTF-8; no criterion or tolerance changed.
  - Rerun on the committed `c10.json` and `references.json`, the fixed script reproduces `c10-comparison.json` exactly, so this result is unaffected.
- **Criterion 3:** the combustion reactions R4 and R5 miss by 8.7 and 6.5 kJ/mol, and R1 just misses at 4.3. The registration disclosed this risk: core-valence, scalar-relativistic and anharmonic zero-point effects, left out of the method, can each shift a combustion enthalpy by 1–4 kJ/mol. All three misses have the same sign: the reactions come out too exothermic.
- **Barrier and rate:**
  - The CCSD(T)/CBS barrier with its FCI correction lands within 0.19 kJ/mol of the benchmark.
  - Transition-state theory with Wigner's factor (κ = 1.36 at 700 K) reproduces the measured D + H2 rate within 35 % at 700 K and 3 % at 1000 and 1500 K.
- **Reported, not criteria:** ΔG(298 K) for R1–R5, and the ammonia equilibrium constant, K = 2.4×10⁶ at 298 K and 1.6×10⁻⁴ at 700 K (`c10.json`).
- **No changes after the result:** the protocol is not changed. The failures are recorded as they are.
