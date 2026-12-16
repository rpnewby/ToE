# C04 result: H2 and He2 (G10)

Conditional reference calculation (`CONVENTIONAL_REFERENCE_ONLY`; C00 held), run as
pre-registered in `../../C04-PREREGISTRATION.md` (#84) with amendments made before any result:
1. H2 full CI computed as CISD, which is identical for two electrons.
2. Every SCF and correlated energy must converge and be finite, or the run stops. The earlier
   unchecked runs were stopped and restarted.
3. The H2 limit RHF at R = 100 bohr is reached by stable continuation (#89).

Code: `chemistry/c04.py`. H2 is from e175c8a (amendment 3) and He2 from b28f197 (amendment 2).
The comparison is `chemistry/c04_compare.py`, unchanged. Run record: `run-inputs.txt`, the logs,
and the logs of the stopped runs.

References (`c04-references.json`, with sources) were ingested after registration and never
read by `c04.py`.

| Criterion | Computed | Reference | Tolerance | Result |
|---|---|---|---|---|
| 1. H2 D₀ | 36125.41 cm⁻¹ | 36118.07 cm⁻¹ | 15 cm⁻¹ | pass (+7.34) |
| 2. H2 fundamental | 4164.24 cm⁻¹ | 4161.17 cm⁻¹ | 10 cm⁻¹ | pass (+3.07) |
| 3. H2 r_e | 0.741372 Å | 0.74144 Å | 0.002 Å | pass (−0.00007) |
| 4. ⁴He₂ exactly one bound level | 0 levels | 1 | — | **fail** |
| 5. ⁴He₂ binding | none | 151.9 neV | ×/÷ 3 | **fail** |

**Outcome: FAILED** (criteria 4 and 5). H2 passes all three of its criteria.

Reported, not criteria:
- H2: D_e = 38306.3 cm⁻¹.
- He2: well depth 10.44 K, r_min = 2.973 Å, C6 = 1.421 au from the tail fit.
- ³He⁴He: no bound level.

The He2 failure is a property of the registered protocol's potential, not of the nuclear solver.
A diagnostic run after the comparison (`he2-solver-diagnostic.py`, output in
`he2-solver-diagnostic.txt`) reused the recorded curve, its tail and the same solver, and scaled
the potential:

| Scale | Well depth | ⁴He₂ binding |
|---|---|---|
| 1.04 | 10.86 K | no level |
| 1.06 | 11.07 K | no level |
| 1.08 | 11.28 K | one level, bound by 60 neV |
| 1.10 | 11.49 K | one level, bound by 248 neV |

So the computed potential is a few percent too shallow to hold the extremely weakly bound
dimer: CCSD(T) with an aug-cc-pVQZ/5Z extrapolation and counterpoise underbinds the well (C6 is
1.421 au here). The result is kept. A different method or basis would be a new protocol with
its own registration.
