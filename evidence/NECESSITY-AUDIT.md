# End-to-end derivation and necessity audit

18 December 2026, first pass. Each link is graded in `NECESSITY-GRAPH.json` (44 nodes, acyclic, every dependency
resolves). Nothing here changes a status in EKOS or in `PREMISES.md`; the grades are read off the register.

## What was read

- The book repository `rpnewby/ToE` at `c50a6d4`: `PREMISES.md` (the premise register), `STATEMENTS.md` and the
  three Forward Research Programme (FRP) dossiers in `evidence/`.
- EKOS:
  - ToE authority `PG-AUTH-TOE-e03e7948a37af3b6-6be91160` (receipt `AUTH-RECEIPT-TOE-6be91160`);
  - G01 closure record `gm:gate:g01-foundational-completeness-closure:20261217-v2`;
  - the reconciliation records from 10 to 17 December.
- The GRA Forward Research Programme v1.0 (your upload).

## What the records establish, and what they do not

- **G01 is real, and its scope is narrow.** The formal core is `CERTIFIED`, backed by six Codex review files. That is
  review by someone other than the producer, so the house rule on review is met. The record's own boundaries say:
  - no identification with realised Atlas rows or physical constants;
  - every interpretation record keeps its `CONDITIONAL` disposition;
  - `scientific_validation: false`.

  So G01 guarantees exact Lean statements about the generative core and nothing physical.
- **"Admitted" means recorded, not validated.**
  - The current ToE authority was promoted by `ekos-local-auto-admission` with the reason "record admission only, not
    scientific validation".
  - Every reconciliation record, including the 17 December one, is `SOURCE_ASSERTION_UNVERIFIED` with confidence 0, and
    a Claude session produced it.
  - The 17 December label is accurate: 34 modules for G03 to G12. It also records a retraction: the PairExchange reading
    of L2's exchange sign was withdrawn. That is a good sign for the programme's honesty.
- **I did not verify that G02's composition results were reviewed.**

## Grades

Each link has two grades:
- **Mathematics:** what Lean accepted.
- **Identification:** whether the physical reading is derived.

Your five classes are the identification grades, plus `TARGET_SELECTED`.

| Identification | Count | Mathematics | Count |
|---|---|---|---|
| Necessarily derived | 5 | Lean | 14 |
| Conditionally derived | 17 | Lean, conditional | 16 |
| Empirically selected | 3 | Lean no-go | 9 |
| Selected by target | 1 | Cited | 1 |
| Assumed (a law of the theory) | 8 | Open | 3 |
| Unresolved | 10 | Not mathematical | 1 |

The five necessary links are all mathematical:
- the six conditions are consistent and independent;
- P ⇔ Q;
- the arrow of persistence;
- the replay fixed point and re-entry;
- the condition algebra: 64 classes, 42 profiles and exactly 2^42 conditions.

None of them is a physical identification.

## The chain, stage by stage

| Stage | What is established | The weakest link |
|---|---|---|
| Foundations | κ formation, burden family, Υ, R_ω, operator spine, 3 + 2 + 1 role split: Lean | The readings (Δ₀ as history, the obligations as residuals, the role names) are conditional |
| Composition | Future-sufficient composition, the joint and meet criterion, layering, G11 robustness: Lean | Emergence is a definition. Mode independence under joining is irreducible (`CarrierContingency`), so it is assumed |
| Universe selection | 64 classes, 2^42, ladder of structure: Lean | **The six do not select our universe.** Each configuration has infinitely many universes; the six give one eventual universe for each n ≥ 2 (`six_eventual_classes`, `carrier_size_not_forced`). No native selection exists (`perm_aut`, `central_involution`). Why the six: open (GCPU-08) |
| Physical structure | Arrow: necessary. D = 4 and signature (1, 3): conditional | **No space and no causal order from the six** (`SixNoSpace`, `SixNoCausalOrder`, 17 Dec). The six force finiteness, so the continuum enters only through the scale-form bridge. ℝ⁴ is registered there, not generated |
| Physical laws | Gauge group, one family, hypercharge direction, Higgs charge, exchange sign: Lean, conditional | The 3 + 2 arena (L4) and five modes (L1) carry the gauge group. Three families is empirical (CP violation; window {3, …, 8}). sin²θ = 3/8 rests on L14, assumed. Unification content (L15) is selected by target and certified non-identifiable |
| Observable physics | P17 Step 8: positivity (b) proved for a positive transfer | 0 of 82. Obligation (a) and the WOP850 = P17 transfer identification are open. The WOP850 ruler, Hamiltonian and mass export are an active obstruction |
| Chemistry | C01 to C10 reference results (C09 passed, C10 failed) | Native C00 is held behind WOP850. Every chemistry result so far imports quantum mechanics |

## The one structural finding

**Almost everything physical goes through the bridge law, and the bridge law is a postulate.** It is not a lemma.
`bridge_iff_laws` and `bridge_weakest` show it holds exactly when L0, L5, L7 and L14 hold, relative to its registration
readings. It is the weakest statement that gives those laws, and A0 has no vocabulary for anomalies, couplings or
composite systems.

So the honest current form of the chain is:

> the six (necessary) + the bridge law (assumed) + L1 five modes, L4 arena, L6 minimality, L14 one metric
> (assumed or conditional) ⇒ the Standard Model gauge group, one anomaly-free family and D = 4 (conditional)

This is a real result: one postulate in place of five, and five modes are derived by least matter. It is not yet a
derivation of physics from the generative foundations. The universe-selection question you posed is the bridge law,
seen from GCPU.

## Priorities by what each unlocks

The ranking counts downstream nodes in the graph. This first pass is coarse, so treat the ranks as a guide.

1. **The bridge law (19 downstream).** Reframe it from "derive the bridge" to "find the native object the bridge's
   readings presuppose". Each registration reading would become a theorem about one native construction, such as the
   scale tower of `BridgeFromReentry`, or a no-go. Any link closed this way moves several nodes from assumed to
   conditional.
2. **Selection among universes (10 downstream).** The six leave n free and admit no native selection rule. The candidate
   selector already in the theory is least burden. It sits inside the bridge law, so it is not an independent principle.
   Next test: does least burden over the eventual classes of the six select n = 5, without SU(N) anomaly content as
   input? If yes, the carrier count becomes native. If no, it is a GCPU-certified contingency.
3. **Space and causal order (5 downstream).** These are proved absent from the six. They must come from composition
   (several operations, layering) or from the bridge. The question is now precise: which composition or extension yields
   an order or a metric on possibilities? This is new GCPU-06 and G02 work.
4. **The WOP850 ruler, Hamiltonian and mass export.** Its graph count is small (2), but it gates every quantitative
   prediction with units, P17 Step 8 and native chemistry. **For predictive science it is the critical path.**

## A first quantitative prediction

No current candidate qualifies.

| Candidate | Verdict |
|---|---|
| sin²θ = 3/8 | Rests on an assumed law (L14). SO(10) and E6 give the same value, so it cannot single out this theory |
| L15 light content (two colour-triplet scalars and a vector-like Q at TeV) | Selected by target: the cuts were chosen and the B window was taken from measured couplings. Certified non-identifiable |
| Three families, Higgs charge 3, D = 4 | Known values, reproduced. Compatibility only |
| **Native decay floor log(35/27) per native step (WOP850)** | Dimensionless and native, with no target in sight. **The best candidate.** It becomes a prediction only once a time ruler calibrates it. That makes the WOP850 obstruction the gate for the predictive milestone too |

Before any calibration attempt, freeze the protocol:
- record the inputs, the calibration rule and the target observable before running;
- keep empirical values out of the solver, under the FRP rule of no empirical feedback into frozen predictions.

## How this fits the Forward Research Programme

This audit is TOE-F01 (RECONCILE), extended through GM and GCPU. It maps onto the FRP's lanes:
- NATIVE = necessary;
- CONDITIONAL = conditional;
- REFERENCE or EMPIRICAL = empirical;
- HYPOTHESIS or NO-GO = the no-go nodes.

`TARGET_SELECTED` puts the FRP's non-vacuity rules ("target-defined-as-image", "unrestricted parameter fitting") into
practice.

Three things need fixing:
- `evidence/GCPU-F01-RECONCILIATION.md` said INCONCLUSIVE. `ConditionAlgebra.sixAlgebra_ncard` has since proved
  2^42, so GCPU-F01's open lemma is closed. The dossier is refreshed in the same change.
- TOE-F01's blocker still stands. EKOS exposes no row-level obligation register. This graph is therefore built from the
  book's premise register, and it is **not** reconciled to the programme's 50 obligations (43 open, 7 blocked at
  `add6285`).
- Holding WR-01 to WR-12 and MGM expansion is consistent with the FRP: they are PROPOSED, not active.

## Limits of this pass

- The grades are an interpretive reading of the premise register. The Lean results they cite have been kernel-checked
  repeatedly and reviewed throughout the programme. The grading itself is new, and a disputed grade should be raised
  against this file.
- `CarrierDistinctions`, which derives five modes "without any Standard Model input", needs a close read for hidden
  targets before it can be graded above conditional.
- Edges are coarse: one edge per main premise. Downstream counts rank priorities; they do not measure them.
- The graph is built from the book's premise register, not from the programme's obligation register (see TOE-F01).

## Goals opened from this audit

| Goal | Question | Unlocks |
|---|---|---|
| NA-B1 | Which native construction do the bridge law's registration readings presuppose? Prove each reading about it, or a no-go | BRIDGE (19 downstream) |
| NA-S1 | Does least burden over the eventual classes of the six select n = 5, with no anomaly or Standard Model input? | MANYUNIV, CARRIER5 |
| NA-W1 | Calibrate the WOP850 decay floor log(35/27) into a physical rate under a protocol frozen before the run, or certify the obstruction | WOP850, P17, C00, the first prediction |

Next after these: space and causal order from composition or extension (GCPU-06, G02).
