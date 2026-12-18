# GCPU-F01 reconciliation: reference condition lattice

Authority cut: ToE `PG-AUTH-TOE-32463e705872bf79-e9c93af9`; repository cut `0327e6a8dcfc5038656fa23a3bfe3dbb0c608a6b`.

## Kernel-checked results already present

`src/ConditionSubsets.lean` states and proves:

- six conditions and 64 conjunction subsets;
- `classOf_injective`, `classOf_eq_iff`, `card_classes`: exactly 64 distinct model classes;
- `realisable_iff` and `card_admissible`: exactly 42 realisable truth profiles and 22 impossible profiles;
- static/finite/native-motion classifications and the six property rows.

`src/GenerativeCondition.lean` proves:

- `sixAlgebra_finite`;
- `sixAlgebra_card_le : sixAlgebra.ncard ≤ 2 ^ 64`.

These are different counts. The 64 conjunction-generated classes, the 42 realisable truth profiles and Boolean conditions are not interchangeable.

## Proposed 2^42 result

The proposed exact semantic Boolean-algebra cardinality is 2^42 = 4,398,046,511,104.

The current source cut does **not** contain a theorem named or textually matching an exact `sixAlgebra.ncard = 2 ^ 42` result. The existing upper bound is 2^64.

The missing lemma is precise:

1. Define the finite type/set `R` of realisable six-condition truth profiles.
2. Define semantic restriction `sem : sixAlgebra → (R → Bool)`.
3. Prove injectivity: formulas agreeing on every realisable profile agree on every System, using `realisable_iff`.
4. Prove surjectivity: for every subset/function on `R`, construct a finite DNF, one complete conjunction per selected profile, and prove its truth table agrees on `R`.
5. Conclude `Nat.card sixAlgebra = Nat.card (R → Bool) = 2 ^ 42`.

The DNF construction must quotient formulas by semantic equality as functions `System → Prop`; syntactic formula count is irrelevant.

## Status

GCPU-F01 bounded reconciliation (14 December cut): **INCONCLUSIVE / exact missing lemma identified**.

## Update, 18 December 2026: lemma proved

`src/ConditionAlgebra.lean` (commit `c792a9c`, G03) proves the missing lemma by the route set out above:

- `dnf_truth`: every truth table over finitely many atoms is the table of a formula in disjunctive normal form;
- `sixAlgebra_eq_range_ofTable`: the generated algebra is exactly the set of truth-table conditions;
- `ofTable_eq_iff`: two truth-table conditions are equal exactly when the tables agree on the realisable profiles;
- `card_realisable`: there are 42 realisable profiles;
- **`sixAlgebra_ncard`: the six generate exactly 2^42 distinct conditions.**

Axioms: `propext`, `Classical.choice`, `Quot.sound` only (`evidence/receipts/axioms-condition-algebra.log`).

Status now: **PASS**. The 64 conjunction classes, the 42 realisable truth profiles and the 2^42 semantic conditions are
three distinct, proved counts. None of them counts universes: every class has infinitely many
(`infinitely_many_universes`). Recorded in the necessity audit (`evidence/NECESSITY-AUDIT.md`, node LATTICE).
