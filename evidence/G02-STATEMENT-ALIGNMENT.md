# G02 statement alignment: claims against Lean statements

Purpose: an independent check that each English claim made for G02 (generative composition)
matches the Lean statement that proves it. Source: `src/Composition.lean` and
`src/NativeComposition.lean` at commit `c1f9b1d` (merged from #58). Each row gives the claim as
recorded for EKOS and the statement verbatim. A reviewer should mark each row MATCH, or say how
the statement is weaker, stronger or differently hypothesised than the claim.

Notation: `futureEquiv f r x y` is `∀ n, r (f^[n] x) = r (f^[n] y)`; `meetEquiv F r x y` is
`∀ i, futureEquiv (F i) r x y`; `jointEquiv F r x y` is agreement of `r` after every finite word of
the operations `F i`; `relabel σ = σ.prodCongr σ`.

## 1. Composition criterion

Claim: separate-future agreement implies joint agreement for all pairs iff every meet-related pair
stays future-equivalent under each `F j` after one step of each `F i` (at least one operation).

```lean
theorem meet_sufficient_iff [Nonempty ι] :
    (∀ x y, meetEquiv F r x y → jointEquiv F r x y) ↔
      ∀ i j x y, meetEquiv F r x y → futureEquiv (F j) r (F i x) (F i y)
```

## 2. Canonical map

Claim: for a family with at least one operation (`[Nonempty ι]`), the canonical map from the
joint recipient to the product of the separate recipients is injective iff the same condition
holds. (Only the canonical map; another injection may exist. With no operations the condition is
vacuous but the canonical map need not be injective.)

```lean
theorem toFactors_injective_iff [Nonempty ι] :
    Injective (toFactors F r) ↔
      ∀ i j x y, meetEquiv F r x y → futureEquiv (F j) r (F i x) (F i y)
```

## 3. Countermodels

Claim: for the two four-state operations `ops` with readout `obs x = decide (x = 3)` the canonical
map is not injective; two commuting translations of the 3 × 3 torus with a one-point readout also
leave a meet-equivalent pair that is not jointly equivalent.

```lean
theorem emergence_not_injective : ¬ Injective (toFactors ops obs)

theorem commuting_not_sufficient :
    (∀ p, shifts false (shifts true p) = shifts true (shifts false p)) ∧
      meetEquiv shifts spot (0, 0) (0, 2) ∧ ¬ jointEquiv shifts spot (0, 0) (0, 2)
```

## 4. Three possibilities

Claim: for a nonempty family (`[Nonempty ι]`, at least one registration) of relabellings of
non-involutive registrations of three possibilities, meet equivalence implies joint equivalence
for every readout. The nonempty hypothesis is needed: with no operations the meet relates every
pair while joint equivalence is still readout equality (the empty word); with the involution (0 1) included and the readout
"pair (0, 1) is occupied", a meet-equivalent pair is not jointly equivalent.

```lean
theorem fin_three_composes {ι O : Type*} [Nonempty ι] (s : ι → Equiv.Perm (Fin 3))
    (hs : ∀ i, s i * s i ≠ 1) (r : Fin 3 × Fin 3 → O) (x y : Fin 3 × Fin 3)
    (hm : meetEquiv (fun i => ⇑(relabel (s i))) r x y) :
    jointEquiv (fun i => ⇑(relabel (s i))) r x y

theorem fin_three_involution_emergence :
    t01 * t01 = 1 ∧
    meetEquiv (fun i => ⇑(relabel (mixed i))) (fun p => decide (p = ((0 : Fin 3), (1 : Fin 3))))
      (0, 0) (0, 2) ∧
    ¬ jointEquiv (fun i => ⇑(relabel (mixed i))) (fun p => decide (p = ((0 : Fin 3), (1 : Fin 3))))
      (0, 0) (0, 2)
```

## 5. Four possibilities and invariant readouts

Claim: for the relabellings of (0 1 2) and (1 2 3) on four possibilities with the readout
"pair (0, 0) is occupied", a meet-equivalent pair is not jointly equivalent. With a readout
invariant under **every** relabelling (the hypothesis quantifies over all permutations σ, not
only over the operations used), joint equivalence is readout equality for every finite type of
possibilities (`[Fintype n]`, any finite n), for any family including the empty one. Composition in the sense of item 1 (meet equivalence implies joint
equivalence) follows when the family has at least one operation, since each relabelling then
also preserves the readout's future and the meet is readout equality; with no operations it fails
(a diagonal-indicator readout is invariant yet separates diagonal from off-diagonal pairs).

Corrections: the G02 EKOS record and an earlier review request described this hypothesis as
"invariant under the operations"; the Lean hypothesis is stronger (invariance under all
relabellings). The same record and PREMISES.md stated items 4 and 5 without the requirement of
at least one operation. Both overstated the results; the wording here is the accurate one.

```lean
theorem fin_four_emergence :
    meetEquiv relabelOps origin (3, 3) (3, 1) ∧ ¬ jointEquiv relabelOps origin (3, 3) (3, 1)

theorem fin_four_not_composes :
    ¬ ∀ x y, meetEquiv relabelOps origin x y → jointEquiv relabelOps origin x y

theorem relabel_invariant_composes {n : Type} {ι O : Type*} [Fintype n] (s : ι → Equiv.Perm n)
    (r : n × n → O) (hr : ∀ σ p, r (relabel σ p) = r p) (x y : n × n) :
    jointEquiv (fun i => ⇑(relabel (s i))) r x y ↔ r x = r y
```

## 6. Saturation

Claim: on a finite carrier, along any sequence of operation families whose joint equivalences get
finer at each stage, the joint equivalence is eventually constant. (The hypothesis is on the
equivalences, so it covers increasing operation sets and more.)

```lean
theorem saturates [Finite X] (G : ℕ → ι → X → X)
    (hchain : ∀ k x y, jointEquiv (G (k + 1)) r x y → jointEquiv (G k) r x y) :
    ∃ N, ∀ k, N ≤ k → ∀ x y, jointEquiv (G k) r x y ↔ jointEquiv (G N) r x y
```

## Verdict

To be completed by the independent reviewer: MATCH or MISMATCH per item, and overall.

The reviewer column records the independent reviewer's own words, linked to where they were
given. The producer's reading is not a verdict.

### Round 1 (claims as merged in #61)

Codex (independent reviewer; question asked on rpnewby/ToE#64, answer relayed by the owner on
2026-12-15), verbatim:

| Item | Statement(s) | Producer's reading | Independent reviewer, round 1 |
|---|---|---|---|
| 1 | `meet_sufficient_iff` | MATCH | MATCH |
| 2 | `toFactors_injective_iff` | MATCH | MISMATCH: The claim omits `[Nonempty ι]`. With no operations, the displayed condition is vacuous, but the canonical map need not be injective. |
| 3 | `emergence_not_injective`, `commuting_not_sufficient` | MATCH | MATCH |
| 4 | `fin_three_composes`, `fin_three_involution_emergence` | MATCH | MATCH |
| 5 | `fin_four_emergence`, `fin_four_not_composes`, `relabel_invariant_composes` | MATCH | MISMATCH: The claim omits `[Fintype n]`; the quoted theorem assumes a finite possibility type, whereas “at every n” states no such restriction. |
| 6 | `saturates` | MATCH | MATCH |
| Overall | | MATCH | MISMATCH under the requested exact-hypothesis standard. All quoted Lean statements are verbatim source statements at c1f9b1d, with proofs omitted. |

Both mismatches were corrected in the claims of items 2 and 5 above; the Lean statements are
unchanged.

### Round 2 (corrected claims of items 2 and 5)

Codex, verbatim (relayed by the owner on 2026-12-15). Before answering, Codex repeated the
round-1 check on a fresh fetch of the files at the specified commits with the same verdicts, noting
that all quoted statements are verbatim with proofs omitted.

| Item | Independent reviewer, round 2 |
|---|---|
| 2 | MATCH |
| 5 | MATCH |
| Overall (all six items) | MATCH |

Earlier review: on rpnewby/ToE#61 Codex found two mismatches on the first draft (the nonempty-family
hypothesis in items 4 and 5), both corrected before merge, and no further findings. That review did
not state a per-item verdict, which this table asks for.
