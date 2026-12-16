import RecipientDistinctness

/-!
# O and R on recipient classes (G03)

`RecipientDistinctness` shows that A, C, F and S descend to recipient classes and O and R do
not. G03's next check: restate O and R as conditions on recipient classes, if a restatement keeps
their role in P, or record that they are not readout-level conditions.

The restatement reads a condition on the joint recipient: `RecHolds X s := Holds X (collapse s)`.

* `recHolds_invariant`: every condition read this way descends to recipient classes.
* `recHolds_eq`: for A, C, F and S it is the condition itself.
* `O_of_recO`: recipient O ("two possibilities with different records") is stronger than O.
* `recR_of_R`: R is stronger than recipient R ("possibilities registering the same mark at the
  same replay have the same record").
* `eq_of_recEq`: under F and R at one replay, possibilities with the same record are equal.
* `mk_injective_of_P`, `P_collapse`: on a system satisfying P the collapse identifies nothing,
  and P holds for the collapse.
* `three`, `P_collapse_three`, `not_P_three`: the converse fails. A system with two
  possibilities sharing a record fails P while its recipient satisfies it.

Classification for G03: exact descent and impossibility. O and R individually are not
readout-level conditions, but the full set P keeps its role: every P-system is already
recipient-level (its record determines the possibility), and P passes to the recipient. Read on
the recipient, P is strictly weaker than P. It admits systems with duplicated possibilities that
no replay distinguishes.
-/

namespace ToE.RecipientConditions

open ToE.SixConditions ToE.ConditionSubsets ToE.PhysicalDistinctness ToE.RecipientDistinctness

/-- A condition read on the joint recipient. -/
def RecHolds (X : Cond) (s : System) : Prop := Holds X (collapse s)

/-- **Every condition read on the recipient descends to recipient classes.** -/
theorem recHolds_invariant {s s' : System} (h : RecipientEquiv s s') (X : Cond) :
    RecHolds X s ↔ RecHolds X s' :=
  holds_physEquiv h X

/-- **For A, C, F and S the recipient reading is the condition itself.** -/
theorem recHolds_eq {X : Cond} (hX : X ≠ .O ∧ X ≠ .R) (s : System) :
    RecHolds X s ↔ Holds X s :=
  holds_collapse s hX

/-- **Recipient O implies O.** -/
theorem O_of_recO {s : System} (h : RecHolds .O s) : Holds .O s := by
  obtain ⟨a, b, hab⟩ := h
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y => exact ⟨x, y, fun hxy => hab (hxy ▸ rfl)⟩

/-- **R implies recipient R.** -/
theorem recR_of_R {s : System} (h : Holds .R s) : RecHolds .R s := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun t ht a b l ha hb => ?_⟩
  induction a using Quotient.inductionOn with
  | h x =>
    induction b using Quotient.inductionOn with
    | h y => exact congrArg (Quotient.mk (recSetoid s)) (hN t ht x y l ha hb)

/-- **Under F and R at one replay, the record determines the possibility.** -/
theorem eq_of_recEq {s : System} {t : ℕ} (hF : FAt s t) (hR : RAt s t) {x y : s.Ω}
    (h : RecEq s x y) : x = y := by
  obtain ⟨l, hl⟩ := hF x
  exact hR x y l hl ((h l t).1 hl)

theorem recEq_eq_of_P {s : System} (hP : P s) : ∀ x y, RecEq s x y → x = y := by
  obtain ⟨_, ⟨N₁, hR⟩, _, _, ⟨N₂, hF⟩, _⟩ := hP
  exact fun x y h => eq_of_recEq (hF (max N₁ N₂) (le_max_right _ _)) (hR _ (le_max_left _ _)) h

/-- **On a P-system the collapse identifies nothing.** -/
theorem mk_injective_of_P {s : System} (hP : P s) :
    Function.Injective (Quotient.mk (recSetoid s)) :=
  fun x y h => recEq_eq_of_P hP x y (Quotient.exact h)

/-- **P passes to the joint recipient.** -/
theorem P_collapse {s : System} (hP : P s) : P (collapse s) := by
  have key := mk_injective_of_P hP
  obtain ⟨hO, hR, hA, hC, hF, hS⟩ := hP
  refine ⟨?_, recR_of_R hR, (holds_collapse s (X := .A) ⟨by decide, by decide⟩).2 hA,
    (holds_collapse s (X := .C) ⟨by decide, by decide⟩).2 hC,
    (holds_collapse s (X := .F) ⟨by decide, by decide⟩).2 hF,
    (holds_collapse s (X := .S) ⟨by decide, by decide⟩).2 hS⟩
  obtain ⟨x, y, hxy⟩ := hO
  exact ⟨_, _, fun h => hxy (key h)⟩

/-- Three possibilities; the first two register `false`, the third `true`, at every replay. -/
abbrev three : System := ⟨Fin 3, Bool, fun x l _ => l = decide (x = 2)⟩

/-- **The system fails P**: two possibilities register the same mark. -/
theorem not_P_three : ¬ P three := fun ⟨_, ⟨N, h⟩, _⟩ =>
  absurd (h N le_rfl (0 : Fin 3) 1 false (show false = decide ((0 : Fin 3) = 2) by decide)
    (show false = decide ((1 : Fin 3) = 2) by decide)) (by decide)

theorem recEq_three {x y : Fin 3} (h : decide (x = 2) = decide (y = 2)) : RecEq three x y :=
  fun l _ => by
    show l = decide (x = 2) ↔ l = decide (y = 2)
    rw [h]

/-- **Its recipient satisfies P.** -/
theorem P_collapse_three : P (collapse three) := by
  have hA : Holds .A three := ⟨0, fun _ _ => ⟨[false, true], fun _ l _ => by cases l <;> simp⟩⟩
  have hC : Holds .C three := ⟨0, fun _ _ x l m (hl : l = _) (hm : m = _) => hl.trans hm.symm⟩
  have hF : Holds .F three := ⟨0, fun _ _ x => ⟨decide (x = 2), rfl⟩⟩
  have hS : Holds .S three := ⟨0, fun _ _ _ _ h => h⟩
  refine ⟨⟨Quotient.mk (recSetoid three) 0, Quotient.mk (recSetoid three) 2, fun h => ?_⟩,
    ⟨0, fun t _ a b l ha hb => ?_⟩, (holds_collapse three (X := .A) ⟨by decide, by decide⟩).2 hA,
    (holds_collapse three (X := .C) ⟨by decide, by decide⟩).2 hC,
    (holds_collapse three (X := .F) ⟨by decide, by decide⟩).2 hF,
    (holds_collapse three (X := .S) ⟨by decide, by decide⟩).2 hS⟩
  · have := ((Quotient.exact h : RecEq three 0 2) false 0).1 (by decide)
    exact absurd this (by decide)
  · induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        have ha' : l = decide (x = 2) := ha
        have hb' : l = decide (y = 2) := hb
        exact Quotient.sound (recEq_three (ha'.symm.trans hb'))

/-- **Read on the recipient, P is strictly weaker than P.** -/
theorem recipient_P_weaker : (∀ s, P s → P (collapse s)) ∧ ∃ s, P (collapse s) ∧ ¬ P s :=
  ⟨fun _ => P_collapse, three, P_collapse_three, not_P_three⟩

end ToE.RecipientConditions
