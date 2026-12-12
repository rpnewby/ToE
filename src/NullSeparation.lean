import Mathlib
import GeneratorDrops
import RecordBurden

/-!
# F is separation from NULL

`RecordBurden` found that least record burden selects C and R but not F: without F, the
cheapest separating registration leaves one possibility with an empty record. This file shows
that this gap disappears once separation is applied to NULL as well.

A possibility is something that differs from NULL (the justification of O), and every
difference must be carried by marks (the justification of R). Represent NULL as a reference
possibility with an empty record: `withNull s` has possibilities `Option s.Ω`, with `none`
(NULL) never registered. Then
* `separates_withNull_iff`: separation over Ω ∪ {NULL} holds exactly when separation over Ω and
  F both hold. So F is separation from NULL: the same principle as R, applied to the base the
  world departs from. F belongs with R in the generative tier, not the contingent one.
* `least_with_null`: for records r, if the extended record map (NULL ↦ ∅) is injective and the
  burden is minimal, the registration is an injective count κ. So least record burden with
  separation from NULL selects C, R and F together.
* `unrecorded_is_null`: the cheaper registration of `RecordBurden.unrecorded_attains` fails
  separation from NULL: its unrecorded possibility has NULL's record.

A is untouched: it remains a precondition of the burden sum.
-/

namespace ToE.NullSeparation

open ToE.SixConditions ToE.GeneratorDrops ToE.RecordBurden

/-- The world together with NULL, a reference possibility that is never registered. -/
def withNull (s : System) : System where
  Ω := Option s.Ω
  Λ := s.Λ
  reg o l t := match o with
    | none => False
    | some x => s.reg x l t

theorem separates_withNull_iff (s : System) (t : Nat) :
    Separates (withNull s) t ↔ Separates s t ∧ FAt s t := by
  constructor
  · intro h
    refine ⟨fun x y hxy => Option.some_injective _ (h (some x) (some y) hxy), fun x => ?_⟩
    by_contra hx
    push_neg at hx
    have := h (some x) none (fun l => ⟨fun hl => hx l hl, fun hl => hl.elim⟩)
    exact Option.some_ne_none _ this
  · rintro ⟨hS, hF⟩ x y h
    rcases x with _ | x <;> rcases y with _ | y
    · rfl
    · obtain ⟨l, hl⟩ := hF y
      exact ((h l).2 hl).elim
    · obtain ⟨l, hl⟩ := hF x
      exact ((h l).1 hl).elim
    · exact congrArg some (hS x y h)

variable {Ω Λ : Type} [Fintype Ω] [DecidableEq Λ]

/-- Least record burden, with separation from NULL, is an injective count: C, R and F. -/
theorem least_with_null (r : Ω → Finset Λ)
    (hsep : Function.Injective (fun o : Option Ω => o.elim ∅ r))
    (hmin : burden r = Fintype.card Ω) :
    ∃ κ : Ω → Λ, Function.Injective κ ∧ ∀ x, r x = {κ x} := by
  have hF : ∀ x, (r x).Nonempty := by
    intro x
    rw [Finset.nonempty_iff_ne_empty]
    intro hx
    have := @hsep (some x) none (by simp [hx])
    exact Option.some_ne_none _ this
  have hinj : Function.Injective r := fun x y h =>
    Option.some_injective _ (@hsep (some x) (some y) (by simp [h]))
  exact least_is_kappa r hF hinj hmin

/-- The cheaper registration without F gives its unrecorded possibility NULL's record. -/
theorem unrecorded_is_null :
    ¬ Function.Injective (fun o : Option Bool =>
      o.elim ∅ (fun x : Bool => if x then ({()} : Finset Unit) else ∅)) := by
  intro h
  have := @h (some false) none (by simp)
  exact Option.some_ne_none _ this

end ToE.NullSeparation
