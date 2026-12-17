import SixNoSpace

/-!
# The six grade no possibility above another (G03, GCPU-06)

GCPU-06 asked which emergent properties the six give; space (`SixNoSpace`) and causal order
(`SixNoCausalOrder`) are settled. This module settles complexity in the sense of a measure on the
possibilities: any quantity attached to single possibilities that every eventual
self-equivalence preserves is constant. So the six rank no possibility as more complex, larger or
more special than another. It says nothing about the complexity of models as wholes (how many
possibilities, how long settling takes), which differs between models and is not fixed by the six.

* `invariant_const`: in a model of the six, a function on possibilities, with values in any type,
  preserved by every eventual self-equivalence, takes the same value on all possibilities.
* `invariant_pred`: in particular an invariant property holds of every possibility or of none.

Classification for G03: impossibility result (GCPU-06, complexity as a grading of possibilities).
-/

namespace ToE.SixNoGrading

open ToE.SixConditions ToE.ConditionLattice ToE.SixNoSpace

/-- **Invariant quantities on possibilities are constant.** -/
theorem invariant_const {s : System} (hP : P s) {β : Sort*} (f : s.Ω → β)
    (hf : ∀ N (e : EvIsoAt s s N N) x, f (e.eΩ x) = f x) : ∀ x y, f x = f y := by
  classical
  obtain ⟨N, hN⟩ := perm_extends hP
  intro x y
  obtain ⟨e, he⟩ := hN (Equiv.swap x y)
  have := hf N e x
  rw [he, Equiv.swap_apply_left] at this
  exact this.symm

/-- **An invariant property holds of every possibility or of none.** -/
theorem invariant_pred {s : System} (hP : P s) (p : s.Ω → Prop)
    (hp : ∀ N (e : EvIsoAt s s N N) x, p (e.eΩ x) ↔ p x) : (∀ x, p x) ∨ (∀ x, ¬ p x) := by
  by_cases h : ∃ x, p x
  · obtain ⟨x, hx⟩ := h
    left
    intro y
    have := invariant_const hP p (fun N e z => propext (hp N e z)) x y
    exact this ▸ hx
  · right
    intro x hx
    exact h ⟨x, hx⟩

end ToE.SixNoGrading
