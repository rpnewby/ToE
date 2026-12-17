import SixNoSpace

/-!
# The six carry no causal order among the possibilities (G03, GCPU-06)

GCPU-06 left causality and complexity open after space (`SixNoSpace`). A causal order between
possibilities would be an asymmetric relation: if `x` precedes `y`, then `y` does not precede
`x`. This module shows that the six fix no such relation: every asymmetric relation preserved by
the eventual self-equivalences of a model of the six is empty. Causal order, like spatial
structure, would have to come from outside the six. The order of replays in time, which S does
fix (`arrow_unique`), is a relation between times, not between possibilities.

* `irrefl_of_asymm`: an asymmetric relation relates nothing to itself.
* `no_invariant_asymm`: in a model of the six, every asymmetric relation between possibilities
  that every eventual self-equivalence preserves is empty.
* `no_invariant_strict_order`: in particular no strict partial order between possibilities is
  invariant unless it is empty.

Classification for G03: impossibility result (GCPU-06, causality among possibilities).
-/

namespace ToE.SixNoCausalOrder

open ToE.SixConditions ToE.ConditionLattice ToE.SixNoSpace

/-- **An asymmetric relation relates nothing to itself.** -/
theorem irrefl_of_asymm {α : Type*} {R : α → α → Prop} (hA : ∀ x y, R x y → ¬ R y x) (x : α) :
    ¬ R x x := fun h => hA x x h h

/-- **No asymmetric relation between possibilities is invariant, unless empty.** -/
theorem no_invariant_asymm {s : System} (hP : P s) (R : s.Ω → s.Ω → Prop)
    (hR : ∀ N (e : EvIsoAt s s N N) x y, R x y ↔ R (e.eΩ x) (e.eΩ y))
    (hA : ∀ x y, R x y → ¬ R y x) : ∀ x y, ¬ R x y := by
  intro x y h
  by_cases hxy : x = y
  · subst hxy
    exact irrefl_of_asymm hA x h
  · have hyx : R y x := ((invariant_trivial hP R hR).2 x y y x hxy (Ne.symm hxy)).1 h
    exact hA x y h hyx

/-- **No strict partial order between possibilities is invariant, unless empty.** -/
theorem no_invariant_strict_order {s : System} (hP : P s) (r : s.Ω → s.Ω → Prop)
    [IsStrictOrder s.Ω r]
    (hR : ∀ N (e : EvIsoAt s s N N) x y, r x y ↔ r (e.eΩ x) (e.eΩ y)) : ∀ x y, ¬ r x y :=
  no_invariant_asymm hP r hR fun _ _ h => asymm h

end ToE.SixNoCausalOrder
