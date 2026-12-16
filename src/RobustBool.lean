import LayerRobustness

/-!
# Robustness is decided by two-valued readouts (G11)

`LayerRobustness` calls an operation family robust when every readout, into any type, is
sufficient (no emergence). This file characterises robustness intrinsically: it is enough to
test readouts with two values, that is, subsets of the states.

* `meetEquiv_fiber`, `jointEquiv_fiber`: a readout's meet equivalence implies meet equivalence
  for the indicator of each of its level sets; a readout's joint equivalence is the conjunction of
  joint equivalence for the indicators of all its level sets.
* `sufficient_of_fibers`: if the indicator of every level set of `r` is sufficient, so is `r`.
* `robust_iff_bool`: a family is robust iff every `Bool`-valued readout is sufficient.
* `robust_iff_robust`: robustness does not depend on the universe of the readout values.
* `robust_iff_subsets`: equivalently, for every property `S` of states, two states that each single
  operation keeps on the same side of `S` at every step are kept on the same side by every word.

Classification for G11: exact characterisation. Emergence for some readout exists iff it exists
for a yes/no readout; for a finite state space, robustness is a condition on its finitely many
subsets.
-/

namespace ToE.RobustBool

open ToE.Composition ToE.FutureQuotient ToE.LayerRobustness

universe u v

variable {ι X : Type*} {F : ι → X → X}

/-- The indicator of the level set of `r` through `p`. -/
def fiber {P : Type*} [DecidableEq P] (r : X → P) (p : P) (x : X) : Bool := decide (r x = p)

variable {P : Type*} [DecidableEq P] {r : X → P}

theorem meetEquiv_fiber {x y : X} (h : meetEquiv F r x y) (p : P) :
    meetEquiv F (fiber r p) x y := fun i n => by
  show fiber r p _ = fiber r p _
  unfold fiber
  rw [h i n]

theorem jointEquiv_fiber {x y : X} : jointEquiv F r x y ↔ ∀ p, jointEquiv F (fiber r p) x y := by
  constructor
  · intro h p w
    show fiber r p _ = fiber r p _
    unfold fiber
    rw [h w]
  · intro h w
    have := h (r (run F w x)) w
    unfold fiber at this
    rw [decide_eq_true (rfl : r (run F w x) = r (run F w x))] at this
    exact (of_decide_eq_true this.symm).symm

/-- **Sufficiency follows from the level sets.** -/
theorem sufficient_of_fibers (h : ∀ p, Sufficient F (fiber r p)) : Sufficient F r :=
  fun x y hm => jointEquiv_fiber.2 fun p => h p x y (meetEquiv_fiber hm p)

/-- **Robustness is decided by two-valued readouts.** -/
theorem robust_iff_bool : Robust.{u} F ↔ ∀ r : X → Bool, Sufficient F r := by
  constructor
  · intro h r x y hm
    have := h (ULift.{u} Bool) (fun x => ULift.up (r x)) x y
      (fun i n => congrArg ULift.up (hm i n))
    exact fun w => congrArg ULift.down (this w)
  · intro h P r
    classical
    exact sufficient_of_fibers fun p => h _

/-- **Robustness does not depend on the universe of readout values.** -/
theorem robust_iff_robust : Robust.{u} F ↔ Robust.{v} F :=
  robust_iff_bool.trans robust_iff_bool.symm

/-- **Robustness as a condition on subsets of the states.** -/
theorem robust_iff_subsets : Robust.{u} F ↔ ∀ S : X → Prop, ∀ x y,
    (∀ i n, (S ((F i)^[n] x) ↔ S ((F i)^[n] y))) → ∀ w, (S (run F w x) ↔ S (run F w y)) := by
  classical
  rw [robust_iff_bool]
  constructor
  · intro h S x y hm w
    exact decide_eq_decide.1 (h (fun z => decide (S z)) x y
      (fun i n => decide_eq_decide.2 (hm i n)) w)
  · intro h r x y hm w
    exact Bool.eq_iff_iff.2 (h (fun z => r z = true) x y (fun i n => by
      show r _ = true ↔ r _ = true
      rw [hm i n]) w)

end ToE.RobustBool
