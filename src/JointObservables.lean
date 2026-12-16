import Composition

/-!
# Observables of a system with several operations (G04)

`FutureSufficient.futureFunction_iff_factors_recipient` identifies the observables of a system
with one operation with the functions on its recipient. With several operations `F i` and one
readout `r`, the natural class is the *joint* observables: functions constant on joint
equivalence (no combined word of operations tells the states apart).

* `jointFunction_iff_factors`: a function is a joint observable iff it factors through the joint
  recipient.
* `run_observable`: the readout after any combined word is a joint observable.
* `future_is_joint`: every observable of a single operation is a joint observable.
* `meet_is_joint`: every function on the product of the separate recipients is a joint
  observable.
* `composite_observable_not_meet`: on the four-state system of `Composition` (`ops`, `obs`), the
  readout after the word `[false, true]` is a joint observable that is not constant on meet
  classes, so it is not a function on the separate recipients' product.
* `composite_observable_not_single`: in particular it is an observable of neither operation alone.

Classification for G04: exact characterisation and impossibility result. The observables of a
system with several operations are exactly the functions on the joint recipient; in general no
single recipient, and not even the product of all of them, carries them. This states the G04
next check. What stays an identification premise is B4, "observable = registration": which
joint observables are physically registered. It is the one premise of the correspondence, and
by `Composition`'s results it decides whether new structure appears.
-/

namespace ToE.JointObservables

open ToE.Composition ToE.FutureQuotient

variable {ι X O V : Type*} (F : ι → X → X) (r : X → O)

/-- A joint observable: constant on joint equivalence. -/
def JointFunction (G : X → V) : Prop := ∀ x y, jointEquiv F r x y → G x = G y

/-- **Joint observables are the functions on the joint recipient.** -/
theorem jointFunction_iff_factors (G : X → V) :
    JointFunction F r G ↔ ∃ g : JointRecipient F r → V, ∀ x, G x = g (JointRecipient.mk F r x) := by
  constructor
  · intro hG
    exact ⟨Quotient.lift G hG, fun x => rfl⟩
  · rintro ⟨g, hg⟩ x y hxy
    rw [hg x, hg y, (JointRecipient.mk_eq_iff F r x y).2 hxy]

/-- **The readout after any combined word is a joint observable.** -/
theorem run_observable (w : List ι) : JointFunction F r (fun x => r (run F w x)) :=
  fun _ _ h => h w

/-- **Every single-operation observable is a joint observable.** -/
theorem future_is_joint (i : ι) (G : X → V) (hG : ∀ x y, futureEquiv (F i) r x y → G x = G y) :
    JointFunction F r G :=
  fun x y h => hG x y (jointEquiv_le_each h i)

/-- **Every function on the meet is a joint observable.** -/
theorem meet_is_joint (G : X → V) (hG : ∀ x y, meetEquiv F r x y → G x = G y) :
    JointFunction F r G :=
  fun x y h => hG x y (jointEquiv_le_meet F r h)

/-- The composite observable of the four-state system: the readout after `false` then `true`. -/
def composite (x : Fin 4) : Bool := obs (run ops [false, true] x)

/-- **A joint observable not carried by the meet.** -/
theorem composite_observable_not_meet :
    JointFunction ops obs composite ∧ ¬ ∀ x y, meetEquiv ops obs x y → composite x = composite y := by
  refine ⟨run_observable ops obs [false, true], fun h => ?_⟩
  have := h 0 2 combined_emergence.1
  exact absurd this (by decide)

/-- **Nor by either operation alone.** -/
theorem composite_observable_not_single (i : Bool) :
    ¬ ∀ x y, futureEquiv (ops i) obs x y → composite x = composite y := by
  intro h
  have := h 0 2 (combined_emergence.1 i)
  exact absurd this (by decide)

end ToE.JointObservables
