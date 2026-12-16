import LayerRobustness
import ObservableAlgebra

/-!
# Robustness and commutation are independent (G11)

`RobustBool` characterises robust operation families (no emergence for any readout) by
two-valued readouts. This file relates robustness to the operator algebra of `ObservableAlgebra`:
does commutation of the operations, equivalently of their pullbacks, decide robustness? It does
not, in either direction.

* `shifts_not_robust`: the two translations of the 3 × 3 torus commute and are not robust.
* `robust_of_constant`: every nonempty family of constant maps is robust.
* `consts_robust`: in particular the two constant maps of `ObservableAlgebra`, which do not
  commute, are robust.
* `robust_independent_of_commuting`: commuting does not imply robust, and robust does not imply
  commuting, also at the level of pullbacks.

Classification for G11: impossibility result. Commutativity of the operator algebra generated
by the dynamics does not characterise the absence of emergence. Robustness is a property of
how the iterates of the operations separate states (`RobustBool.robust_iff_subsets`), not of
whether the operations commute.
-/

namespace ToE.RobustCommute

open ToE.Composition ToE.LayerRobustness ToE.ObservableAlgebra

universe u

/-- **The commuting torus translations are not robust.** -/
theorem shifts_not_robust : ¬ Robust.{0} shifts := fun h =>
  commuting_not_sufficient.2.2 (h Bool spot _ _ commuting_not_sufficient.2.1)

/-- **Every nonempty family of constant maps is robust.** (An empty family is not:
`LayerRobustness.empty_not_robust`.) -/
theorem robust_of_constant {ι X : Type*} [Nonempty ι] (F : ι → X → X)
    (hF : ∀ i x y, F i x = F i y) : Robust.{u} F := by
  intro P r x y hm w
  cases w with
  | nil => exact hm (Classical.arbitrary ι) 0
  | cons i w =>
    show r (run F w (F i x)) = r (run F w (F i y))
    rw [hF i x y]

/-- **The two constant maps are robust.** -/
theorem consts_robust : Robust.{u} consts :=
  robust_of_constant consts (fun i _ _ => by cases i <;> rfl)

/-- **Robustness and commutation are independent.** The torus translations commute (as do their
pullbacks) and are not robust; the two constant maps do not commute (nor do their pullbacks) and
are robust. -/
theorem robust_independent_of_commuting (K : Type*) [CommRing K] [Nontrivial K] :
    (Commute (pull K (shifts false)) (pull K (shifts true)) ∧ ¬ Robust.{0} shifts) ∧
      (¬ Commute (pull K (consts false)) (pull K (consts true)) ∧ Robust.{u} consts) :=
  ⟨⟨torus_commute K, shifts_not_robust⟩, ⟨consts_noncommute K, consts_robust⟩⟩

end ToE.RobustCommute
