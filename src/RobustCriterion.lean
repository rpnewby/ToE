import RobustCover

/-!
# An exact criterion for robustness (G11)

`RobustCover` showed that covering (every word an iterate of one member) is sufficient for
robustness but not necessary, and left open a criterion that is both. This module gives one.

For two states `x`, `y`, link `F i`^[n] x with `F i`^[n] y for every member `i` and every `n`
(`Link`). These are exactly the pairs a single member, run alone, compares. The family is
*orbit-connected* when, for every word, its images of `x` and `y` are joined by a chain of such
links (`OrbitConnected`).

* `sufficient_of_connected`: an orbit-connected family has no emergence for any readout. A
  readout that agrees on every link is constant along every chain of links.
* `connected_of_robust`: conversely, a robust family is orbit-connected. Read with the
  two-valued readout "is chain-linked to the image of `x`", which agrees on every link.
* `robust_iff_connected`: **robust exactly when orbit-connected**, on any state space and any
  index type, with no finiteness.
* `robust_univ`: robustness does not depend on the universe of the readouts.
* `connected_of_cover`: covering is the special case where each pair of images is itself a link.

Classification for G11: exact characterisation (native derivation). The condition is stated on
the family alone, with no readout.
-/

namespace ToE.RobustCriterion

open ToE.Composition ToE.FutureQuotient ToE.LayerRobustness ToE.RobustCover

universe u v

variable {ι X : Type*}

/-- `a` and `b` are the `n`-th images of `x` and `y` under one member. -/
def Link (F : ι → X → X) (x y : X) (a b : X) : Prop :=
  ∃ i n, a = (F i)^[n] x ∧ b = (F i)^[n] y

/-- Every word's images of any two states are joined by a chain of links. -/
def OrbitConnected (F : ι → X → X) : Prop :=
  ∀ x y (w : List ι), Relation.EqvGen (Link F x y) (run F w x) (run F w y)

variable {F : ι → X → X}

/-- **A readout that is meet-equivalent at `x`, `y` is constant along chains of links.** -/
theorem eq_of_chain {P : Type*} {r : X → P} {x y : X} (hm : meetEquiv F r x y) {a b : X}
    (h : Relation.EqvGen (Link F x y) a b) : r a = r b := by
  induction h with
  | rel a b hab =>
    obtain ⟨i, n, rfl, rfl⟩ := hab
    exact hm i n
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Orbit-connected families have no emergence for any readout.** -/
theorem sufficient_of_connected (h : OrbitConnected F) {P : Type*} (r : X → P) :
    Sufficient F r := fun x y hm w => eq_of_chain hm (h x y w)

/-- **Robust families are orbit-connected.** -/
theorem connected_of_robust (h : Robust.{u} F) : OrbitConnected F := by
  classical
  intro x y w
  let r : X → ULift.{u} Bool := fun z =>
    ULift.up (decide (Relation.EqvGen (Link F x y) (run F w x) z))
  have hm : meetEquiv F r x y := fun i n => by
    have hl : Relation.EqvGen (Link F x y) ((F i)^[n] x) ((F i)^[n] y) :=
      Relation.EqvGen.rel _ _ ⟨i, n, rfl, rfl⟩
    have hiff : Relation.EqvGen (Link F x y) (run F w x) ((F i)^[n] x) ↔
        Relation.EqvGen (Link F x y) (run F w x) ((F i)^[n] y) :=
      ⟨fun h => h.trans _ _ _ hl, fun h => h.trans _ _ _ hl.symm⟩
    simp only [r, hiff]
  have hj := congrArg ULift.down (h _ r x y hm w)
  simp only [r, decide_eq_decide] at hj
  exact hj.1 (Relation.EqvGen.refl _)

/-- **Robust exactly when orbit-connected.** -/
theorem robust_iff_connected : Robust.{u} F ↔ OrbitConnected F :=
  ⟨connected_of_robust, fun h _ r => sufficient_of_connected h r⟩

/-- **Robustness does not depend on the universe of the readouts.** -/
theorem robust_univ : Robust.{u} F ↔ Robust.{v} F :=
  robust_iff_connected.trans robust_iff_connected.symm

/-- **Covering is the case where each pair of images is a single link.** -/
theorem connected_of_cover (h : Covered F) : OrbitConnected F := fun x y w => by
  obtain ⟨i, n, hw⟩ := h w
  rw [hw]
  exact Relation.EqvGen.rel _ _ ⟨i, n, rfl, rfl⟩

end ToE.RobustCriterion
