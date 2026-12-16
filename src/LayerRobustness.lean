import Layering

/-!
# Robust sufficiency across layers, and branching (G11)

`Layering` shows the emergence criterion transfers between layers exactly along the pulled-back
readout. This file answers which layer maps carry the criterion for every readout, and how
branching (several upper layers over one lower layer) combines.

`Sufficient F r`: meet equivalence implies joint equivalence, so the operations together
separate nothing that each alone leaves together (no emergence for the readout `r`).
`Robust F`: sufficient for every readout.

* `sufficient_restricts`: an upper readout's sufficiency always pulls back to the lower layer
  (no surjectivity needed).
* `sufficient_descends`, `robust_descends`: along a surjective layer map, sufficiency of the
  pulled-back readout and robustness pass up to the upper layer.
* `robust_restricts`: along an injective layer map (a subsystem), robustness passes down.
* `robust_of_single`: one operation is always robust, so in a nonempty family emergence needs
  two operations. `empty_not_robust`: the empty family is not robust (meet equivalence is then
  vacuous, while the empty word still reads the state).
* `not_robust_ops`: G02's four-state system is not robust.
* `pair_sufficient`, `branch_combine`: two sufficient readouts give a sufficient paired readout,
  so sufficient branches combine into a sufficient joint readout of the lower layer.
* `pair_not_inherited`: a sufficient paired readout can have an insufficient component, so
  sufficiency of the combination does not pass to the branches.

Classification for G11 (layering and branching): exact characterisation. Robustness is carried
up by surjective layer maps and down by injective ones; combining branches preserves sufficiency
and splitting them does not.
-/

namespace ToE.LayerRobustness

open ToE.Composition ToE.FutureQuotient ToE.Layering Function

universe u

variable {ι X Y : Type*}

/-- No emergence for the readout `r`: meet equivalence implies joint equivalence. -/
def Sufficient {P : Type*} (F : ι → X → X) (r : X → P) : Prop :=
  ∀ x y, meetEquiv F r x y → jointEquiv F r x y

/-- No emergence for any readout (with values in `Type u`). -/
def Robust (F : ι → X → X) : Prop := ∀ (P : Type u) (r : X → P), Sufficient F r

variable {F : ι → X → X} {G : ι → Y → Y} {π : X → Y}

/-- **Upper sufficiency pulls back.** -/
theorem sufficient_restricts {P : Type*} (h : Intertwines F G π) {s : Y → P}
    (hs : Sufficient G s) : Sufficient F (s ∘ π) := fun x y hm =>
  (joint_pullback s h x y).2 (hs _ _ ((meet_pullback s h x y).1 hm))

/-- **Along a surjective layer map, lower sufficiency for the pulled-back readout passes up.** -/
theorem sufficient_descends {P : Type*} (h : Intertwines F G π) (hπ : Surjective π) {s : Y → P}
    (hl : Sufficient F (s ∘ π)) : Sufficient G s :=
  (upper_sufficient_iff s h hπ).2 hl

/-- **Robustness passes up a surjective layer map.** -/
theorem robust_descends (h : Intertwines F G π) (hπ : Surjective π) (hF : Robust.{u} F) :
    Robust.{u} G := fun _ s => sufficient_descends h hπ (hF _ (s ∘ π))

/-- **Robustness passes down an injective layer map.** -/
theorem robust_restricts (h : Intertwines F G π) (hπ : Injective π) (hG : Robust.{u} G) :
    Robust.{u} F := by
  intro P r x y hm
  have : Nonempty X := ⟨x⟩
  have hr : r = (r ∘ invFun π) ∘ π := funext fun z => by simp [leftInverse_invFun hπ z]
  rw [hr] at hm ⊢
  exact sufficient_restricts h (hG P (r ∘ invFun π)) x y hm

/-- A word of a single operation is an iterate. -/
theorem run_single (f : X → X) (w : List Unit) (x : X) :
    run (fun _ => f) w x = f^[w.length] x := by
  induction w generalizing x with
  | nil => rfl
  | cons _ w ih => rw [run_cons, ih, List.length_cons, iterate_succ_apply]

/-- **One operation is always robust.** -/
theorem robust_of_single (f : X → X) : Robust.{u} (fun (_ : Unit) => f) := by
  intro P r x y hm w
  rw [run_single, run_single]
  exact hm () w.length

/-- **The empty family is not robust.** With no operations meet equivalence holds vacuously, but
the empty word reads the state, so the identity readout on `Bool` is not sufficient. -/
theorem empty_not_robust (F : Empty → Bool → Bool) : ¬ Robust.{0} F := fun h =>
  Bool.false_ne_true (h Bool id false true (fun i => i.elim) [])

/-- **G02's four-state system is not robust.** -/
theorem not_robust_ops : ¬ Robust.{0} ops := fun h =>
  combined_emergence.2 (h Bool obs 0 2 combined_emergence.1)

/-- **Sufficient readouts pair to a sufficient readout.** -/
theorem pair_sufficient {P Q : Type*} {r₁ : X → P} {r₂ : X → Q} (h₁ : Sufficient F r₁)
    (h₂ : Sufficient F r₂) : Sufficient F (fun x => (r₁ x, r₂ x)) := by
  intro x y hm w
  have m₁ : meetEquiv F r₁ x y := fun i n => congrArg Prod.fst (hm i n)
  have m₂ : meetEquiv F r₂ x y := fun i n => congrArg Prod.snd (hm i n)
  exact Prod.ext (h₁ x y m₁ w) (h₂ x y m₂ w)

/-- **Branches combine.** Two upper layers over one lower layer, each sufficient for its
readout, give a lower layer sufficient for the joint readout of both branches. -/
theorem branch_combine {Y₁ Y₂ P Q : Type*} {G₁ : ι → Y₁ → Y₁} {G₂ : ι → Y₂ → Y₂}
    {π₁ : X → Y₁} {π₂ : X → Y₂} {s₁ : Y₁ → P} {s₂ : Y₂ → Q} (h₁ : Intertwines F G₁ π₁)
    (h₂ : Intertwines F G₂ π₂) (hs₁ : Sufficient G₁ s₁) (hs₂ : Sufficient G₂ s₂) :
    Sufficient F (fun x => (s₁ (π₁ x), s₂ (π₂ x))) :=
  pair_sufficient (sufficient_restricts h₁ hs₁) (sufficient_restricts h₂ hs₂)

/-- **Splitting does not inherit sufficiency.** For the four-state system, the readout paired
from `full` and `obs` is sufficient, but its component `obs` is not. -/
theorem pair_not_inherited :
    Sufficient ops (fun x => (full x, obs x)) ∧ ¬ Sufficient ops obs := by
  refine ⟨fun x y hm w => ?_, fun h => combined_emergence.2 (h 0 2 combined_emergence.1)⟩
  have : x = y := congrArg Prod.fst (hm false 0)
  rw [this]

end ToE.LayerRobustness
