import Mathlib.Data.Set.Operations
import Mathlib.Logic.Function.Basic

/-!
# GM shadow/action factorization kernel

This file states the exact information-loss criterion used across GM fibres.
It is deliberately independent of finiteness: a target action factors through
a shadow exactly when it is constant on every shadow fibre.
-/

universe u v w

namespace GM

def FactorsThrough {X : Type u} {Q : Type v} {Y : Type w}
    (target : X → Y) (shadow : X → Q) : Prop :=
  ∃ lift : Q → Y, target = lift ∘ shadow

def rangePoint {X : Type u} {Q : Type v} (shadow : X → Q) (x : X) : Set.range shadow :=
  ⟨shadow x, ⟨x, rfl⟩⟩

theorem exists_range_factor_iff_fiber_constant
    {X : Type u} {Q : Type v} {Y : Type w}
    (target : X → Y) (shadow : X → Q) :
    (∃ lift : Set.range shadow → Y,
      ∀ x, lift (rangePoint shadow x) = target x) ↔
      ∀ x y, shadow x = shadow y → target x = target y := by
  constructor
  · rintro ⟨lift, hlift⟩ x y hxy
    rw [← hlift x, ← hlift y]
    exact congrArg lift (Subtype.ext hxy)
  · intro hfiber
    classical
    let lift : Set.range shadow → Y := fun q => target (Classical.choose q.property)
    refine ⟨lift, ?_⟩
    intro x
    apply hfiber
    exact Classical.choose_spec (rangePoint shadow x).property

theorem factorsThrough_iff_fiber_constant
    {X : Type u} {Q : Type v} {Y : Type w} [Nonempty Y]
    (target : X → Y) (shadow : X → Q) :
    FactorsThrough target shadow ↔
      ∀ x y, shadow x = shadow y → target x = target y := by
  constructor
  · rintro ⟨lift, rfl⟩ x y hxy
    simp only [Function.comp_apply]
    rw [hxy]
  · intro hfiber
    classical
    let lift : Q → Y := fun q =>
      if hq : q ∈ Set.range shadow then target (Classical.choose hq)
      else Classical.choice inferInstance
    refine ⟨lift, ?_⟩
    funext x
    simp only [Function.comp_apply]
    simp only [lift, dite_eq_left (Set.mem_range_self x)]
    apply hfiber
    exact (Classical.choose_spec (Set.mem_range_self x)).symm

theorem no_factor_of_fiber_separation
    {X : Type u} {Q : Type v} {Y : Type w} [Nonempty Y]
    {target : X → Y} {shadow : X → Q} {x y : X}
    (sameShadow : shadow x = shadow y)
    (differentTarget : target x ≠ target y) :
    ¬ FactorsThrough target shadow := by
  intro hfactor
  exact differentTarget ((factorsThrough_iff_fiber_constant target shadow).mp hfactor x y sameShadow)

end GM
