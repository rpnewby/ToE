import ObservableAlgebra

/-!
# Native symmetries of the dynamics (G05)

G05 asks for the symmetry of the native dynamics without assuming a group. A *native symmetry*
of an operation family `F` is a permutation of the states that commutes with every operation.
Through the pullback of `ObservableAlgebra`, these are exactly the state permutations whose
pullback commutes with every generator of the operator algebra.

* `symmetries`: the native symmetries form a subgroup of the permutation group.
* `isSymmetry_iff_pull`: `σ` is a native symmetry iff its pullback commutes with the pullback of
  every operation.
* `ops_symmetry_trivial`: G02's emergence system (`ops`) has only the identity.
* `consts_symmetry_trivial`: the two constant maps have only the identity.
* `translation_symmetry`, `torus_symmetry_card`: every translation of the 3 × 3 torus is a native
  symmetry of `shifts`, so its symmetry group has at least 9 elements.

Classification for G05: contingent property. The native symmetry group is computed from the
dynamics, not assumed. It is trivial for G02's system and for the constants, and contains the
abelian group of 9 torus translations for the commuting shifts. No continuous group appears on
these finite systems, consistent with `SymmetryKernel`.
-/

namespace ToE.NativeSymmetry

open ToE.Composition ToE.ObservableAlgebra

variable {ι α : Type*}

/-- `σ` commutes with every operation. -/
def IsSymmetry (F : ι → α → α) (σ : Equiv.Perm α) : Prop := ∀ i x, σ (F i x) = F i (σ x)

/-- **The native symmetries form a group.** -/
def symmetries (F : ι → α → α) : Subgroup (Equiv.Perm α) where
  carrier := {σ | IsSymmetry F σ}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {σ τ} hσ hτ i x => by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hτ i x, hσ i (τ x)]
  inv_mem' := fun {σ} hσ i x => by
    have h := hσ i (σ.symm x)
    rw [Equiv.apply_symm_apply] at h
    show σ.symm (F i x) = F i (σ.symm x)
    rw [← h, Equiv.symm_apply_apply]

/-- **Native symmetries are the permutations whose pullback commutes with every generator.** -/
theorem isSymmetry_iff_pull (K : Type*) [CommRing K] [Nontrivial K] (F : ι → α → α)
    (σ : Equiv.Perm α) : IsSymmetry F σ ↔ ∀ i, Commute (pull K σ) (pull K (F i)) := by
  simp only [pull_commute_iff]
  rfl

instance (F : Bool → Fin 4 → Fin 4) (σ : Equiv.Perm (Fin 4)) : Decidable (IsSymmetry F σ) := by
  unfold IsSymmetry; infer_instance

instance (F : Bool → Fin 2 → Fin 2) (σ : Equiv.Perm (Fin 2)) : Decidable (IsSymmetry F σ) := by
  unfold IsSymmetry; infer_instance

/-- **G02's emergence system has no native symmetry but the identity.** -/
theorem ops_symmetry_trivial : ∀ σ : Equiv.Perm (Fin 4), IsSymmetry ops σ → σ = 1 := by
  decide

/-- **The two constant maps have no native symmetry but the identity.** -/
theorem consts_symmetry_trivial : ∀ σ : Equiv.Perm (Fin 2), IsSymmetry consts σ → σ = 1 := by
  decide

/-- **Every translation of the torus is a native symmetry of the commuting shifts.** -/
theorem translation_symmetry (v : Fin 3 × Fin 3) : IsSymmetry shifts (Equiv.addRight v) := by
  intro i x
  cases i <;> simp only [shifts, Equiv.coe_addRight] <;> refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add] <;> abel

/-- **The torus symmetry group has at least 9 elements.** -/
theorem torus_symmetry_card :
    Function.Injective (fun v : Fin 3 × Fin 3 => (⟨Equiv.addRight v, translation_symmetry v⟩ :
      symmetries shifts)) := by
  intro v w h
  have := congrArg (fun σ : symmetries shifts => (σ : Equiv.Perm (Fin 3 × Fin 3)) 0) h
  simpa using this

end ToE.NativeSymmetry
