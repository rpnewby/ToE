import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import HiggsStabiliser

/-!
# From infinitesimal to group-level invariance of the A2 Higgs table

`HiggsStabiliser` proves `rowLift D * B + B * Dᵀ = 0` for `D = L X`, `X` in the colour-and-charge
algebra, and every family block `B` of the A2 table. Exponentiating:

* `exp_intertwine`: if `A * M = M * C` for square `A`, `C` and rectangular `M`, then
  `exp A * M = M * exp C` (termwise on the exponential series).
* `group_invariant`: if `rowLift D * B + B * Dᵀ = 0` then `exp (rowLift D) * B * (exp D)ᵀ = B`.
* `a2_block_group_invariant`: every family block of the A2 table is fixed by
  `exp (rowLift (L X))` on rows and `exp (L X)` on columns, for every `X` in the algebra.

Scope: this covers the elements `exp X` of the identity component; it does not identify
`exp (rowLift D)` with the `1 ⊕ ρ` form used by `NativeShape`, and does not lift to the flattened
192 × 180 carrier with the spin factor.
-/

noncomputable section

open Matrix

namespace ToE.HiggsGroupLift

open ToE.HiggsStabiliser ToE.A2Assembly

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Right multiplication by a fixed rectangular matrix, as an additive map. -/
def mulRightHom (M : Matrix m n ℂ) : Matrix m m ℂ →+ Matrix m n ℂ where
  toFun X := X * M
  map_zero' := Matrix.zero_mul M
  map_add' X Y := Matrix.add_mul X Y M

/-- Left multiplication by a fixed rectangular matrix, as an additive map. -/
def mulLeftHom (M : Matrix m n ℂ) : Matrix n n ℂ →+ Matrix m n ℂ where
  toFun X := M * X
  map_zero' := Matrix.mul_zero M
  map_add' X Y := Matrix.mul_add M X Y

theorem pow_intertwine (A : Matrix m m ℂ) (C : Matrix n n ℂ) (M : Matrix m n ℂ)
    (h : A * M = M * C) (k : ℕ) : A ^ k * M = M * C ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
      ← pow_succ']

theorem exp_intertwine (A : Matrix m m ℂ) (C : Matrix n n ℂ) (M : Matrix m n ℂ)
    (h : A * M = M * C) : NormedSpace.exp A * M = M * NormedSpace.exp C := by
  let _ : NormedRing (Matrix m m ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix m m ℂ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have hA := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have hC := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) C
  have h1 := hA.map (mulRightHom M) (continuous_id.matrix_mul continuous_const)
  have h2 := hC.map (mulLeftHom M) (continuous_const.matrix_mul continuous_id)
  refine h1.unique ?_
  convert h2 using 1
  · funext k
    simp only [Function.comp, mulRightHom, mulLeftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Matrix.smul_mul, Matrix.mul_smul, pow_intertwine A C M h k]
  · rfl

theorem group_invariant (D : Matrix (Fin 15) (Fin 15) ℂ) (B : Matrix (Fin 16) (Fin 15) ℂ)
    (h : AnnC D B = 0) :
    NormedSpace.exp (rowLift D) * B * (NormedSpace.exp D)ᵀ = B := by
  have h' : rowLift D * B = B * (-Dᵀ) := by
    rw [Matrix.mul_neg, eq_neg_iff_add_eq_zero]; exact h
  rw [exp_intertwine _ _ _ h', ← Matrix.transpose_neg, Matrix.exp_transpose, Matrix.mul_assoc,
    ← Matrix.transpose_mul, ← Matrix.exp_add_of_commute D (-D) (Commute.neg_right (Commute.refl D)),
    add_neg_cancel, NormedSpace.exp_zero, Matrix.transpose_one, Matrix.mul_one]

/-- **Group-level invariance on the identity component.** -/
theorem a2_block_group_invariant (fam : Fin 4 → Family) (X : Matrix (Fin 5) (Fin 5) ℂ)
    (hS : InStab X) (f g : Fin 3) :
    NormedSpace.exp (rowLift (L X)) * block fam f g * (NormedSpace.exp (L X))ᵀ =
      block fam f g :=
  group_invariant _ _ (a2_block_annihilated fam X hS f g)

end ToE.HiggsGroupLift
