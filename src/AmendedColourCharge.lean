import HiggsGroupLift
import AmendedCovariance
import NativeShape

/-!
# Covariance of the full A2-amended source under colour × charge

P17-1 bounded repair (19 Dec 2026), closing the loop opened by `AmendedCovariance`.

For every `X` in `{A ⊕ 0 ⊕ (-tr A) : A ∈ gl(3)}` with `Xᴴ = -X` (colour `su(3)` plus the
charge direction, real form), let `ρ = exp (L X)` act on the fifteen states. Then:

* `rho_unitary`: `ρᴴ * ρ = 1` and `ρ * ρᴴ = 1`.
* `rowAct_block_inv`: `rowAct ρ * B * ρᵀ = B` for every family block `B` of the A2 table, with
  the singlet row on `none` (from `HiggsStabiliser` by exponentiation; `rowAct_block` is the
  intertwining form).
* `higgs_invariant`: `Grow ρ * amendedHiggsFull fam * (Gcol ρ)ᵀ = amendedHiggsFull fam` on the
  flattened 192 × 180 carrier, with the spin factor.
* `amended_colour_charge_covariant`: with the native primitive and its links transformed as
  `ρ * links k * ρᴴ`, the full realified A2-amended source is covariant:
  `rlin (Grow ρ) * S(links) * (rlin (Gcol ρ))ᵀ = S(ρ links ρᴴ)`.

Premises: D1 for A2 (A2 is not admitted); the wedge reading of the fifteen states as the physical
representation. Scope: the identity component reached by `exp` of the real form; the other
components of the stabiliser group (such as `-I₅`) are not treated.
-/

noncomputable section

open Matrix Kronecker

namespace ToE.AmendedColourCharge

open ToE.HiggsStabiliser ToE.HiggsGroupLift ToE.A2Assembly ToE.NativeLinkCovariance

/-! ## Unitarity -/

theorem dE_transpose : ∀ a b : Fin 5, (dE a b)ᵀ = dE b a := by decide

theorem L_conjTranspose (X : Matrix (Fin 5) (Fin 5) ℂ) : (L X)ᴴ = L Xᴴ := by
  simp only [L, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have h : (cz (dE a b))ᴴ = cz (dE b a) := by
    rw [← dE_transpose]; ext i j; simp [cz, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [h, Matrix.conjTranspose_apply]

theorem rho_unitary (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : Xᴴ = -X) :
    (NormedSpace.exp (L X))ᴴ * NormedSpace.exp (L X) = 1 ∧
      NormedSpace.exp (L X) * (NormedSpace.exp (L X))ᴴ = 1 := by
  have hL : (L X)ᴴ = -L X := by
    rw [L_conjTranspose, hX]; simp [L, Finset.sum_neg_distrib, neg_smul]
  rw [← Matrix.exp_conjTranspose, hL]
  constructor
  · rw [← Matrix.exp_add_of_commute (-L X) (L X) (Commute.neg_left (Commute.refl (L X))),
      neg_add_cancel, NormedSpace.exp_zero]
  · rw [← Matrix.exp_add_of_commute (L X) (-L X) (Commute.neg_right (Commute.refl (L X))),
      add_neg_cancel, NormedSpace.exp_zero]

/-! ## The singlet row on `none` -/

/-- A family block with its sixteen rows read as `Option (Fin 15)`. -/
def blockO (B : Matrix (Fin 16) (Fin 15) ℂ) : Matrix (Option (Fin 15)) (Fin 15) ℂ :=
  fun r c => B ((finSuccEquiv 15).symm r) c

theorem rowAct_block (D : Matrix (Fin 15) (Fin 15) ℂ) (B : Matrix (Fin 16) (Fin 15) ℂ)
    (h : AnnC D B = 0) :
    rowAct (NormedSpace.exp D) * blockO B = blockO B * (NormedSpace.exp (-D))ᵀ := by
  -- matter rows
  let Bs : Matrix (Fin 15) (Fin 15) ℂ := fun i c => B i.succ c
  let b0 : Matrix (Fin 1) (Fin 15) ℂ := fun _ c => B 0 c
  have hs : D * Bs = Bs * (-D)ᵀ := by
    ext i c
    have := congrFun (congrFun h i.succ) c
    simp only [AnnC, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply,
      Matrix.transpose_apply] at this
    rw [Fin.sum_univ_succ] at this
    simp [rowLift] at this
    show ∑ j, D i j * B j.succ c = ∑ j, B i.succ j * (-D) c j
    simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
    linear_combination this
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℂ) * b0 = b0 * (-D)ᵀ := by
    ext i c
    have := congrFun (congrFun h 0) c
    simp only [AnnC, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply,
      Matrix.transpose_apply] at this
    simp [rowLift] at this
    rw [Matrix.zero_mul]
    show (0 : ℂ) = ∑ j, B 0 j * (-D) c j
    simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, this, neg_zero]
  have es := exp_intertwine _ _ _ hs
  have e0 := exp_intertwine _ _ _ h0
  rw [NormedSpace.exp_zero, Matrix.one_mul, Matrix.exp_transpose] at e0
  rw [Matrix.exp_transpose] at es
  ext r c
  rcases r with _ | i
  · have := congrFun (congrFun e0 0) c
    simp only [Matrix.mul_apply, Fintype.sum_option, rowAct, blockO, b0] at this ⊢
    simp only [finSuccEquiv_symm_none, finSuccEquiv_symm_some, zero_mul, Finset.sum_const_zero,
      add_zero, one_mul]
    exact this
  · have := congrFun (congrFun es i) c
    simp only [Matrix.mul_apply, Fintype.sum_option, rowAct, blockO, Bs] at this ⊢
    simp only [finSuccEquiv_symm_none, finSuccEquiv_symm_some, zero_mul, zero_add]
    exact this

theorem rowAct_block_inv (X : Matrix (Fin 5) (Fin 5) ℂ) (hS : InStab X)
    (fam : Fin 4 → Family) (f g : Fin 3) :
    rowAct (NormedSpace.exp (L X)) * blockO (block fam f g) * (NormedSpace.exp (L X))ᵀ =
      blockO (block fam f g) := by
  rw [rowAct_block _ _ (a2_block_annihilated fam X hS f g), Matrix.mul_assoc,
    ← Matrix.transpose_mul,
    ← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl (L X))), add_neg_cancel,
    NormedSpace.exp_zero, Matrix.transpose_one, Matrix.mul_one]

/-! ## The flattened carrier -/

/-! ## Kronecker bookkeeping -/

theorem kron_one_mul {m k : Type*} [Fintype m] [DecidableEq m] (R : Matrix m m ℂ)
    (Y : Matrix (Fin 12 × m) k ℂ) (a : Fin 12) (r : m) (y : k) :
    (kronecker (1 : Matrix (Fin 12) (Fin 12) ℂ) R * Y) (a, r) y = ∑ r2, R r r2 * Y (a, r2) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [kronecker, kroneckerMap_apply, Matrix.one_apply]
  · intro b _ hb; simp [kronecker, kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
  · simp

theorem mul_kron_one_T {n k : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ)
    (Y : Matrix k (Fin 12 × n) ℂ) (x : k) (a : Fin 12) (c : n) :
    (Y * (kronecker (1 : Matrix (Fin 12) (Fin 12) ℂ) ρ)ᵀ) x (a, c) = ∑ c1, Y x (a, c1) * ρ c c1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [kronecker, kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply]
  · intro b _ hb; simp [kronecker, kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply, hb,
      Ne.symm hb]
  · simp


theorem row_bind : ∀ (a : Fin 12) (r : Option (Fin 15)),
    ToE.A2RealSource.rowEquiv.symm (ToE.NativeShape.eR (a, r)) =
      (ToE.NativeShape.spin a, ToE.NativeShape.fam a, (finSuccEquiv 15).symm r) := by
  decide +kernel

theorem col_bind : ∀ (a : Fin 12) (c : Fin 15),
    ToE.A2RealSource.colEquiv.symm (ToE.NativeShape.eC (a, c)) =
      (ToE.NativeShape.spin a, ToE.NativeShape.fam a, c) := by
  decide +kernel

/-- The amended Higgs coefficient in the `eR`/`eC` coordinates. -/
def hk (fam : Fin 4 → Family) : Matrix (Fin 12 × Option (Fin 15)) (Fin 12 × Fin 15) ℂ :=
  fun x y => ToE.A2RealSource.spinAntisym (ToE.NativeShape.spin x.1) (ToE.NativeShape.spin y.1) *
    blockO (block fam (ToE.NativeShape.fam x.1) (ToE.NativeShape.fam y.1)) x.2 y.2

theorem higgs_eq (fam : Fin 4 → Family) :
    ToE.A2RealSource.amendedHiggsFull fam =
      (hk fam).submatrix ToE.NativeShape.eR.symm ToE.NativeShape.eC.symm := by
  ext i j
  obtain ⟨⟨a, r⟩, rfl⟩ := ToE.NativeShape.eR.surjective i
  obtain ⟨⟨a', c⟩, rfl⟩ := ToE.NativeShape.eC.surjective j
  simp only [ToE.A2RealSource.amendedHiggsFull, ToE.A2RealSource.flatten, row_bind, col_bind,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, hk, blockO, block,
    ToE.A2RealSource.amendedHiggsTyped, ToE.A2RealSource.a2MatterTable]

theorem kron_hk (fam : Fin 4 → Family) (R : Matrix (Option (Fin 15)) (Option (Fin 15)) ℂ)
    (ρ : Matrix (Fin 15) (Fin 15) ℂ)
    (hb : ∀ f g, R * blockO (block fam f g) * ρᵀ = blockO (block fam f g)) :
    kronecker (1 : Matrix (Fin 12) (Fin 12) ℂ) R * hk fam *
      (kronecker (1 : Matrix (Fin 12) (Fin 12) ℂ) ρ)ᵀ = hk fam := by
  ext ⟨a, r⟩ ⟨a', c⟩
  have key := congrFun (congrFun (hb (ToE.NativeShape.fam a) (ToE.NativeShape.fam a')) r) c
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at key
  rw [mul_kron_one_T]
  simp only [kron_one_mul, hk]
  calc ∑ c1, (∑ r2, R r r2 *
          (ToE.A2RealSource.spinAntisym (ToE.NativeShape.spin a) (ToE.NativeShape.spin a') *
            blockO (block fam (ToE.NativeShape.fam a) (ToE.NativeShape.fam a')) r2 c1)) * ρ c c1
      = ToE.A2RealSource.spinAntisym (ToE.NativeShape.spin a) (ToE.NativeShape.spin a') *
          ∑ c1, (∑ r2, R r r2 *
            blockO (block fam (ToE.NativeShape.fam a) (ToE.NativeShape.fam a')) r2 c1) * ρ c c1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c1 _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r2 _ => ?_
        ring
    _ = _ := by rw [key]

theorem higgs_invariant (fam : Fin 4 → Family) (X : Matrix (Fin 5) (Fin 5) ℂ) (hS : InStab X) :
    ToE.NativeShape.Grow (NormedSpace.exp (L X)) * ToE.A2RealSource.amendedHiggsFull fam *
      (ToE.NativeShape.Gcol (NormedSpace.exp (L X)))ᵀ = ToE.A2RealSource.amendedHiggsFull fam := by
  rw [higgs_eq, ToE.NativeShape.Grow, ToE.NativeShape.Gcol, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    kron_hk fam _ _ (rowAct_block_inv X hS fam)]

/-! ## The full amended source -/

/-- **Covariance of the full A2-amended real source under colour × charge** (identity
component, real form), with the native primitive and its links transformed. -/
theorem amended_colour_charge_covariant (fam : Fin 4 → Family) (X : Matrix (Fin 5) (Fin 5) ℂ)
    (hS : InStab X) (hX : Xᴴ = -X) (M : Matrix (Fin 12) (Fin 12) ℂ) (root : Fin 5)
    (c : Fin 4 → Fin 4 → ℝ) (links : ToE.NativeShape.Cotree) (r : ℝ) :
    let ρ := NormedSpace.exp (L X)
    ToE.AmendedCovariance.rlin (ToE.NativeShape.Grow ρ) *
        ToE.A2RealSource.amendedRealSource fam (ToE.NativeShape.nativePrimitive M root c links) r *
        (ToE.AmendedCovariance.rlin (ToE.NativeShape.Gcol ρ))ᵀ =
      ToE.A2RealSource.amendedRealSource fam
        (ToE.NativeShape.nativePrimitive M root c (fun k => ρ * links k * ρᴴ)) r := by
  intro ρ
  obtain ⟨hu, hu'⟩ := rho_unitary X hX
  apply ToE.AmendedCovariance.amended_cov
  · rw [ToE.NativeShape.admitted_covariant M root c links hu, Matrix.mul_assoc]
    have hkt : (kronecker (1 : Matrix (Fin 12) (Fin 12) ℂ) ρ)ᴴ = kronecker 1 ρᴴ := by
      ext ⟨a, x⟩ ⟨a', y⟩
      simp only [Matrix.conjTranspose_apply, kronecker, kroneckerMap_apply, Matrix.one_apply,
        star_mul', eq_comm (a := a)]
      split_ifs <;> simp
    have hkk : kronecker (1 : Matrix (Fin 12) (Fin 12) ℂ) ρ * kronecker 1 ρᴴ = 1 := by
      ext ⟨a, x⟩ ⟨a', y⟩
      rw [kron_one_mul]
      have := congrFun (congrFun hu' x) y
      simp only [Matrix.mul_apply] at this
      by_cases h : a = a'
      · subst h
        simpa [kronecker, kroneckerMap_apply, Matrix.one_apply] using this
      · simp [kronecker, kroneckerMap_apply, Matrix.one_apply, h]
    have : ToE.NativeShape.Gcol ρ * (ToE.NativeShape.Gcol ρ)ᴴ = 1 := by
      rw [ToE.NativeShape.Gcol, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hkt,
        hkk, Matrix.submatrix_one_equiv]
    rw [this, Matrix.mul_one]
  · exact higgs_invariant fam X hS

end ToE.AmendedColourCharge
