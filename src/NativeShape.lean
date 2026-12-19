import Mathlib
import NativeLinkCovariance

/-!
# The admitted native primitive has the covariant shape (P17-1)

`NativeLinkCovariance` proved gauge covariance for the shape `M ⊗ incl + Σ Γ ⊗ pad L`. This file
proves that the admitted native primitive has exactly that shape, and so is covariant.

**Source.** The definitions below are copied verbatim, with the namespace adapted, from the
native section-recovery build on the owner's WSL host
(`~/.cache/toe-native-d3-o22-20261102/section-recovery-20261102/execution/`). Files and sha256:
* `gamma`, `padded`, `coefficient`: `native-coefficient-independent-review-20261113/R2NativeCoefficientNorm.lean`
  (`635871f199560ef91a8f87ffbbde9108162517d91fc6edc762b44e16a1d72e34`);
* `flatCoefficient`, `threeFamilies`: `native-coefficient-independent-review-20261113/R2NativeCoefficientBinding.lean`
  (`4794dd56119fc90312ada77907d66c705cfa1c30bd2bf98021165f602a46cd0c`);
* `rowEquiv`, `colEquiv`: `native-coefficient-independent-review-20261113/R2Root1NativeCoefficientApplication.lean`
  (`93d9f29fdeee4319121ed2a1d74f8646410b9b4c36696bfe256c1dc3fdb3cd19`);
* `familyLift` (its `toFun`; the source packages it as an `ℝ`-linear map; every copy of each
  definition in the recovery tree is identical):
  `native-coefficient-norm-build-09/R2Root1FullGeometrySupplier.lean`
  (`5e20dbd7451b2e164d5762c6c1b50f4e58ad5972f2084fc181ea5de6e17a6bed`);
* `tensorJ`, `fullJ`: `native-coefficient-norm-build-23/R2Section8PCWFullBound.lean`
  (`46922434b2dd9a61d2d69f3c6eb27f7b54cdaca16b7692498b659cedc03e7650`);
* `Cotree`, `treeGaugeDifferences`: `root0-nonradial-native-build-01/R2Root0NonradialNative.lean`
  (`7b9d1969599ed56e94505f1dc0997736cebb79425cd6fd97f5a93f6046bf6dc9`);
* the form of `nativePrimitive`: `all-root-radial-R2AllRootNativeRadialApplication-build-03/R2AllRootNativeRadialApplication.lean`
  (`2221a9dfce6bfef38b62ad0db8c7cc1d7e800a5f12d4fe192edee934389c08bd`, the file `ZeroHiggs` cites;
  builds 01 and 02 define it identically), with `Matrix.of sourceSmall`
  and `chartCoframe z root` replaced by arbitrary parameters `M` and `c`, so the result holds for
  every value they take.

**Results.**
* `row_index`, `col_index`: the family reindexing sends row `(i, m)` (`i = 3·spin + family`) to
  family `i mod 3` and coefficient row `(i / 3, m)`; checked in the kernel.
* `fullJ_shape`: `fullJ M` is `M ⊗ incl` after reindexing.
* `familyLift_shape`: `familyLift (flatCoefficient μ A)` is `Γ μ ⊗ pad A` after reindexing, with
  `Γ μ` the spin matrix `γ μ` on the spin index and the identity on the family index.
* `nativePrimitive_covariant`: for any `M`, coframe `c` and link differences `A`, and any `ρ` with
  a left inverse, the primitive intertwines `1 ⊗ (1 ⊕ ρ)` and `1 ⊗ ρ` when the link differences are
  transformed to `ρ A ρ⁻¹`.
* `tree_transform`: for unitary `ρ`, transforming every link `L ↦ ρ L ρᴴ` transforms every tree
  gauge difference the same way, conjugate-transposed entries included.
* `admitted_covariant`: so the admitted primitive, at every root, coframe and cotree of links, is
  covariant under every unitary `ρ` on the fifteen matter states with the links transformed.

Scope. Covariance is under the gauge actions as stated; which subgroup is physical is decided by
the Higgs term (`ZeroHiggs`). The copied definitions are checked against their source hashes, not
imported, since the native build is a separate project.
-/

namespace ToE.NativeShape

open Matrix Kronecker ToE.NativeLinkCovariance
open scoped BigOperators

noncomputable section

/-! ## Verbatim definitions -/

def gamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := ![
  ![![0,0,0,-Complex.I], ![0,0,-Complex.I,0], ![0,Complex.I,0,0], ![Complex.I,0,0,0]],
  ![![0,0,0,-1], ![0,0,1,0], ![0,1,0,0], ![-1,0,0,0]],
  ![![0,0,-Complex.I,0], ![0,0,0,Complex.I], ![Complex.I,0,0,0], ![0,-Complex.I,0,0]],
  ![![0,0,1,0], ![0,0,0,1], ![1,0,0,0], ![0,1,0,0]]]

def padded (A : Matrix (Fin 15) (Fin 15) ℂ) : Matrix (Fin 16) (Fin 15) ℂ :=
  Fin.cases (fun _ => 0) A

def coefficient (mu : Fin 4) (A : Matrix (Fin 15) (Fin 15) ℂ) :
    Matrix (Fin 4 × Fin 16) (Fin 4 × Fin 15) ℂ :=
  fun i j => gamma mu i.1 j.1 * padded A i.2 j.2

def flatCoefficient (mu : Fin 4) (A : Matrix (Fin 15) (Fin 15) ℂ) :
    Matrix (Fin 64) (Fin 60) ℂ :=
  fun i j => coefficient mu A (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)

def threeFamilies {m n : Type*} (M : Matrix m n ℂ) :
    Matrix (Fin 3 × m) (Fin 3 × n) ℂ :=
  fun i j => if i.1 = j.1 then M i.2 j.2 else 0

def rowEquiv : Fin 3 × Fin 64 ≃ Fin 192 where
  toFun x := ⟨(x.2.val / 16)*48+x.1.val*16+x.2.val%16, by have := x.1.isLt; have := x.2.isLt; omega⟩
  invFun x := (⟨(x.val / 16)%3, by omega⟩, ⟨(x.val / 48)*16+x.val%16, by have := x.isLt; omega⟩)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def colEquiv : Fin 3 × Fin 60 ≃ Fin 180 where
  toFun x := ⟨(x.2.val / 15)*45+x.1.val*15+x.2.val%15, by have := x.1.isLt; have := x.2.isLt; omega⟩
  invFun x := (⟨(x.val / 15)%3, by omega⟩, ⟨(x.val / 45)*15+x.val%15, by have := x.isLt; omega⟩)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def familyLift (M : Matrix (Fin 64) (Fin 60) ℂ) : Matrix (Fin 192) (Fin 180) ℂ :=
  (threeFamilies M).submatrix rowEquiv.symm colEquiv.symm

def tensorJ (M : Matrix (Fin 12) (Fin 12) ℂ) :
    Matrix (Fin 12 × Fin 16) (Fin 12 × Fin 15) ℂ :=
 fun i j => if i.2=j.2.succ then M i.1 j.1 else 0

def fullJ (M : Matrix (Fin 12) (Fin 12) ℂ) : Matrix (Fin 192) (Fin 180) ℂ :=
 (tensorJ M).submatrix (finProdFinEquiv : Fin 12 × Fin 16 ≃ Fin 192).symm
   (finProdFinEquiv : Fin 12 × Fin 15 ≃ Fin 180).symm

abbrev LinkDifference := Matrix (Fin 15) (Fin 15) ℂ
abbrev Cotree := Fin 6 → LinkDifference

def treeGaugeDifferences (links : Cotree) : Fin 5 → Fin 5 → LinkDifference := ![
 fun _ => 0,
 ![0,0,links 0,links 1,links 2],
 ![0,(links 0).conjTranspose,0,links 3,links 4],
 ![0,(links 1).conjTranspose,(links 3).conjTranspose,0,links 5],
 ![0,(links 2).conjTranspose,(links 4).conjTranspose,(links 5).conjTranspose,0]]

/-- The admitted primitive's form, with the PCW matrix `M` and the coframe `c` as parameters. -/
def nativePrimitive (M : Matrix (Fin 12) (Fin 12) ℂ) (root : Fin 5)
    (c : Fin 4 → Fin 4 → ℝ) (links : Cotree) : Matrix (Fin 192) (Fin 180) ℂ :=
 fullJ M +
   (∑ q : Fin 4, ∑ mu : Fin 4, c q mu •
     familyLift (flatCoefficient mu (treeGaugeDifferences links root (root.succAbove q))))

/-! ## Index bookkeeping -/

/-- Rows: `(i, r)` with `r = none` the singlet row, `some m` the matter row `m`. -/
def eR : Fin 12 × Option (Fin 15) ≃ Fin 192 :=
  (Equiv.prodCongr (Equiv.refl _) (finSuccEquiv 15).symm).trans finProdFinEquiv

def eC : Fin 12 × Fin 15 ≃ Fin 180 := finProdFinEquiv

/-- The family index of a spin-family label `a = 3·spin + family`. -/
def fam (a : Fin 12) : Fin 3 := ⟨a.val % 3, by omega⟩
/-- The spin index of a spin-family label. -/
def spin (a : Fin 12) : Fin 4 := ⟨a.val / 3, by omega⟩

theorem row_index : ∀ (a : Fin 12) (m : Fin 16),
    rowEquiv.symm (finProdFinEquiv (a, m)) = (fam a, finProdFinEquiv (spin a, m)) := by
  decide +kernel

theorem col_index : ∀ (a : Fin 12) (n : Fin 15),
    colEquiv.symm (finProdFinEquiv (a, n)) = (fam a, finProdFinEquiv (spin a, n)) := by
  decide +kernel

theorem eR_apply (a : Fin 12) (r : Option (Fin 15)) :
    eR (a, r) = finProdFinEquiv (a, (finSuccEquiv 15).symm r) := rfl

theorem padded_eq (A : Matrix (Fin 15) (Fin 15) ℂ) (r : Option (Fin 15)) (n : Fin 15) :
    padded A ((finSuccEquiv 15).symm r) n = pad A r n := by
  rcases r with _ | k
  · rfl
  · rfl

/-! ## The shape -/

theorem fullJ_shape (M : Matrix (Fin 12) (Fin 12) ℂ) :
    fullJ M = (kronecker M incl).submatrix eR.symm eC.symm := by
  ext i j
  obtain ⟨⟨a, r⟩, rfl⟩ := eR.surjective i
  obtain ⟨⟨b, n⟩, rfl⟩ := eC.surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, kronecker, kroneckerMap_apply]
  rw [fullJ, Matrix.submatrix_apply, eR_apply, eC, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, tensorJ]
  rcases r with _ | k
  · have := Fin.succ_ne_zero n
    simp [incl, pad, Ne.symm this]
  · simp [incl, pad, Matrix.one_apply, Fin.succ_inj]

/-- The spin-family coefficient: `γ μ` on the spin index, identity on the family index. -/
def Gam (mu : Fin 4) : Matrix (Fin 12) (Fin 12) ℂ := fun i j =>
  if fam i = fam j then gamma mu (spin i) (spin j) else 0

theorem familyLift_shape (mu : Fin 4) (A : Matrix (Fin 15) (Fin 15) ℂ) :
    familyLift (flatCoefficient mu A) = (kronecker (Gam mu) (pad A)).submatrix eR.symm eC.symm := by
  ext i j
  obtain ⟨⟨a, r⟩, rfl⟩ := eR.surjective i
  obtain ⟨⟨b, n⟩, rfl⟩ := eC.surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, kronecker, kroneckerMap_apply]
  rw [familyLift, Matrix.submatrix_apply, eR_apply, eC, row_index, col_index, threeFamilies]
  simp only [flatCoefficient, coefficient, Equiv.symm_apply_apply, Gam]
  rw [padded_eq]
  split_ifs <;> simp

/-! ## Covariance -/

/-- The gauge action on rows, `1 ⊗ (1 ⊕ ρ)`, and on columns, `1 ⊗ ρ`, in the flat indices. -/
def Grow (ρ : Matrix (Fin 15) (Fin 15) ℂ) : Matrix (Fin 192) (Fin 192) ℂ :=
  (kronecker (1 : Matrix (Fin 12) (Fin 12) ℂ) (rowAct ρ)).submatrix eR.symm eR.symm

def Gcol (ρ : Matrix (Fin 15) (Fin 15) ℂ) : Matrix (Fin 180) (Fin 180) ℂ :=
  (kronecker (1 : Matrix (Fin 12) (Fin 12) ℂ) ρ).submatrix eC.symm eC.symm

theorem cov_transport {X Y : Matrix (Fin 12 × Option (Fin 15)) (Fin 12 × Fin 15) ℂ}
    {ρ : Matrix (Fin 15) (Fin 15) ℂ}
    (h : kronecker (1 : Matrix (Fin 12) (Fin 12) ℂ) (rowAct ρ) * X =
      Y * kronecker (1 : Matrix (Fin 12) (Fin 12) ℂ) ρ) :
    Grow ρ * X.submatrix eR.symm eC.symm = Y.submatrix eR.symm eC.symm * Gcol ρ := by
  rw [Grow, Gcol, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

/-- **The native primitive is covariant, with the link differences transformed.** -/
theorem nativePrimitive_covariant (M : Matrix (Fin 12) (Fin 12) ℂ) (root : Fin 5)
    (c : Fin 4 → Fin 4 → ℝ) (links links' : Cotree) {ρ ρi : Matrix (Fin 15) (Fin 15) ℂ}
    (h : ρi * ρ = 1)
    (hl : ∀ q, treeGaugeDifferences links' root q = ρ * treeGaugeDifferences links root q * ρi) :
    Grow ρ * nativePrimitive M root c links = nativePrimitive M root c links' * Gcol ρ := by
  simp only [nativePrimitive, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  · rw [fullJ_shape]
    exact cov_transport (pcw_covariant M ρ)
  · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun mu _ => ?_
    congr 1
    rw [hl, familyLift_shape, familyLift_shape]
    exact cov_transport (link_covariant (Gam mu) h _)

/-- **Unitary link transformations transform every tree gauge difference.** -/
theorem tree_transform (links : Cotree) (ρ : Matrix (Fin 15) (Fin 15) ℂ) (r q : Fin 5) :
    treeGaugeDifferences (fun k => ρ * links k * ρᴴ) r q = ρ * treeGaugeDifferences links r q * ρᴴ := by
  fin_cases r <;> fin_cases q <;>
    simp [treeGaugeDifferences, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]

/-- **The admitted primitive is covariant under every unitary `ρ`, links transformed.** -/
theorem admitted_covariant (M : Matrix (Fin 12) (Fin 12) ℂ) (root : Fin 5)
    (c : Fin 4 → Fin 4 → ℝ) (links : Cotree) {ρ : Matrix (Fin 15) (Fin 15) ℂ}
    (hu : ρᴴ * ρ = 1) :
    Grow ρ * nativePrimitive M root c links =
      nativePrimitive M root c (fun k => ρ * links k * ρᴴ) * Gcol ρ :=
  nativePrimitive_covariant M root c links _ hu fun q => tree_transform links ρ root q

end

end ToE.NativeShape
