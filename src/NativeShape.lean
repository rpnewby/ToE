import Mathlib
import NativeLinkCovariance

/-!
# The admitted native primitive has the covariant shape (P17-1)

`NativeLinkCovariance` proved gauge covariance for the shape `M ⊗ incl + Σ Γ ⊗ pad L`. This file
proves that the admitted native primitive has exactly that shape, and so is covariant.

**Source.** The definitions below are copied verbatim, with the namespace adapted, from the
native section-recovery build on the owner's WSL host
(`~/.cache/toe-native-d3-o22-20261102/section-recovery-20261102/execution/`):
`gamma`, `padded`, `coefficient` from `R2NativeCoefficientNorm.lean` (sha256 `635871f199560ef9…`);
`flatCoefficient` from `R2NativeCoefficientBinding.lean` (`4794dd56119fc903…`); `threeFamilies`
from `native-coefficient-norm-build-03/R2NativeCoefficientBinding.lean`; `rowEquiv`, `colEquiv`
from `R2Root1NativeCoefficientApplication.lean` (`93d9f29fdeee4319…`); `familyLift` (its
`toFun`) from `R2Root1FullGeometrySupplier.lean` (`c1269b42378e4928…`); `tensorJ`, `fullJ` from
`R2Section8PCWFullBound.lean` (`acac837acae599c6…`); `treeGaugeDifferences` and `Cotree` from
`R2Root0NonradialNative.lean` (`7b9d1969599ed56e…`); and the form of `nativePrimitive` from
`R2AllRootNativeRadialApplication.lean` (`2221a9dfce6bfef3…`), with `Matrix.of sourceSmall` and
`chartCoframe z root` left as arbitrary parameters `M` and `c`.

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

theorem row_index : ∀ (a : Fin 12) (m : Fin 16),
    rowEquiv.symm (finProdFinEquiv (a, m)) =
      (⟨a.val % 3, by omega⟩, finProdFinEquiv (⟨a.val / 3, by omega⟩, m)) := by
  decide +kernel

theorem col_index : ∀ (a : Fin 12) (n : Fin 15),
    colEquiv.symm (finProdFinEquiv (a, n)) =
      (⟨a.val % 3, by omega⟩, finProdFinEquiv (⟨a.val / 3, by omega⟩, n)) := by
  decide +kernel

theorem eR_apply (a : Fin 12) (r : Option (Fin 15)) :
    eR (a, r) = finProdFinEquiv (a, (finSuccEquiv 15).symm r) := rfl

theorem padded_eq (A : Matrix (Fin 15) (Fin 15) ℂ) (r : Option (Fin 15)) (n : Fin 15) :
    padded A ((finSuccEquiv 15).symm r) n = pad A r n := by
  rcases r with _ | k
  · simp [padded, pad]
  · simp [padded, pad]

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
  · simp [incl, pad]
  · simp only [incl, pad, Option.elim, Fin.succ_inj]
    simp [Matrix.one_apply, Fin.succ_inj]

/-- The spin-family coefficient: `γ μ` on the spin index, identity on the family index. -/
def Gam (mu : Fin 4) : Matrix (Fin 12) (Fin 12) ℂ := fun i j =>
  if i.val % 3 = j.val % 3 then gamma mu ⟨i.val / 3, by omega⟩ ⟨j.val / 3, by omega⟩ else 0

theorem familyLift_shape (mu : Fin 4) (A : Matrix (Fin 15) (Fin 15) ℂ) :
    familyLift (flatCoefficient mu A) = (kronecker (Gam mu) (pad A)).submatrix eR.symm eC.symm := by
  ext i j
  obtain ⟨⟨a, r⟩, rfl⟩ := eR.surjective i
  obtain ⟨⟨b, n⟩, rfl⟩ := eC.surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, kronecker, kroneckerMap_apply]
  rw [familyLift, Matrix.submatrix_apply, eR_apply, eC, row_index, col_index, threeFamilies]
  simp only [flatCoefficient, coefficient, Equiv.symm_apply_apply, Gam, Fin.mk.injEq]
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
  · rw [fullJ_shape, fullJ_shape]
    exact cov_transport (pcw_covariant M ρ)
  · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun mu _ => ?_
    congr 1
    rw [familyLift_shape, familyLift_shape, hl]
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

end ToE.NativeShape
