import Mathlib

/-!
# A Fermi-compatible family lift for the P17 Higgs table (P17-1)

The corrected P17 Step 8 source (`Step8CorrectedRealSource`, D24) makes the 45 × 45 matter block
of the Higgs table symmetric by averaging it with its transpose, as Fermi statistics require with
the antisymmetric spin factor. The admitted table puts the same family coefficient `Y` in both
orientations of each matter pair, with Hodge signs `s` and `s'`. This file proves, for any finite
family index and any complex coefficients:

* `transpose_of_hermitian`, `pair_projection`: for Hermitian `Y` the averaged pair is
  `(s Y + s' conj Y) / 2`. With equal signs this is the real part of `Y`, with opposite signs its
  imaginary part times `i`.
* `real_gram`, `no_real_lift`: a real coefficient has a real Gram matrix, so no real coefficient
  recovers a Gram matrix with a nonzero imaginary part.
* `repaired_symmetric`: if the reverse orientation carries `s s' Aᵀ` instead of `Y`, the pair is
  exactly symmetric (a fixed point of the averaging) for any `A` and signs `± 1`.
* `reverse_gram`, `reverse_gram_hermitian`, `reverse_gram_symmetric`: the reverse orientation
  then carries the Gram matrix `conj (A Aᴴ)`; for Hermitian `A` this is `conj H` with
  `H = Aᴴ A`, and for symmetric `A` it is `H` itself.
* `takagi_exists`: every positive semidefinite `H` has a symmetric `A` with `Aᴴ A = H`
  (one option for the up sector; keeping the principal root on the weak-doublet orientation
  is another).

Classification: the diagnosis and the repair as general matrix algebra. The numerical replay on
the admitted source, the covariance checks and the CKM invariant are in
`WORK/p17-1-fermi-lift-20261219` (not formalised here).
-/

namespace ToE.FermiFamilyLift

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise complex conjugate. -/
def conjM (A : Matrix n n ℂ) : Matrix n n ℂ := A.map (starRingEnd ℂ)

theorem conjM_mul (A B : Matrix n n ℂ) : conjM (A * B) = conjM A * conjM B :=
  Matrix.map_mul

theorem conjM_conjTranspose (A : Matrix n n ℂ) : conjM Aᴴ = Aᵀ := by
  ext i j; simp [conjM, conjTranspose_apply]

theorem conjTranspose_eq (A : Matrix n n ℂ) : Aᴴ = (conjM A)ᵀ := by
  ext i j; simp [conjM, conjTranspose_apply]

theorem transpose_of_hermitian {Y : Matrix n n ℂ} (hY : Y.IsHermitian) : Yᵀ = conjM Y := by
  ext i j
  have := congrFun (congrFun hY j) i
  simp only [conjTranspose_apply] at this
  simp [conjM, ← this]

/-- **The D24 average of a pair that carries the same Hermitian coefficient both ways.** -/
theorem pair_projection {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (s s' : ℂ) :
    s • Y + (s' • Y)ᵀ = s • Y + s' • conjM Y := by
  rw [transpose_smul, transpose_of_hermitian hY]

theorem real_gram {A : Matrix n n ℂ} (hA : conjM A = A) : conjM (Aᴴ * A) = Aᴴ * A := by
  rw [conjM_mul, conjM_conjTranspose, hA, conjTranspose_eq, hA]

/-- **No real lift recovers a Gram matrix with an imaginary part.** -/
theorem no_real_lift {H : Matrix n n ℂ} (hH : conjM H ≠ H) :
    ¬ ∃ A : Matrix n n ℂ, conjM A = A ∧ Aᴴ * A = H := by
  rintro ⟨A, hA, rfl⟩
  exact hH (real_gram hA)

/-- **The repaired pair is exactly symmetric.** -/
theorem repaired_symmetric (A : Matrix n n ℂ) {s s' : ℂ} (hs' : s' * s' = 1) :
    s' • ((s * s') • Aᵀ) = (s • A)ᵀ := by
  rw [smul_smul, transpose_smul]
  congr 1
  calc s' * (s * s') = s * (s' * s') := by ring
    _ = s := by rw [hs', mul_one]

theorem reverse_gram (A : Matrix n n ℂ) {c : ℂ} (hc : star c * c = 1) :
    (c • Aᵀ)ᴴ * (c • Aᵀ) = conjM (A * Aᴴ) := by
  rw [conjTranspose_smul, smul_mul_smul_comm, hc, one_smul, conjM_mul, conjM_conjTranspose,
    show Aᵀᴴ = conjM A by ext i j; simp [conjM, conjTranspose_apply]]

theorem reverse_gram_hermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℂ}
    (hc : star c * c = 1) : (c • Aᵀ)ᴴ * (c • Aᵀ) = conjM (Aᴴ * A) := by
  rw [reverse_gram A hc, hA.eq]

theorem reverse_gram_symmetric {A : Matrix n n ℂ} (hA : Aᵀ = A) {c : ℂ}
    (hc : star c * c = 1) : (c • Aᵀ)ᴴ * (c • Aᵀ) = Aᴴ * A := by
  have h : (conjM A)ᵀ = conjM A := by
    rw [show (conjM A)ᵀ = conjM Aᵀ by ext i j; simp [conjM], hA]
  rw [reverse_gram A hc, conjM_mul, conjM_conjTranspose, hA, conjTranspose_eq, h]

theorem conjM_star_unitary {U : Matrix n n ℂ} (hU : star U * U = 1) : Uᵀ * conjM U = 1 := by
  have h := congrArg conjM hU
  rw [conjM_mul, star_eq_conjTranspose, conjM_conjTranspose] at h
  rw [h]
  ext i j; simp [conjM, one_apply]

/-- **A symmetric lift of every positive semidefinite Gram matrix** (Takagi form). -/
theorem takagi_exists {H : Matrix n n ℂ} (hH : H.PosSemidef) :
    ∃ A : Matrix n n ℂ, Aᵀ = A ∧ Aᴴ * A = H := by
  classical
  set U : Matrix n n ℂ := (hH.1.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hUmem : U ∈ unitary (Matrix n n ℂ) := (hH.1.eigenvectorUnitary).2
  have hsU : star U * U = 1 := Unitary.star_mul_self_of_mem hUmem
  set d : Matrix n n ℂ := diagonal fun i => ((Real.sqrt (hH.1.eigenvalues i) : ℝ) : ℂ) with hd
  have hdT : dᵀ = d := diagonal_transpose _
  have hdH : dᴴ = d := by
    rw [hd, diagonal_conjTranspose]; congr 1; ext i; simp
  have hdd : d * d = diagonal (RCLike.ofReal ∘ hH.1.eigenvalues) := by
    rw [hd, diagonal_mul_diagonal]; congr 1; ext i
    simp only [Function.comp_apply]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hH.eigenvalues_nonneg i)]; rfl
  have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.1.eigenvalues) * star U := by
    have := hH.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  refine ⟨conjM U * d * star U, ?_, ?_⟩
  · rw [transpose_mul, transpose_mul, hdT, star_eq_conjTranspose, conjTranspose_eq,
      transpose_transpose, mul_assoc]
  · have hstarU : (conjM U)ᴴ = Uᵀ := by
      rw [conjTranspose_eq]; ext i j; simp [conjM]
    rw [hspec, conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose,
      conjTranspose_conjTranspose, hdH, hstarU, ← star_eq_conjTranspose]
    have key : Uᵀ * conjM U = 1 := conjM_star_unitary hsU
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ (conjM U), key, Matrix.one_mul, ← Matrix.mul_assoc d d, hdd]

end ToE.FermiFamilyLift
