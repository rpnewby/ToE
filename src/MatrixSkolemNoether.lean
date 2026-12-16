import Mathlib
import MonomialNormaliser

/-!
# Every automorphism of a matrix algebra is inner (G05)

`MonomialNormaliser` characterised the inner automorphisms of a matrix algebra that preserve
the observables (the diagonal matrices), and named Skolem–Noether, absent from this Mathlib, as
the step to all automorphisms. This file proves that step for matrix algebras over a field,
by matrix units.

* `unit_mul`: the images `f i j = φ (single i j 1)` of the matrix units multiply as matrix units.
* `aut_intertwines`: for a nonzero vector `v` in the image of `f i₀ i₀`, the matrix `P` whose
  column `j` is `f j i₀ v` satisfies `φ A * P = P * A` for every `A`.
* `intertwiner_isUnit`: that `P` is invertible.
* `skolem_noether`: every `K`-algebra automorphism of `Matrix n n K` is conjugation by an
  invertible matrix.
* `aut_preserving_diag`: every automorphism that maps the diagonal matrices into themselves acts
  on them as a state permutation, `diagonal d ↦ diagonal (d ∘ σ⁻¹)`.

Classification for G05: exact characterisation. With `ObservableAutomorphism` and
`MonomialNormaliser`: the symmetries of the full operator algebra that preserve the record
observables act on the record only by permuting states.
-/

namespace ToE.MatrixSkolemNoether

open Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- The images of the matrix units. -/
def f (φ : Matrix n n K ≃ₐ[K] Matrix n n K) (i j : n) : Matrix n n K := φ (single i j 1)

/-- **The images multiply as matrix units.** -/
theorem unit_mul (φ : Matrix n n K ≃ₐ[K] Matrix n n K) (i j k l : n) :
    f φ i j * f φ k l = if j = k then f φ i l else 0 := by
  unfold f
  rw [← map_mul]
  by_cases h : j = k
  · subst h; rw [single_mul_single_same, mul_one]; simp
  · rw [single_mul_single_of_ne (h := h), map_zero]; simp [h]

theorem single_mulVec (i j : n) (x : n → K) : single i j (1 : K) *ᵥ x = Pi.single i (x j) := by
  funext a
  by_cases h : a = i
  · subst h; simp [mulVec, dotProduct, single]
  · simp [mulVec, dotProduct, single, h, Ne.symm h]

/-- The intertwiner: column `j` is `f j i₀ v`. -/
def inter (φ : Matrix n n K ≃ₐ[K] Matrix n n K) (i₀ : n) (v : n → K) : Matrix n n K :=
  of fun a j => (f φ j i₀ *ᵥ v) a

theorem inter_mulVec (φ : Matrix n n K ≃ₐ[K] Matrix n n K) (i₀ : n) (v x : n → K) :
    inter φ i₀ v *ᵥ x = ∑ k, x k • (f φ k i₀ *ᵥ v) := by
  funext a
  simp [inter, mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem f_mulVec_u (φ : Matrix n n K ≃ₐ[K] Matrix n n K) (i₀ i j : n) (v x : n → K) :
    f φ i j *ᵥ (∑ k, x k • (f φ k i₀ *ᵥ v)) = x j • (f φ i i₀ *ᵥ v) := by
  simp only [mulVec_sum, mulVec_smul, mulVec_mulVec, unit_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **The intertwiner on matrix units.** -/
theorem unit_intertwines (φ : Matrix n n K ≃ₐ[K] Matrix n n K) (i₀ : n) (v : n → K) (i j : n) :
    f φ i j * inter φ i₀ v = inter φ i₀ v * single i j 1 := by
  rw [ext_iff_mulVec]
  intro x
  rw [← mulVec_mulVec, ← mulVec_mulVec, inter_mulVec, f_mulVec_u, single_mulVec, inter_mulVec]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro k _ hk; rw [Pi.single_eq_of_ne hk, zero_smul]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **The intertwiner on every matrix.** -/
theorem aut_intertwines (φ : Matrix n n K ≃ₐ[K] Matrix n n K) (i₀ : n) (v : n → K)
    (A : Matrix n n K) : φ A * inter φ i₀ v = inter φ i₀ v * A := by
  conv_lhs => rw [matrix_eq_sum_single A]
  conv_rhs => rw [matrix_eq_sum_single A]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : single i j (A i j) = A i j • single i j (1 : K) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, smul_mul_assoc, mul_smul_comm]
  exact congrArg _ (unit_intertwines φ i₀ v i j)

/-- **The intertwiner is invertible** when `v` is a nonzero vector in the image of `f i₀ i₀`. -/
theorem intertwiner_isUnit (φ : Matrix n n K ≃ₐ[K] Matrix n n K) (i₀ : n) (w : n → K)
    (hv : f φ i₀ i₀ *ᵥ w ≠ 0) : IsUnit (inter φ i₀ (f φ i₀ i₀ *ᵥ w)) := by
  rw [← mulVec_injective_iff_isUnit]
  have hfix : f φ i₀ i₀ *ᵥ (f φ i₀ i₀ *ᵥ w) = f φ i₀ i₀ *ᵥ w := by
    rw [mulVec_mulVec, unit_mul]; simp
  intro x y hxy
  have hz : ∀ k, x k = y k := fun k => by
    have h := congrArg (fun z => f φ i₀ k *ᵥ z) hxy
    simp only [inter_mulVec, f_mulVec_u, hfix] at h
    by_contra hne
    exact hv (smul_left_injective K hv |>.ne hne h |>.elim)
  exact funext hz

omit [Fintype n] in
theorem single_ne_zero (i : n) : single i i (1 : K) ≠ 0 := fun h => by
  have := congrFun (congrFun h i) i
  simp [single] at this

/-- **Skolem–Noether for matrix algebras**: every automorphism is conjugation by an invertible
matrix. -/
theorem skolem_noether (φ : Matrix n n K ≃ₐ[K] Matrix n n K) :
    ∃ P : Matrix n n K, IsUnit P ∧ ∀ A, φ A = P * A * P⁻¹ := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · exact ⟨1, isUnit_one, fun A => Subsingleton.elim _ _⟩
  have hf : f φ i₀ i₀ ≠ 0 := fun h => single_ne_zero (K := K) i₀ (φ.injective (by
    rw [map_zero]; exact h))
  obtain ⟨w, hw⟩ : ∃ w, f φ i₀ i₀ *ᵥ w ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf ((ext_iff_mulVec).2 fun w => by rw [hc w, zero_mulVec])
  refine ⟨_, intertwiner_isUnit φ i₀ w hw, fun A => ?_⟩
  have hP := intertwiner_isUnit φ i₀ w hw
  rw [← aut_intertwines φ i₀ _ A, Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hP), Matrix.mul_one]

/-- **An automorphism that preserves the observables permutes the states.** -/
theorem aut_preserving_diag (φ : Matrix n n K ≃ₐ[K] Matrix n n K)
    (h : ∀ d : n → K, ∃ d' : n → K, φ (diagonal d) = diagonal d') :
    ∃ σ : Equiv.Perm n, ∀ d : n → K, φ (diagonal d) = diagonal (d ∘ σ.symm) := by
  obtain ⟨P, hP, hφ⟩ := skolem_noether φ
  have hpres : ToE.MonomialNormaliser.PreservesDiagonal P := fun d => by
    obtain ⟨d', hd'⟩ := h d
    refine ⟨d', ?_⟩
    have := hφ (diagonal d)
    rw [hd'] at this
    rw [this, Matrix.mul_assoc, Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hP), Matrix.mul_one]
  obtain ⟨σ, hσ⟩ := ToE.MonomialNormaliser.conj_diagonal hP
    (ToE.MonomialNormaliser.monomial_of_preserves hP hpres)
  exact ⟨σ, fun d => (hφ _).trans (hσ d)⟩

end ToE.MatrixSkolemNoether
