import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The 3 + 2 split: symmetry group and the Z₆ kernel (C1, item 7)

Carrier F = ℂ³ ⊕ ℂ² (indexed by `Fin 3 ⊕ Fin 2`).

* `commutes_projector_iff`: a matrix commutes with the projector onto the first block exactly
  when it is block diagonal. Applied to unitaries this is U(3) × U(2).
* `phi`: (A, B, z) ↦ (z̄² A, z³ B), the hypercharge embedding with charges (−2, 3).
* `phi_mem`: for A ∈ SU(3), B ∈ SU(2), |z| = 1, the image is unitary with det U · det V = 1,
  i.e. lies in S(U(3) × U(2)).
* `phi_surjective`: every pair of unitaries with det U · det V = 1 is hit.
* `phi_kernel`: the image is the identity exactly when z⁶ = 1, A = z² · 1 and B = z̄³ · 1.
So S(U(3) × U(2)) ≅ (SU(3) × SU(2) × U(1)) / Z₆.
-/

open Matrix Complex

namespace ToE.SplitSymmetry

/-- The projector onto the three-dimensional block. -/
noncomputable def P3 : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ := fromBlocks 1 0 0 0

theorem commutes_projector_iff (M : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ) :
    M * P3 = P3 * M ↔ M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0 := by
  rw [← fromBlocks_toBlocks M]
  simp only [P3, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul,
    Matrix.zero_mul, add_zero, zero_add, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁]
  constructor
  · intro h
    have h12 := congrArg Matrix.toBlocks₁₂ h
    have h21 := congrArg Matrix.toBlocks₂₁ h
    simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁] at h12 h21
    exact ⟨h12.symm, h21⟩
  · rintro ⟨h12, h21⟩
    rw [h12, h21]

/-- The hypercharge embedding. -/
noncomputable def phi (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
  ((starRingEnd ℂ z) ^ 2 • A, z ^ 3 • B)

lemma conj_mul_self_of_norm {z : ℂ} (hz : ‖z‖ = 1) : starRingEnd ℂ z * z = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp

lemma unitary_smul {n : Type*} [Fintype n] [DecidableEq n] {c : ℂ} (hc : starRingEnd ℂ c * c = 1)
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : c • U ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff'] at hU ⊢
  rw [star_smul, smul_mul_smul_comm, hU]
  simp [hc]

theorem phi_mem (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ)
    (hA : A ∈ specialUnitaryGroup (Fin 3) ℂ) (hB : B ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hz : ‖z‖ = 1) :
    (phi A B z).1 ∈ unitaryGroup (Fin 3) ℂ ∧ (phi A B z).2 ∈ unitaryGroup (Fin 2) ℂ ∧
      (phi A B z).1.det * (phi A B z).2.det = 1 := by
  rw [mem_specialUnitaryGroup_iff] at hA hB
  have hc := conj_mul_self_of_norm hz
  refine ⟨unitary_smul ?_ hA.1, unitary_smul ?_ hB.1, ?_⟩
  · rw [map_pow, Complex.conj_conj, ← mul_pow, mul_comm, hc, one_pow]
  · rw [map_pow, ← mul_pow, hc, one_pow]
  · simp only [phi, det_smul, Fintype.card_fin, hA.2, hB.2, mul_one]
    rw [← pow_mul, ← pow_mul, ← mul_pow]
    rw [hc, one_pow]

theorem phi_surjective (U : Matrix (Fin 3) (Fin 3) ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ unitaryGroup (Fin 3) ℂ) (hV : V ∈ unitaryGroup (Fin 2) ℂ)
    (hdet : U.det * V.det = 1) :
    ∃ A B z, A ∈ specialUnitaryGroup (Fin 3) ℂ ∧ B ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      ‖z‖ = 1 ∧ phi A B z = (U, V) := by
  have hdU : ‖U.det‖ = 1 := by
    have h := det_of_mem_unitary hU
    have h2 : starRingEnd ℂ U.det * U.det = 1 := Unitary.star_mul_self_of_mem h
    have hn : Complex.normSq U.det = 1 := by
      have := congrArg Complex.re h2
      rw [mul_comm, Complex.mul_conj] at this
      exact_mod_cast this
    rw [Complex.normSq_eq_norm_sq] at hn
    nlinarith [norm_nonneg U.det]
  have hcU := conj_mul_self_of_norm hdU
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (starRingEnd ℂ U.det) (by norm_num : 0 < 6)
  have hwn : ‖w‖ = 1 := by
    have h6 : ‖w‖ ^ 6 = 1 := by rw [← norm_pow, hw, Complex.norm_conj, hdU]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) (by norm_num)).1 h6
  have hc := conj_mul_self_of_norm hwn
  have hc' : w * starRingEnd ℂ w = 1 := by rw [mul_comm]; exact hc
  have hV' : V.det = starRingEnd ℂ U.det := by
    calc V.det = (starRingEnd ℂ U.det * U.det) * V.det := by rw [hcU, one_mul]
      _ = starRingEnd ℂ U.det * (U.det * V.det) := by ring
      _ = starRingEnd ℂ U.det := by rw [hdet, mul_one]
  refine ⟨w ^ 2 • U, (starRingEnd ℂ w) ^ 3 • V, w, ?_, ?_, hwn, ?_⟩
  · rw [mem_specialUnitaryGroup_iff]
    refine ⟨unitary_smul ?_ hU, ?_⟩
    · rw [map_pow, ← mul_pow, hc, one_pow]
    · rw [det_smul, Fintype.card_fin, ← pow_mul, show (2 * 3 : ℕ) = 6 by norm_num, hw, hcU]
  · rw [mem_specialUnitaryGroup_iff]
    refine ⟨unitary_smul ?_ hV, ?_⟩
    · rw [map_pow, Complex.conj_conj, ← mul_pow, hc', one_pow]
    · rw [det_smul, Fintype.card_fin, ← pow_mul, show (3 * 2 : ℕ) = 6 by norm_num, hV',
        ← map_pow, hw, Complex.conj_conj, mul_comm, hcU]
  · simp only [phi, smul_smul, Prod.mk.injEq]
    constructor
    · rw [← mul_pow, hc, one_pow, one_smul]
    · rw [← mul_pow, hc', one_pow, one_smul]

/-- The kernel: the identity is hit exactly at the sixth roots of unity. -/
theorem phi_kernel (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ)
    (hA : A ∈ specialUnitaryGroup (Fin 3) ℂ) (hB : B ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hz : ‖z‖ = 1) :
    phi A B z = (1, 1) ↔ z ^ 6 = 1 ∧ A = z ^ 2 • 1 ∧ B = (starRingEnd ℂ z) ^ 3 • 1 := by
  rw [mem_specialUnitaryGroup_iff] at hA hB
  have hc := conj_mul_self_of_norm hz
  have hc' : z * starRingEnd ℂ z = 1 := by rw [mul_comm]; exact hc
  simp only [phi, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have eA : A = z ^ 2 • 1 := by
      have := congrArg (fun M => z ^ 2 • M) h1
      simp only [smul_smul, ← mul_pow, hc', one_pow, one_smul] at this
      exact this
    have eB : B = (starRingEnd ℂ z) ^ 3 • 1 := by
      have := congrArg (fun M => (starRingEnd ℂ z) ^ 3 • M) h2
      simp only [smul_smul, ← mul_pow, hc, one_pow, one_smul] at this
      exact this
    refine ⟨?_, eA, eB⟩
    have hd := hA.2
    rw [eA, det_smul, det_one, Fintype.card_fin, mul_one, ← pow_mul] at hd
    simpa using hd
  · rintro ⟨h6, eA, eB⟩
    refine ⟨?_, ?_⟩
    · rw [eA, smul_smul, ← mul_pow, hc, one_pow, one_smul]
    · rw [eB, smul_smul, ← mul_pow, hc', one_pow, one_smul]

end ToE.SplitSymmetry
