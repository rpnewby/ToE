import Mathlib
import SymmetryKernel

open scoped ComplexOrder

/-!
# SU(2) is root-closed, so it acts trivially on finite records (G05)

`SymmetryKernel` shows that a root-closed group (every element has an m-th root for every
m ≥ 1) acts trivially on a finite record and on its commutative observables, and proves U(1)
root-closed. This file proves SU(2) root-closed without diagonalisation.

For U ∈ SU(2), Cayley–Hamilton gives U² = (tr U)·U − 1 and U* = (tr U)·1 − U, so tr U = 2c
with c real, and (U − c)*(U − c) = (1 − c²)·1 gives |c| ≤ 1. With θ = arccos c:

* if c² < 1, N = (U − c)/(i sin θ) is Hermitian with N² = 1 and tr N = 0;
* if c² = 1, U = c·1 and N = diag(1, −1) serves.

In both cases U = E(θ), where E(φ) = cos φ·1 + i sin φ·N. Since N² = 1, E(φ)E(ψ) = E(φ + ψ), so
E(θ/m)^m = U, and E(φ) ∈ SU(2).

* `charpoly_two`, `det_two_trace`: the 2 × 2 identities used.
* `E_mul`, `E_pow`, `E_mem`: de Moivre for E and membership in SU(2).
* `su2_rootClosed`: every element of SU(2) has an m-th root in SU(2) for every m ≥ 1.
* `su2_action_trivial`, `su2_commObs_trivial`: every action of SU(2) on a finite set, and every
  action by automorphisms on the commutative observables of a finite record, is trivial.

Classification for G05: impossibility result, extending `SymmetryKernel` from U(1) to SU(2). An
SU(2) that acts at all acts on superpositions, noncommuting observables or a limit of records.
SU(3) stays at the finite-index statement: its root-closure needs the spectral theorem for
normal (unitary) matrices, which Mathlib does not yet provide for matrices.
-/

namespace ToE.SU2RootClosed

open Matrix Complex

/-- Cayley–Hamilton for 2 × 2 matrices. -/
theorem charpoly_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A * A = trace A • A - det A • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring

/-- The determinant of a 2 × 2 matrix from traces. -/
theorem det_two_trace (A : Matrix (Fin 2) (Fin 2) ℂ) :
    det A = (trace A ^ 2 - trace (A * A)) / 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two]
  ring

section E

variable (N : Matrix (Fin 2) (Fin 2) ℂ)

/-- E(φ) = cos φ · 1 + i sin φ · N. -/
noncomputable def E (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos φ : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (I * (Real.sin φ : ℂ)) • N

variable {N}

theorem E_mul (hN : N * N = 1) (φ ψ : ℝ) : E N φ * E N ψ = E N (φ + ψ) := by
  unfold E
  have hexp : ∀ a b c d : ℂ, (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + b • N) * (c • 1 + d • N) =
      (a * c + b * d) • 1 + (a * d + b * c) • N := by
    intro a b c d
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, one_mul, mul_one, one_mul, hN]
    module
  rw [hexp]
  have hI : I * I = -1 := I_mul_I
  congr 2
  · rw [Real.cos_add, ofReal_sub, ofReal_mul, ofReal_mul]
    linear_combination ((Real.sin φ : ℂ) * (Real.sin ψ : ℂ)) * hI
  · rw [Real.sin_add, ofReal_add, ofReal_mul, ofReal_mul]; ring

theorem E_zero : E N 0 = 1 := by simp [E]

theorem E_pow (hN : N * N = 1) (φ : ℝ) (m : ℕ) : E N φ ^ m = E N (m * φ) := by
  induction m with
  | zero => simp [E_zero]
  | succ m ih => rw [pow_succ, ih, E_mul hN]; congr 1; push_cast; ring

theorem E_star (hH : Nᴴ = N) (φ : ℝ) : star (E N φ) = E N (-φ) := by
  unfold E
  rw [star_add, star_smul, star_smul, star_one, show star N = Nᴴ from rfl, hH, Real.cos_neg,
    Real.sin_neg]
  congr 2
  · rw [Complex.star_def, conj_ofReal]
  · rw [Complex.star_def, map_mul, conj_I, conj_ofReal, ofReal_neg]; ring

theorem E_mem (hN : N * N = 1) (hH : Nᴴ = N) (htr : trace N = 0) (φ : ℝ) :
    E N φ ∈ specialUnitaryGroup (Fin 2) ℂ := by
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · rw [E_star hH, E_mul hN, neg_add_cancel, E_zero]
  · rw [det_two_trace, E_mul hN, ← two_mul]
    simp only [E, trace_add, trace_smul, trace_one, htr, Fintype.card_fin, smul_eq_mul, mul_zero,
      add_zero]
    rw [Real.cos_two_mul]
    push_cast
    ring

end E

/-- The trace of an element of SU(2) is real: `star (trace U) = trace U`. -/
theorem su2_star_eq (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) :
    star U = trace U • (1 : Matrix (Fin 2) (Fin 2) ℂ) - U := by
  have hu : star U * U = 1 := mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hU).1
  have hd : det U = 1 := (mem_specialUnitaryGroup_iff.1 hU).2
  have hch := charpoly_two U
  rw [hd, one_smul] at hch
  have hr : U * (trace U • 1 - U) = 1 := by
    rw [mul_sub, mul_smul_comm, mul_one, hch]; abel
  calc star U = star U * (U * (trace U • 1 - U)) := by rw [hr, mul_one]
    _ = (star U * U) * (trace U • 1 - U) := by rw [mul_assoc]
    _ = trace U • 1 - U := by rw [hu, one_mul]

theorem su2_trace_real (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) :
    (starRingEnd ℂ) (trace U) = trace U := by
  have h := congrArg trace (su2_star_eq U hU)
  rw [trace_sub, trace_smul, trace_one, Fintype.card_fin] at h
  have hs : trace (star U) = (starRingEnd ℂ) (trace U) := by
    rw [show star U = Uᴴ from rfl, trace_conjTranspose]; rfl
  rw [hs] at h
  rw [h]; simp only [smul_eq_mul]; push_cast; ring

/-- **SU(2) is root-closed.** -/
theorem su2_rootClosed : ToE.SymmetryKernel.RootClosed (specialUnitaryGroup (Fin 2) ℂ) := by
  intro m hm g
  obtain ⟨U, hU⟩ := g
  have hd : det U = 1 := (mem_specialUnitaryGroup_iff.1 hU).2
  set c : ℝ := (trace U).re / 2 with hc
  have hreal := su2_trace_real U hU
  have htr : trace U = ((2 * c : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [ofReal_re, hc]; ring
    · rw [ofReal_im]
      have := congrArg Complex.im hreal
      rw [conj_im] at this
      linarith
  have hstar := su2_star_eq U hU
  have hch := charpoly_two U
  rw [hd, one_smul, htr] at hch
  set V := U - (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) with hV
  have hVs : Vᴴ = -V := by
    rw [hV, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, show Uᴴ = star U from rfl,
      hstar, htr, Complex.star_def, conj_ofReal]
    push_cast
    module
  have hUU : V * V = U * U - ((2 * c : ℝ) : ℂ) • U + ((c : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hV]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    push_cast
    module
  have hVsq : V * V = -(((1 - c ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hUU, hch]; push_cast; module
  have hVV : Vᴴ * V = ((1 - c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hVs, neg_mul, hVsq, neg_smul, neg_neg]
  have hc1 : c ^ 2 ≤ 1 := by
    have h00 := congrFun (congrFun hVV 0) 0
    have hnn : 0 ≤ (Vᴴ * V) 0 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => by
        rw [conjTranspose_apply]; exact star_mul_self_nonneg (V k 0)
    rw [h00] at hnn
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at hnn
    have := Complex.zero_le_real.1 hnn
    linarith
  have hcl : -1 ≤ c := by nlinarith
  have hcu : c ≤ 1 := by nlinarith
  set θ := Real.arccos c with hθ
  have hcos : Real.cos θ = c := Real.cos_arccos hcl hcu
  have hs2 : Real.sin θ ^ 2 = 1 - c ^ 2 := by
    rw [hθ, Real.sin_arccos, Real.sq_sqrt (by linarith)]
  obtain ⟨N, hN, hH, hNtr, hUE⟩ : ∃ N : Matrix (Fin 2) (Fin 2) ℂ, N * N = 1 ∧ Nᴴ = N ∧
      trace N = 0 ∧ U = E N θ := by
    by_cases hs : Real.sin θ = 0
    · have h1c : (1 - c ^ 2 : ℝ) = 0 := by rw [← hs2, hs]; ring
      have hV0 : V = 0 := by
        rw [← conjTranspose_mul_self_eq_zero, hVV, h1c]; simp
      have hUc : U = (c : ℂ) • 1 := by
        have h := hV0; rw [hV, sub_eq_zero] at h; exact h
      refine ⟨diagonal ![1, -1], ?_, ?_, ?_, ?_⟩
      · rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> simp
      · rw [diagonal_conjTranspose]; congr 1; ext i; fin_cases i <;> simp
      · simp [trace_diagonal, Fin.sum_univ_two]
      · rw [hUc, E, hs, hcos]; simp
    · set s := Real.sin θ with hsdef
      have hsC : (I * (s : ℂ)) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hs)
      have hII : (I * (s : ℂ)) * (I * (s : ℂ)) = -((s : ℂ) ^ 2) := by
        rw [show (I * (s : ℂ)) * (I * (s : ℂ)) = (I * I) * ((s : ℂ) ^ 2) by ring, I_mul_I]; ring
      have hne : -((s : ℂ) ^ 2) ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 (by exact_mod_cast hs))
      have hVsq' : V * V = (-((s : ℂ) ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [hVsq, ← hs2, ofReal_pow]
      refine ⟨(I * (s : ℂ))⁻¹ • V, ?_, ?_, ?_, ?_⟩
      · rw [smul_mul_smul_comm, hVsq', smul_smul, ← mul_inv, hII, inv_mul_cancel₀ hne, one_smul]
      · rw [conjTranspose_smul, hVs, smul_neg, ← neg_smul]
        congr 1
        rw [Complex.star_def, map_inv₀, map_mul, conj_I, conj_ofReal, neg_mul, inv_neg, neg_neg]
      · rw [trace_smul, hV, trace_sub, trace_smul, trace_one, htr, Fintype.card_fin]
        simp only [smul_eq_mul]; push_cast; ring
      · rw [E, hcos, smul_smul, mul_inv_cancel₀ hsC, one_smul, hV]; abel
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨⟨E N (θ / m), E_mem hN hH hNtr _⟩, ?_⟩
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, E_pow hN]
  change _ = U
  rw [hUE]
  congr 1
  field_simp

/-- **Every action of SU(2) on a finite set is trivial.** -/
theorem su2_action_trivial {α : Type*} [MulAction (specialUnitaryGroup (Fin 2) ℂ) α] [Finite α]
    (g : specialUnitaryGroup (Fin 2) ℂ) (a : α) : g • a = a :=
  ToE.SymmetryKernel.action_trivial su2_rootClosed g a

/-- **Every action of SU(2) by automorphisms on the commutative observables of a finite record is
trivial.** -/
theorem su2_commObs_trivial (K : Type*) [Field K] (n : ℕ)
    (φ : specialUnitaryGroup (Fin 2) ℂ →* ((Fin n → K) ≃ₐ[K] (Fin n → K)))
    (g : specialUnitaryGroup (Fin 2) ℂ) : φ g = 1 :=
  ToE.SymmetryKernel.commObs_action_trivial K n su2_rootClosed φ g

end ToE.SU2RootClosed
