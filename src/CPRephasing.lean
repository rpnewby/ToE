import Mathlib

/-!
# CP phases need at least three families

An N × N unitary mixing matrix V is only defined up to rephasing V ↦ D₁ V D₂ by diagonal
unitaries. This file proves, rather than cites, that a CP-violating phase in family mixing
needs N ≥ 3:

* Counting: of the N² real parameters of U(N), N(N−1)/2 are rotation angles and N(N+1)/2 are
  phases; 2N − 1 phases are removed by rephasing, leaving (N(N+1)/2) − (2N − 1) = (N−1)(N−2)/2
  physical phases, which is at least one exactly when N ≥ 3.
* Matrix level, N = 1 and N = 2: every unitary matrix can be rephased to a real (orthogonal)
  matrix, so there is no physical phase.
* Matrix level, N = 3: the Jarlskog invariant J(V) = Im(V₁₁ V₂₂ V̄₁₂ V̄₂₁) is unchanged by
  rephasing and vanishes on real matrices; the standard parametrisation with all sines 3/5 and
  δ = π/2 is unitary with J = 6912/78125 ≠ 0, so it cannot be rephased to a real matrix.

What stays empirical is that CP is violated at all, and that it comes from family mixing.
-/

namespace ToE.CPRephasing

open Complex Matrix

/-! ## Counting -/

/-- U(N) has N² real parameters: N(N−1)/2 angles and N(N+1)/2 phases. -/
theorem param_split (N : ℕ) : N * (N - 1) / 2 + N * (N + 1) / 2 = N ^ 2 := by
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self N
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self N
  have hsum : N * (N - 1) + N * (N + 1) = 2 * N ^ 2 := by
    rcases N with _ | n
    · simp
    · rw [Nat.add_sub_cancel]; ring
  have h1 : N * (N - 1) / 2 = k := by omega
  have h2 : N * (N + 1) / 2 = j := by omega
  omega

/-- Physical phases after rephasing (integer form): N(N+1) − 2(2N − 1) = (N−1)(N−2). -/
theorem phase_count_int (N : ℤ) : N * (N + 1) - 2 * (2 * N - 1) = (N - 1) * (N - 2) := by
  ring

/-- Physical phases after rephasing (natural numbers, N ≥ 1):
N(N+1)/2 − (2N − 1) = (N−1)(N−2)/2. -/
theorem phase_count (N : ℕ) (hN : 1 ≤ N) :
    N * (N + 1) / 2 - (2 * N - 1) = (N - 1) * (N - 2) / 2 := by
  obtain _ | _ | m := N
  · omega
  · decide
  · rcases m with _ | m
    · decide
    · have hsplit : (m + 3) * (m + 3 + 1) = (m + 3 - 1) * (m + 3 - 2) + 2 * (2 * m + 5) := by
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        ring
      show (m + 3) * (m + 3 + 1) / 2 - (2 * (m + 3) - 1) = (m + 3 - 1) * (m + 3 - 2) / 2
      rw [hsplit, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      omega

/-- A physical CP phase exists exactly when N ≥ 3. -/
theorem phase_pos_iff (N : ℕ) : 1 ≤ (N - 1) * (N - 2) / 2 ↔ 3 ≤ N := by
  constructor
  · intro h
    by_contra hN
    push Not at hN
    interval_cases N <;> simp at h
  · intro h
    have h1 : 2 ≤ N - 1 := by omega
    have h2 : 1 ≤ N - 2 := by omega
    have : 2 ≤ (N - 1) * (N - 2) := by nlinarith
    omega

/-- Exactly one physical phase for three families. -/
theorem three_families_one_phase : (3 - 1) * (3 - 2) / 2 = 1 := by decide

/-! ## Rephasing -/

/-- A family of phases: each entry has modulus one. -/
def Unimodular {n : ℕ} (d : Fin n → ℂ) : Prop := ∀ i, ‖d i‖ = 1

/-- Rephasing V ↦ D₁ V D₂ with D₁ = diag d, D₂ = diag e. -/
def rephase {n : ℕ} (d e : Fin n → ℂ) (V : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  diagonal d * V * diagonal e

theorem rephase_apply {n : ℕ} (d e : Fin n → ℂ) (V : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    rephase d e V i j = d i * V i j * e j := by
  simp [rephase, mul_diagonal, diagonal_mul]

/-- A matrix is real when every entry has zero imaginary part. -/
def IsReal {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, (V i j).im = 0

/-- Rephasing V into a real matrix is possible. -/
def RephasableToReal {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ d e : Fin n → ℂ, Unimodular d ∧ Unimodular e ∧ IsReal (rephase d e V)

/-- The phase that rotates z onto the non-negative real axis. -/
noncomputable def ph (z : ℂ) : ℂ := exp (-(z.arg : ℂ) * I)

theorem norm_ph (z : ℂ) : ‖ph z‖ = 1 := by
  rw [ph, show -(z.arg : ℂ) * I = ((-z.arg : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

theorem ph_mul (z : ℂ) : ph z * z = (‖z‖ : ℂ) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
  rw [ph, mul_left_comm, ← exp_add]
  simp

theorem im_ph_mul (z : ℂ) : (ph z * z).im = 0 := by
  rw [ph_mul]; simp

/-! ## No physical phase for one or two families -/

/-- One family: every unitary 1 × 1 matrix rephases to a real one. -/
theorem rephasable_one (V : Matrix (Fin 1) (Fin 1) ℂ) : RephasableToReal V := by
  refine ⟨fun _ => ph (V 0 0), fun _ => 1, fun _ => norm_ph _, fun _ => by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j
  rw [rephase_apply, mul_one]
  exact im_ph_mul _

/-- Two families: every unitary 2 × 2 matrix rephases to a real (orthogonal) one. -/
theorem rephasable_two (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : V ∈ unitaryGroup (Fin 2) ℂ) :
    RephasableToReal V := by
  rw [mem_unitaryGroup_iff] at hV
  have h01 := congrFun (congrFun hV 0) 1
  have h00 := congrFun (congrFun hV 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h00
  -- h01 : V 0 0 * conj (V 1 0) + V 0 1 * conj (V 1 1) = 0
  set a := V 0 0
  set b := V 0 1
  set e0 := ph a
  set e1 := ph b
  set c' := V 1 0 * e0
  set f' := V 1 1 * e1
  -- the rephased rows are orthogonal: ‖a‖ c' + ‖b‖ f' = 0
  have he0 : e0 * (starRingEnd ℂ) e0 = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_ph]; simp
  have he1 : e1 * (starRingEnd ℂ) e1 = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_ph]; simp
  have horth : (‖a‖ : ℂ) * c' + (‖b‖ : ℂ) * f' = 0 := by
    have h := congrArg (starRingEnd ℂ) h01
    simp only [map_add, map_mul, Complex.conj_conj, map_zero] at h
    have ha : (‖a‖ : ℂ) = (starRingEnd ℂ) (ph a * a) := by rw [ph_mul, conj_ofReal]
    have hb : (‖b‖ : ℂ) = (starRingEnd ℂ) (ph b * b) := by rw [ph_mul, conj_ofReal]
    rw [ha, hb]
    simp only [c', f', map_mul]
    linear_combination (V 1 0 * (starRingEnd ℂ) a) * he0 + (V 1 1 * (starRingEnd ℂ) b) * he1 + h
  have hnorm : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h := congrArg Complex.re h00
    rw [mul_conj, mul_conj] at h
    simpa [normSq_eq_norm_sq, ← ofReal_pow, -ofReal_pow, ofReal_re] using h
  refine ⟨![1, if f' = 0 then ph c' else ph f'], ![e0, e1], ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      split_ifs <;> exact norm_ph _
  · intro i; fin_cases i <;> simp [e0, e1, norm_ph]
  · intro i j
    fin_cases i <;> fin_cases j
    · rw [rephase_apply]
      change ((1 : ℂ) * a * e0).im = 0
      rw [one_mul, mul_comm]; exact im_ph_mul _
    · rw [rephase_apply]
      change ((1 : ℂ) * b * e1).im = 0
      rw [one_mul, mul_comm]; exact im_ph_mul _
    · simp only [rephase_apply, Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [mul_assoc]
      change (((if f' = 0 then ph c' else ph f') * c').im = 0)
      split_ifs with hf
      · exact im_ph_mul _
      · -- f' ≠ 0 forces a ≠ 0, so c' is a real multiple of f'
        have ha : ‖a‖ ≠ 0 := by
          intro ha
          rw [ha, ofReal_zero, zero_mul, zero_add] at horth
          have hb : ‖b‖ ≠ 0 := by
            intro hb; rw [ha, hb] at hnorm; norm_num at hnorm
          exact hf ((mul_eq_zero.mp horth).resolve_left (by exact_mod_cast hb))
        have key : (‖a‖ : ℂ) * (ph f' * c') = -((‖b‖ : ℂ) * (ph f' * f')) := by
          linear_combination ph f' * horth
        rw [ph_mul] at key
        have := congrArg Complex.im key
        simp only [im_ofReal_mul, neg_im, ← ofReal_mul, ofReal_im, neg_zero] at this
        exact (mul_eq_zero.mp this).resolve_left ha
    · simp only [rephase_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [mul_assoc]
      change (((if f' = 0 then ph c' else ph f') * f').im = 0)
      split_ifs with hf
      · simp [hf]
      · exact im_ph_mul _

/-! ## The Jarlskog invariant and three families -/

/-- The Jarlskog invariant J(V) = Im(V₁₁ V₂₂ V̄₁₂ V̄₂₁). -/
noncomputable def jarlskog (V : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  (V 0 0 * V 1 1 * (starRingEnd ℂ) (V 0 1) * (starRingEnd ℂ) (V 1 0)).im

theorem unimodular_mul_conj {n : ℕ} {d : Fin n → ℂ} (hd : Unimodular d) (i : Fin n) :
    d i * (starRingEnd ℂ) (d i) = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hd i]; simp

/-- J is invariant under rephasing. -/
theorem jarlskog_rephase (V : Matrix (Fin 3) (Fin 3) ℂ) (d e : Fin 3 → ℂ)
    (hd : Unimodular d) (he : Unimodular e) : jarlskog (rephase d e V) = jarlskog V := by
  unfold jarlskog
  simp only [rephase_apply, map_mul]
  congr 1
  calc d 0 * V 0 0 * e 0 * (d 1 * V 1 1 * e 1) *
        ((starRingEnd ℂ) (d 0) * (starRingEnd ℂ) (V 0 1) * (starRingEnd ℂ) (e 1)) *
        ((starRingEnd ℂ) (d 1) * (starRingEnd ℂ) (V 1 0) * (starRingEnd ℂ) (e 0))
      = (d 0 * (starRingEnd ℂ) (d 0)) * (d 1 * (starRingEnd ℂ) (d 1)) *
        (e 0 * (starRingEnd ℂ) (e 0)) * (e 1 * (starRingEnd ℂ) (e 1)) *
        (V 0 0 * V 1 1 * (starRingEnd ℂ) (V 0 1) * (starRingEnd ℂ) (V 1 0)) := by ring
    _ = _ := by
      rw [unimodular_mul_conj hd, unimodular_mul_conj hd, unimodular_mul_conj he,
        unimodular_mul_conj he]
      ring

/-- J vanishes on real matrices. -/
theorem jarlskog_real (V : Matrix (Fin 3) (Fin 3) ℂ) (hV : IsReal V) : jarlskog V = 0 := by
  have hz : ∀ i j, V i j = ((V i j).re : ℂ) := fun i j => Complex.ext (by simp) (by simp [hV i j])
  unfold jarlskog
  rw [hz 0 0, hz 1 1, hz 0 1, hz 1 0]
  simp only [conj_ofReal, ← ofReal_mul, ofReal_im]

/-- A matrix with nonzero Jarlskog invariant cannot be rephased to a real matrix. -/
theorem not_rephasable_of_jarlskog (V : Matrix (Fin 3) (Fin 3) ℂ) (hJ : jarlskog V ≠ 0) :
    ¬ RephasableToReal V := by
  rintro ⟨d, e, hd, he, hr⟩
  exact hJ (by rw [← jarlskog_rephase V d e hd he]; exact jarlskog_real _ hr)

/-- The standard parametrisation with s₁₂ = s₂₃ = s₁₃ = 3/5, c = 4/5 and δ = π/2
(so e^{iδ} = i). -/
noncomputable def exampleV : Matrix (Fin 3) (Fin 3) ℂ :=
  !![16/25, 12/25, -(3/5) * I;
     -(12/25) - (36/125) * I, 16/25 - (27/125) * I, 12/25;
     9/25 - (48/125) * I, -(12/25) - (36/125) * I, 16/25]

theorem exampleV_unitary : exampleV ∈ unitaryGroup (Fin 3) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleV, Matrix.mul_apply, Fin.sum_univ_three, Complex.ext_iff, map_ofNat] <;>
    norm_num

/-- J(example) = c₁₂ c₂₃ c₁₃² s₁₂ s₂₃ s₁₃ sin δ = 6912/78125. -/
theorem jarlskog_exampleV : jarlskog exampleV = 6912 / 78125 := by
  simp [jarlskog, exampleV, map_ofNat]
  norm_num

/-- Three families: a unitary matrix that no rephasing makes real. -/
theorem exists_unremovable_phase_three :
    ∃ V ∈ unitaryGroup (Fin 3) ℂ, ¬ RephasableToReal V :=
  ⟨exampleV, exampleV_unitary,
    not_rephasable_of_jarlskog _ (by rw [jarlskog_exampleV]; norm_num)⟩

end ToE.CPRephasing
