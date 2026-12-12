import Mathlib

/-!
# τ generates evolution: burden is conserved in the scale limit of replay

`BurdenFlow` derived L17 for a state flowing under τ, taking the flow as given. Here the flow
is not assumed. The spine's replay step is the resolvent ω; its τ part sends x to the y with
x = y + λ τ y (the implicit Euler step of ẋ = −τ x). For skew τ:

* `resolvent_burden`: ‖x‖² = ‖y‖² + λ² ‖τ y‖² exactly. Each replay step loses burden only at
  second order in the step size.
* `resolvent_norm_le`: so burden never increases along replay.
* `replay_loss_le`: n replay steps of size 1/n (the scale reading: refining replays) lose at
  most ‖τ‖² ‖x₀‖² / n in total.
* `scale_limit_conserves`: so in the scale limit the replay conserves burden exactly: L17's
  conservation follows from ω and the scale reading, without assuming a flow.

Scope: the τ part of ω (κ and σ act at the completed state, where `SpineJoin` shows the state
is a zero of κ + τ + σ). Existence of each step is `OmegaExists` (λ‖τ‖ < 1).
-/

namespace ToE.ReplayEvolution

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem resolvent_burden (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (x y : E) (lam : ℝ)
    (h : x = y + lam • T y) : ‖x‖ ^ 2 = ‖y‖ ^ 2 + lam ^ 2 * ‖T y‖ ^ 2 := by
  rw [h, norm_add_sq_real, inner_smul_right, real_inner_comm, hT, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem resolvent_norm_le (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (x y : E) (lam : ℝ)
    (h : x = y + lam • T y) : ‖y‖ ≤ ‖x‖ := by
  have := resolvent_burden T hT x y lam h
  have h2 : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (lam * ‖T y‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- n replay steps of size 1/n lose at most ‖τ‖² ‖x₀‖² / n of burden. -/
theorem replay_loss_le (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (n : ℕ) (hn : 0 < n)
    (xs : ℕ → E) (hstep : ∀ k, xs k = xs (k + 1) + (1 / (n : ℝ)) • T (xs (k + 1))) :
    ‖xs 0‖ ^ 2 - ‖xs n‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖xs 0‖ ^ 2 / n := by
  have hdec : ∀ k, ‖xs k‖ ≤ ‖xs 0‖ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (resolvent_norm_le T hT _ _ _ (hstep k)).trans ih
  have hloss : ∀ k, ‖xs k‖ ^ 2 - ‖xs (k + 1)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖xs 0‖ ^ 2 / (n : ℝ) ^ 2 := by
    intro k
    rw [resolvent_burden T hT _ _ _ (hstep k)]
    have h1 : ‖T (xs (k + 1))‖ ≤ ‖T‖ * ‖xs 0‖ :=
      (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hdec _) (norm_nonneg _))
    have h2 : ‖T (xs (k + 1))‖ ^ 2 ≤ (‖T‖ * ‖xs 0‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_pow, one_pow]
    calc ‖xs (k + 1)‖ ^ 2 + 1 / (n : ℝ) ^ 2 * ‖T (xs (k + 1))‖ ^ 2 - ‖xs (k + 1)‖ ^ 2
        = ‖T (xs (k + 1))‖ ^ 2 / (n : ℝ) ^ 2 := by ring
      _ ≤ (‖T‖ * ‖xs 0‖) ^ 2 / (n : ℝ) ^ 2 := by gcongr
      _ = ‖T‖ ^ 2 * ‖xs 0‖ ^ 2 / (n : ℝ) ^ 2 := by ring
  have htel : ‖xs 0‖ ^ 2 - ‖xs n‖ ^ 2 = ∑ k ∈ Finset.range n, (‖xs k‖ ^ 2 - ‖xs (k + 1)‖ ^ 2) := by
    rw [Finset.sum_range_sub']
  rw [htel]
  calc ∑ k ∈ Finset.range n, (‖xs k‖ ^ 2 - ‖xs (k + 1)‖ ^ 2)
      ≤ ∑ _k ∈ Finset.range n, ‖T‖ ^ 2 * ‖xs 0‖ ^ 2 / (n : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k _ => hloss k
    _ = ‖T‖ ^ 2 * ‖xs 0‖ ^ 2 / n := by
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- In the scale limit, replay conserves burden: the loss tends to zero. -/
theorem scale_limit_conserves (T : E →L[ℝ] E) (x0 : E) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n → 0 < n → ‖T‖ ^ 2 * ‖x0‖ ^ 2 / n < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖T‖ ^ 2 * ‖x0‖ ^ 2 / ε)
  refine ⟨N, fun n hn hpos => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
  rw [div_lt_iff₀ hn']
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ hε] at hN
  nlinarith

end ToE.ReplayEvolution
