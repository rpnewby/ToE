import Mathlib

/-!
# The identifications, derived from the replay

Three identifications linked the spine to physics:
(I1) amplitudes are τ's matrix elements (used for L2);
(I2) τ links the burden components M, X and E (used for L9);
(I3) burden is squared amplitude (used for L17).

**I1 from the replay step** (`replay_first_order`, `replay_amplitude`). The τ part of the replay
sends x to y with x = y + λ τ y. Then y = x − λ τ x + R with ‖R‖ ≤ λ² ‖τ‖² ‖x‖, so the transition
amplitude ⟪y, e⟫ equals ⟪x, e⟫ − λ ⟪τ x, e⟫ to second order. τ's matrix elements are exactly the
first-order transition amplitudes of the replay.

**I2 and I3 from one property of burden** (`burden_quadratic`). Let burden be additive over
modes, Σ_q g_q(x_q) with each g_q differentiable, and conserved by every replay rather than only
the realised one: invariant under every rotation in the plane of two modes. Then for any two
modes g_p(a) = c a² + d_p and g_q(b) = c b² + d_q with the same c. So burden is squared
amplitude (I3) with equal weights on all modes (L9). The coupling premise I2 is no longer
needed.

What remains is the property itself: burden is additive over modes and does not depend on which
τ is realised.
-/

namespace ToE.ReplayIdentifications

open scoped InnerProductSpace
open Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- I1: the replay step agrees with x − λ τ x to second order. -/
theorem replay_first_order (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (x y : E) (lam : ℝ)
    (h : x = y + lam • T y) : ‖y - (x - lam • T x)‖ ≤ lam ^ 2 * ‖T‖ ^ 2 * ‖x‖ := by
  have hy : ‖y‖ ≤ ‖x‖ := by
    have hb : ‖x‖ ^ 2 = ‖y‖ ^ 2 + lam ^ 2 * ‖T y‖ ^ 2 := by
      rw [h, norm_add_sq_real, inner_smul_right, real_inner_comm, hT, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have h2 : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (lam * ‖T y‖)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  have e : y - (x - lam • T x) = (lam ^ 2) • T (T y) := by
    rw [h, map_add, map_smul, smul_add, smul_smul]
    simp only [pow_two]
    abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg lam)]
  have h1 : ‖T (T y)‖ ≤ ‖T‖ ^ 2 * ‖x‖ := by
    calc ‖T (T y)‖ ≤ ‖T‖ * ‖T y‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (‖T‖ * ‖y‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖T‖ * (‖T‖ * ‖x‖) := by gcongr
      _ = ‖T‖ ^ 2 * ‖x‖ := by ring
  calc lam ^ 2 * ‖T (T y)‖ ≤ lam ^ 2 * (‖T‖ ^ 2 * ‖x‖) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg lam)
    _ = lam ^ 2 * ‖T‖ ^ 2 * ‖x‖ := by ring

/-- I1 for amplitudes: ⟪y, e⟫ = ⟪x, e⟫ − λ ⟪τ x, e⟫ up to λ² ‖τ‖² ‖x‖ ‖e‖. -/
theorem replay_amplitude (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (x y e : E) (lam : ℝ)
    (h : x = y + lam • T y) :
    |⟪y, e⟫_ℝ - (⟪x, e⟫_ℝ - lam * ⟪T x, e⟫_ℝ)| ≤ lam ^ 2 * ‖T‖ ^ 2 * ‖x‖ * ‖e‖ := by
  have hk : ⟪y, e⟫_ℝ - (⟪x, e⟫_ℝ - lam * ⟪T x, e⟫_ℝ) = ⟪y - (x - lam • T x), e⟫_ℝ := by
    rw [inner_sub_left, inner_sub_left, inner_smul_left]
    simp
  rw [hk]
  calc |⟪y - (x - lam • T x), e⟫_ℝ| ≤ ‖y - (x - lam • T x)‖ * ‖e‖ := abs_real_inner_le_norm _ _
    _ ≤ lam ^ 2 * ‖T‖ ^ 2 * ‖x‖ * ‖e‖ :=
      mul_le_mul_of_nonneg_right (replay_first_order T hT x y lam h) (norm_nonneg _)

/-- Conservation under the rotation flow through (a, b) gives g' a · b = h' b · a. -/
theorem rotation_condition (g h : ℝ → ℝ) (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hrot : ∀ a b t, g (a * cos t - b * sin t) + h (a * sin t + b * cos t) = g a + h b)
    (a b : ℝ) : deriv g a * b = deriv h b * a := by
  have d1 : HasDerivAt (fun t => a * cos t - b * sin t) (-b) 0 := by
    have := ((hasDerivAt_cos 0).const_mul a).sub ((hasDerivAt_sin 0).const_mul b)
    convert this using 1
    simp
  have d2 : HasDerivAt (fun t => a * sin t + b * cos t) a 0 := by
    have := ((hasDerivAt_sin 0).const_mul a).add ((hasDerivAt_cos 0).const_mul b)
    convert this using 1
    simp
  have hga : HasDerivAt g (deriv g a) (a * cos 0 - b * sin 0) := by
    simpa using (hg a).hasDerivAt
  have hhb : HasDerivAt h (deriv h b) (a * sin 0 + b * cos 0) := by
    simpa using (hh b).hasDerivAt
  have hsum := (hga.comp 0 d1).add (hhb.comp 0 d2)
  have hconst : HasDerivAt (fun t => g (a * cos t - b * sin t) + h (a * sin t + b * cos t))
      0 0 := by
    have : (fun t => g (a * cos t - b * sin t) + h (a * sin t + b * cos t)) =
        fun _ => g a + h b := funext fun t => hrot a b t
    rw [this]
    exact hasDerivAt_const _ _
  have := hsum.unique hconst
  linarith

theorem quadratic_of_deriv (g : ℝ → ℝ) (hg : Differentiable ℝ g) (c : ℝ)
    (hd : ∀ a, deriv g a = 2 * c * a) : ∃ d, ∀ a, g a = c * a ^ 2 + d := by
  have hdiff : Differentiable ℝ (fun a => g a - c * a ^ 2) :=
    hg.sub ((differentiable_id.pow 2).const_mul c)
  have hzero : ∀ a, deriv (fun a => g a - c * a ^ 2) a = 0 := by
    intro a
    have h1 : HasDerivAt (fun a => g a - c * a ^ 2) (2 * c * a - c * (2 * a)) a := by
      have := (hg a).hasDerivAt.sub ((hasDerivAt_pow 2 a).const_mul c)
      rw [hd a] at this
      convert this using 1
      simp
    rw [h1.deriv]
    ring
  refine ⟨g 0 - c * 0 ^ 2, fun a => ?_⟩
  have := is_const_of_deriv_eq_zero hdiff hzero a 0
  linarith

/-- I2 and I3: a burden additive over two modes and conserved by every rotation of their plane
is c a² + d_p on one and c b² + d_q on the other, with the same c. -/
theorem burden_quadratic (g h : ℝ → ℝ) (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hrot : ∀ a b t, g (a * cos t - b * sin t) + h (a * sin t + b * cos t) = g a + h b) :
    ∃ c dg dh, (∀ a, g a = c * a ^ 2 + dg) ∧ (∀ b, h b = c * b ^ 2 + dh) := by
  have hc := rotation_condition g h hg hh hrot
  set c := deriv h 1 / 2 with hcdef
  have hgd : ∀ a, deriv g a = 2 * c * a := by
    intro a
    have := hc a 1
    rw [hcdef]
    linarith
  have h11 : deriv g 1 = deriv h 1 := by have := hc 1 1; linarith
  have hhd : ∀ b, deriv h b = 2 * c * b := by
    intro b
    have := hc 1 b
    rw [hcdef, ← h11]
    linarith
  obtain ⟨dg, hdg⟩ := quadratic_of_deriv g hg c hgd
  obtain ⟨dh, hdh⟩ := quadratic_of_deriv h hh c hhd
  exact ⟨c, dg, dh, hdg, hdh⟩

end ToE.ReplayIdentifications
