import ReflectionOperator

/-!
# The reflection sign η and the signs of the transfer spectrum (G07)

P17's Step 8 leaves a sign `η` unresolved: the physical norm of a positive-time history is
`η` times the reflection form through a link. `ReflectionOperator` settles `η = 1`: the link form
is positive on every history iff the symmetric transfer `T` is a positive operator. This file
settles every `η ≠ 0`, with no spectral theorem and no finiteness assumption.

`SignRP T η` says `0 ≤ η · form T 1 N v` for every positive-time history `v`.

* `signRP_pos_iff`, `signRP_neg_iff`: only the sign of `η` matters.
* `signRP_one_iff`: `η = 1` works iff `T` is positive (`ReflectionOperator.link_rp_iff`).
* `signRP_neg_one_iff`: `η = −1` works iff `−T` is positive.
* `exists_sign_iff`: some `η ≠ 0` works iff `T` or `−T` is positive, that is, iff the quadratic
  form `⟪x, T x⟫` has one sign.
* `no_sign_of_mixed`: a state of positive and a state of negative `⟪x, T x⟫` rule out every
  `η ≠ 0`.
* `eigen_sign`: when some `η ≠ 0` works, every eigenvalue `μ` of `T` satisfies `0 ≤ η μ`, so `η`
  fixes the sign of the whole spectrum.
* `zero_signRP`: for the zero transfer every `η` works, so uniqueness needs `T ≠ 0`.
* `sign_unique`, `sign_unique_of_ne_zero`: once `⟪x, T x⟫ ≠ 0` for some `x` (for a symmetric
  transfer, iff `T ≠ 0`, `exists_quad_ne_zero`), any two admissible `η` have the same sign.
* `vacuum_fixes_sign`: a vacuum (a nonzero `Ω` with `T Ω = Ω`) forces `η > 0`, and then `T` is
  positive.

Classification for G07: exact reduction. The sign `η` is not a free choice: it is determined by
a nonzero transfer up to positive scale (every `η` works for `T = 0`), it exists only when the transfer's quadratic form has one
sign, and a transfer with vacuum value `1` (as the admitted WOP850 statement gives for `T_hat`)
forces `η = +1` and a non-negative spectrum. Not shown: that the WOP850 operator is the P17
reflection transfer, or obligation (a), the binding of the physical cylinder amplitude to the
reflection-fixed reader.
-/

namespace ToE.ReflectionSign

open ToE.ReflectionOperator
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflection positivity through a link with sign `η`. -/
def SignRP (T : E →ₗ[ℝ] E) (η : ℝ) : Prop := ∀ N (v : Fin (N + 1) → E), 0 ≤ η * form T 1 N v

theorem signRP_pos_iff (T : E →ₗ[ℝ] E) {η : ℝ} (hη : 0 < η) : SignRP T η ↔ SignRP T 1 := by
  constructor <;> intro h N v
  · rw [one_mul]; exact (mul_nonneg_iff_of_pos_left hη).1 (h N v)
  · have := h N v; rw [one_mul] at this; exact mul_nonneg hη.le this

theorem signRP_neg_iff (T : E →ₗ[ℝ] E) {η : ℝ} (hη : η < 0) :
    SignRP T η ↔ SignRP T (-1) := by
  constructor <;> intro h N v <;> have := h N v <;> nlinarith

theorem signRP_one_iff {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) : SignRP T 1 ↔ T.IsPositive := by
  rw [← link_rp_iff hT]
  exact ⟨fun h N v => by simpa using h N v, fun h N v => by simpa using h N v⟩

theorem neg_isSymmetric {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) : (-T).IsSymmetric := fun x y => by
  simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hT x y]

theorem signRP_neg_one_iff {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    SignRP T (-1) ↔ (-T).IsPositive := by
  constructor
  · intro h
    refine (LinearMap.isPositive_iff (-T)).2 ⟨neg_isSymmetric hT, fun x => ?_⟩
    have := h 0 (fun _ => x)
    rw [form_single] at this
    simp only [LinearMap.neg_apply, inner_neg_left]
    rw [real_inner_comm]
    linarith
  · intro hneg N v
    rw [form_eq hT, pow_one]
    have := hneg.inner_nonneg_right (lift T v)
    simp only [LinearMap.neg_apply, inner_neg_right] at this
    linarith

/-- **Some sign works iff the transfer's quadratic form has one sign.** -/
theorem exists_sign_iff {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    (∃ η : ℝ, η ≠ 0 ∧ SignRP T η) ↔ T.IsPositive ∨ (-T).IsPositive := by
  constructor
  · rintro ⟨η, hη, h⟩
    rcases lt_or_gt_of_ne hη with hn | hp
    · exact Or.inr ((signRP_neg_one_iff hT).1 ((signRP_neg_iff T hn).1 h))
    · exact Or.inl ((signRP_one_iff hT).1 ((signRP_pos_iff T hp).1 h))
  · rintro (h | h)
    · exact ⟨1, one_ne_zero, (signRP_one_iff hT).2 h⟩
    · exact ⟨-1, by norm_num, (signRP_neg_one_iff hT).2 h⟩

/-- **Mixed signs rule out every sign.** -/
theorem no_sign_of_mixed (T : E →ₗ[ℝ] E) {x y : E} (hx : 0 < ⟪x, T x⟫) (hy : ⟪y, T y⟫ < 0)
    {η : ℝ} (hη : η ≠ 0) : ¬ SignRP T η := by
  intro h
  rcases lt_or_gt_of_ne hη with hn | hp
  · have := h 0 (fun _ => x)
    rw [form_single] at this
    nlinarith [mul_neg_of_neg_of_pos hn hx]
  · have := h 0 (fun _ => y)
    rw [form_single] at this
    nlinarith [mul_neg_of_pos_of_neg hp hy]

/-- **The sign fixes the sign of every eigenvalue.** -/
theorem eigen_sign (T : E →ₗ[ℝ] E) {η μ : ℝ} (h : SignRP T η) {x : E} (hx : x ≠ 0)
    (hμ : T x = μ • x) : 0 ≤ η * μ := by
  have := h 0 (fun _ => x)
  rw [form_single, hμ, real_inner_smul_right, real_inner_self_eq_norm_sq, ← mul_assoc] at this
  exact (mul_nonneg_iff_of_pos_right (pow_pos (norm_pos_iff.2 hx) 2)).1 this

/-- **A vacuum fixes the sign: `η > 0`, and the transfer is positive.** -/
theorem vacuum_fixes_sign {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {Ω : E} (hΩ : Ω ≠ 0)
    (hv : T Ω = Ω) {η : ℝ} (hη : η ≠ 0) (h : SignRP T η) : 0 < η ∧ T.IsPositive := by
  have h1 : 0 ≤ η * 1 := eigen_sign T h hΩ (by rw [hv, one_smul])
  have hp : 0 < η := lt_of_le_of_ne (by simpa using h1) (Ne.symm hη)
  exact ⟨hp, (signRP_one_iff hT).1 ((signRP_pos_iff T hp).1 h)⟩

/-- For the zero transfer every sign works: the link form vanishes. -/
theorem zero_signRP (η : ℝ) : SignRP (0 : E →ₗ[ℝ] E) η := by
  intro N v
  rw [form_eq (T := (0 : E →ₗ[ℝ] E)) (fun x y => by simp), pow_one]
  simp

/-- **The sign is unique once the quadratic form is nonzero somewhere.** -/
theorem sign_unique (T : E →ₗ[ℝ] E) {x : E} (hx : ⟪x, T x⟫ ≠ 0) {η η' : ℝ} (hη : η ≠ 0)
    (hη' : η' ≠ 0) (h : SignRP T η) (h' : SignRP T η') : 0 < η * η' := by
  have a := h 0 (fun _ => x)
  have b := h' 0 (fun _ => x)
  rw [form_single] at a b
  have ha : 0 < η * ⟪x, T x⟫ := lt_of_le_of_ne a (Ne.symm (mul_ne_zero hη hx))
  have hb : 0 < η' * ⟪x, T x⟫ := lt_of_le_of_ne b (Ne.symm (mul_ne_zero hη' hx))
  have hq : 0 < ⟪x, T x⟫ * ⟪x, T x⟫ := mul_self_pos.2 hx
  by_contra hc
  have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hq.le
  nlinarith [mul_pos ha hb]

/-- A nonzero symmetric transfer has a state of nonzero quadratic form (polarisation). -/
theorem exists_quad_ne_zero {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (h0 : T ≠ 0) :
    ∃ x : E, ⟪x, T x⟫ ≠ 0 := by
  by_contra hc0
  have hc : ∀ x : E, ⟪x, T x⟫ = 0 := fun x => by_contra fun hx => hc0 ⟨x, hx⟩
  have key : ∀ x y : E, ⟪x, T y⟫ = 0 := fun x y => by
    have h1 := hc (x + y)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hc x, hc y] at h1
    have e : ⟪y, T x⟫ = ⟪x, T y⟫ := by rw [← hT y x]; exact real_inner_comm _ _
    linarith
  refine h0 (LinearMap.ext fun y => ?_)
  rw [LinearMap.zero_apply]
  exact inner_self_eq_zero.1 (key (T y) y)

/-- **For a nonzero symmetric transfer, the transfer fixes the sign of `η`.** -/
theorem sign_unique_of_ne_zero {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (h0 : T ≠ 0) {η η' : ℝ}
    (hη : η ≠ 0) (hη' : η' ≠ 0) (h : SignRP T η) (h' : SignRP T η') : 0 < η * η' := by
  obtain ⟨x, hx⟩ := exists_quad_ne_zero hT h0
  exact sign_unique T hx hη hη' h h'

end ToE.ReflectionSign
