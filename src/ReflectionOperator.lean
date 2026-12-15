import Mathlib

/-!
# Reflection positivity for a symmetric transfer operator (G07, second unit)

`ReflectionPositivity` settled the P17 Step 8 positivity obligation for a transfer with finitely
many modes, mode by mode. This file proves the same statement for a symmetric linear operator
`T` on any real inner product space, with no spectral theorem and no finiteness assumption.

A positive-time history is a finite family of states `v 0, …, v N`, `v s` placed at time `s`.
The reflection form with separation offset `c` (`c = 0` through a time slice, `c = 1` through a
link) is `form T c N v = ∑ s, ∑ t, ⟪v s, T ^ (s + t + c) (v t)⟫`.

## Results

* `form_eq`: `form T c N v = ⟪w, T ^ c w⟫`, where `w = lift T v = ∑ s, T ^ s (v s)`.
* `even_rp`: every even offset gives a positive form, for every symmetric `T`; in particular
  reflection through a time slice (`site_rp`).
* `link_rp_iff`: reflection through a link is positive on every history iff `T` is a positive
  operator (`LinearMap.IsPositive`: symmetric with `0 ≤ ⟪T x, x⟫` for all `x`).
* `link_rp_fails`: a state with `⟪x, T x⟫ < 0` is a single-time history of negative norm.
* `odd_rp`: for a positive `T` every odd offset gives a positive form too.
* `apply_eq_zero_of_inner`: for a positive `T`, `⟪T x, x⟫ = 0` forces `T x = 0`.
* `link_null_iff`: for a positive `T`, a history has zero link norm iff `T` kills its lift, so
  the reconstructed physical space is the lifts modulo the kernel of `T`.

## Use with WOP850

The admitted EKOS theorem `toe:theorem:p1422-wop850-native-temporal-decay-rate-and-physical-ruler-obstruction-v1`
states that the normalised one-root transfer `T_hat` is a positive self-adjoint operator, with
vacuum value `1` and every non-vacuum spectral value in `[0, 27/35]`. With that as premise,
`link_rp_iff` gives reflection positivity of `T_hat` through links and slices, on all finite
real combinations of positive-time histories, and `link_null_iff` names its null histories.
Classification: conditional derivation; the premise is the admitted WOP850 statement, which is
not formalised here. Not shown: the binding of the physical cylinder amplitude to the
reflection-fixed reader (the other Step 8 obligation); that the WOP850 operator is the P17
reflection transfer; how the unresolved sign `η` enters; any physical identification.
-/

namespace ToE.ReflectionOperator

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The reflection form of a history `v 0, …, v N` with separation offset `c`. -/
def form (T : E →ₗ[ℝ] E) (c N : ℕ) (v : Fin (N + 1) → E) : ℝ :=
  ∑ s : Fin (N + 1), ∑ t : Fin (N + 1), ⟪v s, (T ^ ((s : ℕ) + t + c)) (v t)⟫

/-- The lift of a history: its states transported to time `0`. -/
def lift (T : E →ₗ[ℝ] E) {N : ℕ} (v : Fin (N + 1) → E) : E :=
  ∑ s : Fin (N + 1), (T ^ (s : ℕ)) (v s)

/-- **The reflection form is a single inner product.** -/
theorem form_eq {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (c N : ℕ) (v : Fin (N + 1) → E) :
    form T c N v = ⟪lift T v, (T ^ c) (lift T v)⟫ := by
  unfold form lift
  rw [map_sum, sum_inner]
  refine sum_congr rfl fun s _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [hT.pow s]
  congr 1
  rw [show (s : ℕ) + t + c = s + c + t by ring, pow_add, pow_add]
  rfl

/-- **Even offsets are always positive.** -/
theorem even_rp {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (m N : ℕ) (v : Fin (N + 1) → E) :
    0 ≤ form T (2 * m) N v := by
  rw [form_eq hT, two_mul, pow_add, Module.End.mul_apply, ← hT.pow m]
  exact real_inner_self_nonneg

/-- **Reflection through a time slice is always positive.** -/
theorem site_rp {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (N : ℕ) (v : Fin (N + 1) → E) :
    0 ≤ form T 0 N v := by
  simpa using even_rp hT 0 N v

/-- A single-time history has link norm `⟪x, T x⟫`. -/
theorem form_single (T : E →ₗ[ℝ] E) (x : E) : form T 1 0 (fun _ => x) = ⟪x, T x⟫ := by
  simp [form]

/-- **Reflection through a link is positive on every history iff `T` is positive.** -/
theorem link_rp_iff {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    (∀ N (v : Fin (N + 1) → E), 0 ≤ form T 1 N v) ↔ T.IsPositive := by
  constructor
  · intro h
    refine (LinearMap.isPositive_iff T).2 ⟨hT, fun x => ?_⟩
    have := h 0 (fun _ => x)
    rw [form_single] at this
    rwa [real_inner_comm]
  · intro hpos N v
    rw [form_eq hT, pow_one]
    exact hpos.inner_nonneg_right _

/-- **A state of negative link norm breaks reflection positivity** as a single-time history. -/
theorem link_rp_fails (T : E →ₗ[ℝ] E) {x : E} (hx : ⟪x, T x⟫ < 0) :
    form T 1 0 (fun _ => x) < 0 := by
  rwa [form_single]

/-- **Odd offsets are positive for a positive transfer.** -/
theorem odd_rp {T : E →ₗ[ℝ] E} (hpos : T.IsPositive) (m N : ℕ) (v : Fin (N + 1) → E) :
    0 ≤ form T (2 * m + 1) N v := by
  have hT := hpos.isSymmetric
  rw [form_eq hT, pow_add, pow_one, two_mul, pow_add, Module.End.mul_apply,
    Module.End.mul_apply, ← hT.pow m]
  have hc : (T ^ m) (T (lift T v)) = T ((T ^ m) (lift T v)) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']
  rw [hc]
  exact hpos.inner_nonneg_right _

/-- **A positive operator kills every vector of zero norm.** -/
theorem apply_eq_zero_of_inner {T : E →ₗ[ℝ] E} (hpos : T.IsPositive) {x : E}
    (hx : ⟪T x, x⟫ = 0) : T x = 0 := by
  have hT := hpos.isSymmetric
  set y := T x with hy
  set a := ⟪y, y⟫ with ha
  set b := ⟪T y, y⟫ with hb
  have hb0 : 0 ≤ b := hpos.inner_nonneg_left y
  have key : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b := by
    intro t
    have h := hpos.inner_nonneg_left (x + t • y)
    have h1 : ⟪T y, x⟫ = a := by rw [hT y x]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right] at h
    rw [hx, h1, ← hy] at h
    nlinarith [h]
  have hb1 : 0 < b + 1 := by linarith
  have h := key (-a / (b + 1))
  have h2 : 0 ≤ (b + 1) ^ 2 * (2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b) :=
    mul_nonneg (sq_nonneg _) h
  have h3 : (b + 1) ^ 2 * (2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b) =
      -(a ^ 2 * (b + 2)) := by
    field_simp
    ring
  rw [h3] at h2
  have ha0 : a = 0 := by nlinarith [sq_nonneg a]
  exact inner_self_eq_zero.1 ha0

/-- **Null histories.** For a positive transfer, a history has zero link norm iff the transfer
kills its lift. -/
theorem link_null_iff {T : E →ₗ[ℝ] E} (hpos : T.IsPositive) (N : ℕ) (v : Fin (N + 1) → E) :
    form T 1 N v = 0 ↔ T (lift T v) = 0 := by
  rw [form_eq hpos.isSymmetric, pow_one]
  constructor
  · intro h
    exact apply_eq_zero_of_inner hpos (by rwa [real_inner_comm])
  · intro h
    rw [h, inner_zero_right]

end ToE.ReflectionOperator
