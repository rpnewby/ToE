import ReflectionSign

/-!
# The P17 reflection form under WOP850's typing of the transfer (G06, G07)

G06's next check asks whether the native transfer is symmetric with finitely many modes, and
for the signs of its eigenvalues. G07's asks for obligation (a) and that the WOP850 operator `T̂`
is the P17 reflection transfer. The admitted WOP850 theorem
(`toe:theorem:p1422-wop850-native-temporal-decay-rate-and-physical-ruler-obstruction-v1`) types
`T̂` as follows:
- it is normalised, positive and self-adjoint, with vacuum value 1;
- on the complement of the vacuum, `‖T̂ⁿ‖ ≤ (27/35)ⁿ`, regulator-volume-uniformly;
- spectral value 0 is allowed, typed as one-step extinction.

It does not give finitely many modes. A lattice transfer acts on an infinite-dimensional space
in general, so this file assumes no finiteness and no spectral theorem.

`Typing T Ω q` records these properties for a linear operator on any real inner product space:
- `T` is positive (hence symmetric);
- `Ω ≠ 0` is fixed by `T`;
- `‖T w‖ ≤ q ‖w‖` for every `w` orthogonal to `Ω`.

* `link_rp`, `sign_pos`: link reflection positivity holds, and every admissible sign η is
  positive. This is P17's obligation (b) with η = +1.
* `orth_invariant`, `pow_orth`, `decay`: `T` preserves the complement of the vacuum and
  contracts it, `‖Tⁿ w‖ ≤ qⁿ ‖w‖`.
* `eigen_bounds`: every non-vacuum eigenvalue lies in `[0, q]`. The signs are non-negative,
  and a zero eigenvalue is not excluded.
* `lift_orth`, `form_cluster`: for a history with no vacuum component, the reflection form with
  separation `c` is bounded by `q^c ‖lift‖²`. The reflection correlations cluster exponentially,
  at the WOP850 rate log(35/27) per step for `q = 27/35` (`wop850_cluster`).

Classification for G06 and G07: conditional derivation. Given the identification of P17's
reflection transfer with WOP850's `T̂` (still open), obligation (b) holds with η = +1. The
transfer is symmetric with non-negative spectrum, and the reflection form clusters at the
native rate. Finitely many modes is not supplied by WOP850 and is not needed here. A zero
eigenvalue still blocks a continuous calibration of that mode (`TimeGenerator.no_zero`).
-/

namespace ToE.WOP850Transfer

open ToE.ReflectionOperator ToE.ReflectionSign
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- WOP850's typing of a transfer: positive, a fixed vacuum, a contraction by `q` off it. -/
structure Typing (T : E →ₗ[ℝ] E) (Ω : E) (q : ℝ) : Prop where
  pos : T.IsPositive
  vac_ne : Ω ≠ 0
  vac : T Ω = Ω
  gap : ∀ w, ⟪Ω, w⟫ = 0 → ‖T w‖ ≤ q * ‖w‖

variable {T : E →ₗ[ℝ] E} {Ω : E} {q : ℝ}

/-- **Link reflection positivity holds (η = 1).** -/
theorem link_rp (h : Typing T Ω q) : SignRP T 1 :=
  (signRP_one_iff h.pos.isSymmetric).2 h.pos

/-- **Every admissible sign is positive.** -/
theorem sign_pos (h : Typing T Ω q) {η : ℝ} (hη : η ≠ 0) (hs : SignRP T η) : 0 < η :=
  (vacuum_fixes_sign h.pos.isSymmetric h.vac_ne h.vac hη hs).1

/-- The complement of the vacuum is invariant. -/
theorem orth_invariant (h : Typing T Ω q) {w : E} (hw : ⟪Ω, w⟫ = 0) : ⟪Ω, T w⟫ = 0 := by
  rw [← h.pos.isSymmetric Ω w, h.vac, hw]

theorem pow_orth (h : Typing T Ω q) (n : ℕ) {w : E} (hw : ⟪Ω, w⟫ = 0) :
    ⟪Ω, (T ^ n) w⟫ = 0 := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact orth_invariant h ih

/-- **Decay off the vacuum.** -/
theorem decay (h : Typing T Ω q) (hq : 0 ≤ q) (n : ℕ) {w : E} (hw : ⟪Ω, w⟫ = 0) :
    ‖(T ^ n) w‖ ≤ q ^ n * ‖w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    calc ‖T ((T ^ n) w)‖ ≤ q * ‖(T ^ n) w‖ := h.gap _ (pow_orth h n hw)
      _ ≤ q * (q ^ n * ‖w‖) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (n + 1) * ‖w‖ := by ring

/-- **Non-vacuum eigenvalues lie in `[0, q]`.** -/
theorem eigen_bounds (h : Typing T Ω q) {x : E} (hx : x ≠ 0) (hxo : ⟪Ω, x⟫ = 0) {μ : ℝ}
    (hμ : T x = μ • x) : 0 ≤ μ ∧ μ ≤ q := by
  refine ⟨by simpa using eigen_sign T (link_rp h) hx hμ, ?_⟩
  have g := h.gap x hxo
  rw [hμ, norm_smul, Real.norm_eq_abs] at g
  exact (le_abs_self μ).trans (le_of_mul_le_mul_right g (norm_pos_iff.2 hx))

/-- A history with no vacuum component lifts off the vacuum. -/
theorem lift_orth (h : Typing T Ω q) {N : ℕ} {v : Fin (N + 1) → E} (hv : ∀ s, ⟪Ω, v s⟫ = 0) :
    ⟪Ω, lift T v⟫ = 0 := by
  unfold lift
  rw [inner_sum]
  exact Finset.sum_eq_zero fun s _ => pow_orth h s (hv s)

/-- **The reflection form clusters exponentially in the separation.** -/
theorem form_cluster (h : Typing T Ω q) (hq : 0 ≤ q) (c N : ℕ) {v : Fin (N + 1) → E}
    (hv : ∀ s, ⟪Ω, v s⟫ = 0) : |form T c N v| ≤ q ^ c * ‖lift T v‖ ^ 2 := by
  rw [form_eq h.pos.isSymmetric]
  have hL := lift_orth h hv
  calc |⟪lift T v, (T ^ c) (lift T v)⟫| ≤ ‖lift T v‖ * ‖(T ^ c) (lift T v)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖lift T v‖ * (q ^ c * ‖lift T v‖) :=
        mul_le_mul_of_nonneg_left (decay h hq c hL) (norm_nonneg _)
    _ = q ^ c * ‖lift T v‖ ^ 2 := by ring

/-- **At WOP850's constant.** -/
theorem wop850_cluster (h : Typing T Ω (27 / 35)) (c N : ℕ) {v : Fin (N + 1) → E}
    (hv : ∀ s, ⟪Ω, v s⟫ = 0) : |form T c N v| ≤ (27 / 35 : ℝ) ^ c * ‖lift T v‖ ^ 2 :=
  form_cluster h (by norm_num) c N hv

end ToE.WOP850Transfer
