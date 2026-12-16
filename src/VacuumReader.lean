import WOP850Transfer

/-!
# Under WOP850's typing the vacuum is the unique fixed reader, and cylinder amplitudes bind to it (G07)

P17's Step 8 leaves obligation (a): binding the physical cylinder amplitude to the
reflection-fixed reader. This file proves one precise reading of it, conditional on WOP850's
typing of the transfer (`WOP850Transfer.Typing`): `T` positive, `Ω ≠ 0` fixed, and `T`
contracting the complement of `Ω` by `q`, here with `0 ≤ q < 1`.

**Definitions:**
* The *vacuum reader* is the orthogonal projection onto the vacuum,
  `reader Ω x = (⟪Ω, x⟫ / ‖Ω‖²) Ω`.
* The *cylinder amplitude* of an observable `A` over `N` steps is `trace (A Tᴺ)`, the periodic
  (cylinder) contraction of `A` with `N` transfer steps.

**Results:**
* `fixed_unique`: every vector fixed by `T` is its own vacuum reading. So the fixed reader is
  unique up to scale, and it is the vacuum.
* `converge_bound`, `tendsto_reader`: `Tⁿ x` converges to the vacuum reading of `x`, with error
  at most `qⁿ ‖x − reader Ω x‖`.
* `corr_tendsto`: every correlation `⟪y, Tⁿ x⟫` converges to `⟪y, Ω⟫ ⟪Ω, x⟫ / ‖Ω‖²`.
* `cylinder_tendsto`: in finite dimension, `trace (A Tᴺ) → ⟪Ω, A Ω⟫ / ‖Ω‖²` for every
  observable `A`.
* `cylinder_norm_tendsto`, `cylinder_ratio_tendsto`: `trace Tᴺ → 1`, so the normalised
  cylinder expectation `trace (A Tᴺ) / trace Tᴺ` converges to the vacuum reader's expectation.
* `wop850_cylinder`: the same at WOP850's rate, `q = 27/35`.

Classification for G07: conditional derivation of obligation (a) in this reading, under
WOP850's typing. It still needs two identifications, both open:
* P17's reflection transfer with WOP850's `T̂`;
* P17's "reflection-fixed reader" with the vacuum projection.

The finite-dimensional hypothesis is used only for the trace. WOP850 does not supply it, and a
lattice transfer in infinite dimension needs a trace-class version.
-/

namespace ToE.VacuumReader

open ToE.WOP850Transfer Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →ₗ[ℝ] E} {Ω : E} {q : ℝ}

/-- The vacuum reader: orthogonal projection onto the vacuum. -/
noncomputable def reader (Ω : E) (x : E) : E := (⟪Ω, x⟫ / ‖Ω‖ ^ 2) • Ω

theorem inner_sub_reader (hΩ : Ω ≠ 0) (x : E) : ⟪Ω, x - reader Ω x⟫ = 0 := by
  have h2 : ‖Ω‖ ^ 2 ≠ 0 := by positivity
  rw [inner_sub_right, reader, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ h2, sub_self]

theorem pow_vac (h : Typing T Ω q) (n : ℕ) : (T ^ n) Ω = Ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, h.vac]

theorem pow_reader (h : Typing T Ω q) (n : ℕ) (x : E) : (T ^ n) (reader Ω x) = reader Ω x := by
  rw [reader, map_smul, pow_vac h]

/-- **`Tⁿ x` approaches its vacuum reading at rate `qⁿ`.** -/
theorem converge_bound (h : Typing T Ω q) (hq : 0 ≤ q) (n : ℕ) (x : E) :
    ‖(T ^ n) x - reader Ω x‖ ≤ q ^ n * ‖x - reader Ω x‖ := by
  have := decay h hq n (inner_sub_reader h.vac_ne x)
  rwa [map_sub, pow_reader h] at this

theorem tendsto_reader (h : Typing T Ω q) (hq0 : 0 ≤ q) (hq1 : q < 1) (x : E) :
    Tendsto (fun n => (T ^ n) x) atTop (𝓝 (reader Ω x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => converge_bound h hq0 n x) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖x - reader Ω x‖

/-- **The fixed reader is unique: every vector fixed by `T` is a multiple of the vacuum.** -/
theorem fixed_unique (h : Typing T Ω q) (hq1 : q < 1) {z : E} (hz : T z = z) :
    z = reader Ω z := by
  have hw := inner_sub_reader h.vac_ne z
  have hTw : T (z - reader Ω z) = z - reader Ω z := by
    have := pow_reader h 1 z
    rw [pow_one] at this
    rw [map_sub, hz, this]
  have g := h.gap _ hw
  rw [hTw] at g
  have hn : ‖z - reader Ω z‖ = 0 := by nlinarith [norm_nonneg (z - reader Ω z)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 hn))

/-- **Every correlation converges to the product of vacuum amplitudes.** -/
theorem corr_tendsto (h : Typing T Ω q) (hq0 : 0 ≤ q) (hq1 : q < 1) (x y : E) :
    Tendsto (fun n => ⟪y, (T ^ n) x⟫) atTop (𝓝 (⟪y, Ω⟫ * ⟪Ω, x⟫ / ‖Ω‖ ^ 2)) := by
  have := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := y)) (tendsto_reader h hq0 hq1 x)
  convert this using 2
  rw [reader, inner_smul_right]
  ring

variable [FiniteDimensional ℝ E]

/-- **The cylinder amplitude of every observable binds to the vacuum reader.** -/
theorem cylinder_tendsto (h : Typing T Ω q) (hq0 : 0 ≤ q) (hq1 : q < 1) (A : E →ₗ[ℝ] E) :
    Tendsto (fun N => LinearMap.trace ℝ E (A * T ^ N)) atTop (𝓝 (⟪Ω, A Ω⟫ / ‖Ω‖ ^ 2)) := by
  let b := stdOrthonormalBasis ℝ E
  have key : ∀ N : ℕ, LinearMap.trace ℝ E (A * T ^ N) = ∑ i, ⟪b i, A ((T ^ N) (b i))⟫ :=
    fun N => by rw [LinearMap.trace_eq_sum_inner _ b]; rfl
  have hval : ∑ i, ⟪b i, A (reader Ω (b i))⟫ = ⟪Ω, A Ω⟫ / ‖Ω‖ ^ 2 := by
    simp only [reader, map_smul, inner_smul_right]
    rw [← b.sum_inner_mul_inner Ω (A Ω), Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [key]
  rw [← hval]
  refine tendsto_finsetSum _ fun i _ => Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_const_nhds (x := b i)) ?_
  exact ((LinearMap.continuous_of_finiteDimensional A).tendsto _).comp
    (tendsto_reader h hq0 hq1 (b i))

/-- The cylinder partition function tends to 1. -/
theorem cylinder_norm_tendsto (h : Typing T Ω q) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun N => LinearMap.trace ℝ E (T ^ N)) atTop (𝓝 1) := by
  have := cylinder_tendsto h hq0 hq1 1
  have h2 : ‖Ω‖ ^ 2 ≠ 0 := by have := h.vac_ne; positivity
  simp only [one_mul, Module.End.one_apply, real_inner_self_eq_norm_sq, div_self h2] at this
  exact this

/-- **The normalised cylinder expectation converges to the vacuum reader's expectation.** -/
theorem cylinder_ratio_tendsto (h : Typing T Ω q) (hq0 : 0 ≤ q) (hq1 : q < 1) (A : E →ₗ[ℝ] E) :
    Tendsto (fun N => LinearMap.trace ℝ E (A * T ^ N) / LinearMap.trace ℝ E (T ^ N)) atTop
      (𝓝 (⟪Ω, A Ω⟫ / ‖Ω‖ ^ 2)) := by
  have := (cylinder_tendsto h hq0 hq1 A).div (cylinder_norm_tendsto h hq0 hq1) one_ne_zero
  rw [div_one] at this
  exact this

/-- **At WOP850's rate.** -/
theorem wop850_cylinder (h : Typing T Ω (27 / 35)) (A : E →ₗ[ℝ] E) :
    Tendsto (fun N => LinearMap.trace ℝ E (A * T ^ N) / LinearMap.trace ℝ E (T ^ N)) atTop
      (𝓝 (⟪Ω, A Ω⟫ / ‖Ω‖ ^ 2)) :=
  cylinder_ratio_tendsto h (by norm_num) (by norm_num) A

end ToE.VacuumReader
