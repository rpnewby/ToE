import VacuumReader

/-!
# The cylinder amplitude binds to the vacuum reader in infinite dimension (G07)

`VacuumReader.cylinder_ratio_tendsto` binds the normalised cylinder expectation
`trace (A Tᴺ) / trace Tᴺ` to the vacuum reader, but only in finite dimension, where the trace
always exists. A lattice transfer acts on an infinite-dimensional space, where it needs a
trace-class version. Mathlib has no theory of trace-class operators, so this module states the
trace-class hypothesis explicitly.

**Setting:**
* `E` is a real inner product space with a Hilbert basis `b`. `T` has WOP850's typing
  (`Typing T Ω q`) with `0 ≤ q < 1`. `A` is any bounded observable.
* **Hypothesis `hs`:** `∑ᵢ ‖T bᵢ‖ < ∞`. This is a standard sufficient condition for `T` to be
  trace class.
* **The cylinder amplitude** over `N + 1` steps is `∑ᵢ ⟪bᵢ, A Tᴺ⁺¹ bᵢ⟫`. At least one transfer
  step is needed, since the identity is not trace class in infinite dimension.

**Results:**
* `inner_vac_T`, `norm_reader_le`, `step_split`: `⟪Ω, T x⟫ = ⟪Ω, x⟫`; the vacuum reading of `x` is
  no longer than `T x`; and `Tᴺ⁺¹ x` is the vacuum reading of `x` plus `Tᴺ` applied to a vector
  orthogonal to the vacuum of length at most `2 ‖T x‖`.
* `summable_amplitude`, `amplitude_bound`: each cylinder amplitude is an absolutely convergent
  sum. It differs from `⟪Ω, A Ω⟫ / ‖Ω‖²` by at most `2 ‖A‖ qᴺ ∑ᵢ ‖T bᵢ‖`.
* `cylinder_tendsto_tc`: the amplitude converges to `⟪Ω, A Ω⟫ / ‖Ω‖²`.
* `cylinder_norm_tendsto_tc`, `cylinder_ratio_tendsto_tc`: the partition function
  `∑ᵢ ⟪bᵢ, Tᴺ⁺¹ bᵢ⟫` tends to 1, so the normalised cylinder expectation converges to the vacuum
  reader's expectation.

The limit does not depend on the basis.

Classification for G07: conditional derivation of obligation (a) in infinite dimension, under
WOP850's typing and the summability hypothesis. This answers the mathematical half of G06/G07's
next check. Both identifications (P17's transfer with `T̂`, P17's reader with the vacuum) stay
open premises.
-/

namespace ToE.TraceClassCylinder

open ToE.WOP850Transfer ToE.VacuumReader Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →ₗ[ℝ] E} {Ω : E} {q : ℝ}

/-- **The vacuum component is unchanged by the transfer.** -/
theorem inner_vac_T (h : Typing T Ω q) (x : E) : ⟪Ω, T x⟫ = ⟪Ω, x⟫ := by
  rw [← h.pos.isSymmetric Ω x, h.vac]

theorem T_reader (h : Typing T Ω q) (x : E) : T (reader Ω x) = reader Ω x := by
  simpa using pow_reader h 1 x

/-- **The vacuum reading of `x` is no longer than `T x`.** -/
theorem norm_reader_le (h : Typing T Ω q) (x : E) : ‖reader Ω x‖ ≤ ‖T x‖ := by
  have hΩ : 0 < ‖Ω‖ := norm_pos_iff.2 h.vac_ne
  have hc : |⟪Ω, x⟫| ≤ ‖Ω‖ * ‖T x‖ := by
    rw [← inner_vac_T h x]
    exact abs_real_inner_le_norm _ _
  rw [reader, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖Ω‖ ^ 2)]
  calc |⟪Ω, x⟫| / ‖Ω‖ ^ 2 * ‖Ω‖ ≤ ‖Ω‖ * ‖T x‖ / ‖Ω‖ ^ 2 * ‖Ω‖ := by gcongr
    _ = ‖T x‖ := by field_simp

theorem perp_rest (h : Typing T Ω q) (x : E) : ⟪Ω, T (x - reader Ω x)⟫ = 0 := by
  rw [inner_vac_T h]
  exact inner_sub_reader h.vac_ne x

theorem norm_rest_le (h : Typing T Ω q) (x : E) : ‖T (x - reader Ω x)‖ ≤ 2 * ‖T x‖ := by
  rw [map_sub, T_reader h]
  calc ‖T x - reader Ω x‖ ≤ ‖T x‖ + ‖reader Ω x‖ := norm_sub_le _ _
    _ ≤ ‖T x‖ + ‖T x‖ := by gcongr; exact norm_reader_le h x
    _ = 2 * ‖T x‖ := by ring

/-- **One step splits off the vacuum reading.** -/
theorem step_split (h : Typing T Ω q) (N : ℕ) (x : E) :
    (T ^ (N + 1)) x = reader Ω x + (T ^ N) (T (x - reader Ω x)) := by
  rw [pow_succ, Module.End.mul_apply, map_sub, T_reader h, map_sub, pow_reader h]
  abel

variable {ι : Type*} (b : HilbertBasis ι ℝ E)

theorem norm_basis (i : ι) : ‖b i‖ = 1 := b.orthonormal.1 i

/-- The vacuum part of the cylinder amplitude, term by term. -/
noncomputable def vacTerm (A : E →L[ℝ] E) (Ω : E) (i : ι) : ℝ := ⟪b i, A (reader Ω (b i))⟫

/-- The remainder of the cylinder amplitude, term by term. -/
noncomputable def restTerm (T : E →ₗ[ℝ] E) (A : E →L[ℝ] E) (Ω : E) (N : ℕ) (i : ι) : ℝ :=
  ⟪b i, A ((T ^ N) (T (b i - reader Ω (b i))))⟫

theorem amplitude_split (h : Typing T Ω q) (A : E →L[ℝ] E) (N : ℕ) (i : ι) :
    ⟪b i, A ((T ^ (N + 1)) (b i))⟫ = vacTerm b A Ω i + restTerm b T A Ω N i := by
  rw [step_split h, map_add, inner_add_right]
  rfl

theorem vacTerm_bound (h : Typing T Ω q) (A : E →L[ℝ] E) (i : ι) :
    ‖vacTerm b A Ω i‖ ≤ ‖A‖ * ‖T (b i)‖ := by
  calc ‖vacTerm b A Ω i‖ ≤ ‖b i‖ * ‖A (reader Ω (b i))‖ := by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
    _ ≤ 1 * (‖A‖ * ‖reader Ω (b i)‖) := by rw [norm_basis]; gcongr; exact A.le_opNorm _
    _ ≤ ‖A‖ * ‖T (b i)‖ := by rw [one_mul]; gcongr; exact norm_reader_le h _

theorem restTerm_bound (h : Typing T Ω q) (hq : 0 ≤ q) (A : E →L[ℝ] E) (N : ℕ) (i : ι) :
    ‖restTerm b T A Ω N i‖ ≤ ‖A‖ * (q ^ N * (2 * ‖T (b i)‖)) := by
  calc ‖restTerm b T A Ω N i‖ ≤ ‖b i‖ * ‖A ((T ^ N) (T (b i - reader Ω (b i))))‖ := by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
    _ ≤ 1 * (‖A‖ * ‖(T ^ N) (T (b i - reader Ω (b i)))‖) := by
        rw [norm_basis]; gcongr; exact A.le_opNorm _
    _ ≤ ‖A‖ * (q ^ N * ‖T (b i - reader Ω (b i))‖) := by
        rw [one_mul]; gcongr; exact decay h hq N (perp_rest h _)
    _ ≤ ‖A‖ * (q ^ N * (2 * ‖T (b i)‖)) := by gcongr; exact norm_rest_le h _

theorem vac_sum (A : E →L[ℝ] E) :
    ∑' i, vacTerm b A Ω i = ⟪Ω, A Ω⟫ / ‖Ω‖ ^ 2 := by
  have : (fun i => vacTerm b A Ω i) = fun i => ⟪Ω, b i⟫ * ⟪b i, A Ω⟫ / ‖Ω‖ ^ 2 := by
    funext i
    simp only [vacTerm, reader, map_smul, inner_smul_right]
    ring
  rw [this, tsum_div_const, b.tsum_inner_mul_inner]

variable {b}

/-- **Each cylinder amplitude is an absolutely convergent sum.** -/
theorem summable_amplitude (h : Typing T Ω q) (hq : 0 ≤ q) (hs : Summable fun i => ‖T (b i)‖)
    (A : E →L[ℝ] E) (N : ℕ) : Summable fun i => ⟪b i, A ((T ^ (N + 1)) (b i))⟫ := by
  have h1 : Summable (vacTerm b A Ω) :=
    Summable.of_norm_bounded (hs.mul_left ‖A‖) (vacTerm_bound b h A)
  have h2 : Summable (restTerm b T A Ω N) :=
    Summable.of_norm_bounded (((hs.mul_left 2).mul_left (q ^ N)).mul_left ‖A‖)
      (restTerm_bound b h hq A N)
  simpa only [amplitude_split b h] using h1.add h2

/-- **The amplitude is within `2 ‖A‖ qᴺ ∑ ‖T bᵢ‖` of the vacuum expectation.** -/
theorem amplitude_bound (h : Typing T Ω q) (hq : 0 ≤ q) (hs : Summable fun i => ‖T (b i)‖)
    (A : E →L[ℝ] E) (N : ℕ) :
    ‖(∑' i, ⟪b i, A ((T ^ (N + 1)) (b i))⟫) - ⟪Ω, A Ω⟫ / ‖Ω‖ ^ 2‖ ≤
      ‖A‖ * (q ^ N * (2 * ∑' i, ‖T (b i)‖)) := by
  have h1 : Summable (vacTerm b A Ω) :=
    Summable.of_norm_bounded (hs.mul_left ‖A‖) (vacTerm_bound b h A)
  have hH : HasSum (fun i => ‖A‖ * (q ^ N * (2 * ‖T (b i)‖)))
      (‖A‖ * (q ^ N * (2 * ∑' i, ‖T (b i)‖))) :=
    ((hs.hasSum.mul_left 2).mul_left (q ^ N)).mul_left ‖A‖
  have h2 : Summable (restTerm b T A Ω N) :=
    Summable.of_norm_bounded hH.summable (restTerm_bound b h hq A N)
  simp only [amplitude_split b h]
  rw [h1.tsum_add h2, vac_sum b, add_sub_cancel_left]
  exact tsum_of_norm_bounded hH (restTerm_bound b h hq A N)

/-- **The cylinder amplitude binds to the vacuum reader, in any dimension.** -/
theorem cylinder_tendsto_tc (h : Typing T Ω q) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hs : Summable fun i => ‖T (b i)‖) (A : E →L[ℝ] E) :
    Tendsto (fun N => ∑' i, ⟪b i, A ((T ^ (N + 1)) (b i))⟫) atTop
      (𝓝 (⟪Ω, A Ω⟫ / ‖Ω‖ ^ 2)) := by
  have hb : Tendsto (fun N : ℕ => ‖A‖ * (q ^ N * (2 * ∑' i, ‖T (b i)‖))) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const
      (2 * ∑' i, ‖T (b i)‖)).const_mul ‖A‖
    simpa using this
  have hz : Tendsto (fun N => (∑' i, ⟪b i, A ((T ^ (N + 1)) (b i))⟫) - ⟪Ω, A Ω⟫ / ‖Ω‖ ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero_norm (amplitude_bound h hq0 hs A) hb
  have := hz.add_const (⟪Ω, A Ω⟫ / ‖Ω‖ ^ 2)
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- The cylinder partition function tends to 1. -/
theorem cylinder_norm_tendsto_tc (h : Typing T Ω q) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hs : Summable fun i => ‖T (b i)‖) :
    Tendsto (fun N => ∑' i, ⟪b i, (T ^ (N + 1)) (b i)⟫) atTop (𝓝 1) := by
  have := cylinder_tendsto_tc h hq0 hq1 hs (ContinuousLinearMap.id ℝ E)
  have h2 : ‖Ω‖ ^ 2 ≠ 0 := by have := h.vac_ne; positivity
  simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, div_self h2] using this

/-- **The normalised cylinder expectation converges to the vacuum reader's, in any dimension.** -/
theorem cylinder_ratio_tendsto_tc (h : Typing T Ω q) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hs : Summable fun i => ‖T (b i)‖) (A : E →L[ℝ] E) :
    Tendsto (fun N => (∑' i, ⟪b i, A ((T ^ (N + 1)) (b i))⟫) /
      ∑' i, ⟪b i, (T ^ (N + 1)) (b i)⟫) atTop (𝓝 (⟪Ω, A Ω⟫ / ‖Ω‖ ^ 2)) := by
  have := (cylinder_tendsto_tc h hq0 hq1 hs A).div (cylinder_norm_tendsto_tc h hq0 hq1 hs)
    one_ne_zero
  rwa [div_one] at this

end ToE.TraceClassCylinder
