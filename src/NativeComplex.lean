import Mathlib
import LastingDynamics

/-!
# A native complex structure from the lasting coupling, its symmetry, and the `n = 4` test

Everything here is over ℝ. No complex Hilbert space and no SU(3) is assumed: complex numbers
enter only as coordinates for a real-linear `J` with `J² = -1` that is built from the native
coupling `τσ` (`SpineJoin.tau`), and as names for matrices acting through that `J`.

## 1. A complex structure from any skew operator (`section General`)

For a skew `T` (`⟪T x, x⟫ = 0`) on a finite-dimensional real inner product space, `T²` is
symmetric with spectrum `≤ 0` (`spec_nonpos`). `fc φ` is the polynomial in `T²` that agrees with
`φ` on that spectrum (Lagrange interpolation; `fc_eigen`, `fc_mul`, `fc_congr`, `fc_symm`,
`comm_fc`). With it:

* `proj` (projection onto `range T`): `T_proj`, `proj_range`, `proj_ker`, `range_proj`.
* `polarJ = T (-T²)^{-1/2}` (the polar part): skew (`cs_skew`), commutes with `T` (`cs_comm_T`),
  `J² = -1` on `range T` (`cs_range`), `0` on `ker T` (`cs_ker`), a burden isometry on
  `range T` (`cs_norm`), and commutes with everything that commutes with `T` (`cs_comm`).
* `absT = (-T²)^{1/2}`: `polar_decomp` (`T = J |T|`), `absT_eigen` (it acts on each eigenvector
  of `T²` by the frequency `√(-μ)`).
* `commutant_iff`: `U` commutes with `T` iff it commutes with `J` and with `|T|`: complex-linear
  and preserving every frequency eigenspace (on isometries: a product of unitary groups, one per
  frequency).
* Canonical but not unique: `two_frequencies` (two distinct frequencies give a different complex
  structure built from `T`, neither `J` nor `-J`); `polarJ_single` (one frequency `ω`:
  `J = T/ω`).

## 2. The spine (`section Spine`)

`spine_J_ne_zero_iff`: the native `J` is nonzero iff σ is not an involution;
`native_complex_iff_lasting`: a native complex structure exists iff lasting motion exists
(`LastingDynamics.spine_lasting_iff`).

## 3. Order-3 relative permutations (`section Order3`)

For `σ³ = 1`: `Tσ_cube` (`(τσ)³ = -3 τσ`), `spec_order3` (spectrum `⊆ {0, -3}`),
`polarJ_order3` (`J = τσ/√3`, a single frequency `√3`), `order3_commutant` (commuting with `τσ`
is commuting with `J`), and `finrank_range_order3`:
`3 · dim range(τσ) + 2 f² = 2 n²` (`f` = fixed points of σ), proved by the trace of the range
projection `-(τσ)²/3` (`trace_Aσ`: the trace of the relabelling is `f²`).

## 4. Complex frames (`section Frame`)

For `J` skew with an orthonormal complex frame (`IsFrame`) spanning `range J`
(`span_of_finrank`), `act W` (identity on `ker J`, the matrix `W` in the frame on `range J`)
gives `frame_unitary`: `W ↦ act W` is an injective homomorphism from `U(d)` onto the burden
isometries commuting with `J` and fixing `ker J`. `entry_zero`, `inner_act`: how a constraint
vector seeing one frame line restricts `W`; `unitary_block`: row-block-diagonal unitaries are
block diagonal.

## 5. `n = 4`, σ = (0 1 2) with one fixed point (`section N4`)

* `finrank_range4`: the lasting sector is 10-dimensional (ℂ⁵); `frame4`: an explicit frame
  (integer vectors checked by `decide +kernel`); `n4_U5`: the burden isometries commuting with
  `τσ` and fixing its kernel are exactly `U(5)`.
* `rows_iff`, `rows_unitary`: the row constraint leaves `U(1) × U(4)` (the line `e₀ ∝ r₀ - r₁`).
* `cols_iff`, `cols_unitary`: the column constraint leaves `U(1) × U(4)` (another line,
  `e₁ ∝ c₀ - c₁`, orthogonal to the first).
* `rows_cols_unitary`: both, each kept: `U(1) × U(1) × U(3)`.
* `joint_iff`, `joint_unitary`: the joint direction space of `K` (row and column sums zero
  together) leaves `U(2) × U(3)`.
* `cone_fixed_U2`: a `U(2)` on the two constraint lines fixes every point of `K`;
  `act_ω3`, `cone_ω3`: the cube-root element `ω · 1` is the relabelling `A` and maps `K` to `K`.
  So the stabiliser of `K` contains `U(2) × ℤ₃` (`ℤ₃` the scalar cube roots on `ℂ³`). That it is
  exactly this is computed, not proved here.

## Assumptions

σ (a non-involution, here of order 3 with one fixed point on 4 points) is extra data: the six
conditions do not supply it (`SpineInterface`). The `U(N)` symmetries live on the linear span of
the lasting sector; the closure constraints and the cone cut them down as listed.
-/

namespace ToE.NativeComplex

open scoped InnerProductSpace
open Polynomial Module

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A skew operator: `⟪T x, x⟫ = 0` for every `x`. -/
def Skew (T : E →ₗ[ℝ] E) : Prop := ∀ x, ⟪T x, x⟫_ℝ = 0

variable {T : E →ₗ[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem skew_adj (hT : Skew T) (x y : E) : ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ := by
  have h := hT (x + y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hT x, hT y,
    real_inner_comm x (T y)] at h
  linarith

omit [FiniteDimensional ℝ E] in
theorem sq_symm (hT : Skew T) : (T * T).IsSymmetric := fun x y => by
  rw [Module.End.mul_apply, Module.End.mul_apply, skew_adj hT, skew_adj hT, neg_neg]

omit [FiniteDimensional ℝ E] in
theorem sq_inner (hT : Skew T) (x : E) : ⟪(T * T) x, x⟫_ℝ = -⟪T x, T x⟫_ℝ := by
  rw [Module.End.mul_apply, skew_adj hT]

/-- The eigenvalues of `T²`, listed with multiplicity in an orthonormal eigenbasis. -/
noncomputable def eig (hT : Skew T) : Fin (finrank ℝ E) → ℝ := (sq_symm hT).eigenvalues rfl

/-- The orthonormal eigenbasis of `T²`. -/
noncomputable def ebasis (hT : Skew T) : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E :=
  (sq_symm hT).eigenvectorBasis rfl

theorem sq_ebasis (hT : Skew T) (i : Fin (finrank ℝ E)) :
    (T * T) (ebasis hT i) = eig hT i • ebasis hT i := by
  simp [ebasis, eig, (sq_symm hT).apply_eigenvectorBasis]

/-- The spectrum of `T²` as a finite set of reals. -/
noncomputable def spec (hT : Skew T) : Finset ℝ := Finset.univ.image (eig hT)

theorem eig_mem (hT : Skew T) (i) : eig hT i ∈ spec hT := Finset.mem_image_of_mem _ (by simp)

omit [FiniteDimensional ℝ E] in
theorem aeval_eigen (S : E →ₗ[ℝ] E) {v : E} {μ : ℝ} (hv : S v = μ • v) (p : ℝ[X]) :
    aeval S p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 hv, h0⟩

theorem aeval_eq_zero (hT : Skew T) {p : ℝ[X]} (hp : ∀ μ ∈ spec hT, p.eval μ = 0) :
    aeval (T * T) p = 0 := by
  apply (ebasis hT).toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis, aeval_eigen _ (sq_ebasis hT i), hp _ (eig_mem hT i)]
  simp

omit [FiniteDimensional ℝ E] in
theorem comm_aeval {U S : E →ₗ[ℝ] E} (h : U * S = S * U) (p : ℝ[X]) :
    U * aeval S p = aeval S p * U := by
  have hc : Commute U S := h
  have : Commute U (aeval S p) := by
    induction p using Polynomial.induction_on with
    | C a => rw [aeval_C]; exact (Algebra.commutes a U).symm
    | add p q hp hq => simp only [map_add]; exact hp.add_right hq
    | monomial n a _ =>
      simp only [map_mul, map_pow, aeval_C, aeval_X]
      exact Commute.mul_right (Algebra.commutes a U).symm (hc.pow_right _)
  exact this

/-- Functional calculus of `T²`: the polynomial in `T²` that agrees with `φ` on its spectrum. -/
noncomputable def fc (hT : Skew T) (φ : ℝ → ℝ) : E →ₗ[ℝ] E :=
  aeval (T * T) (Lagrange.interpolate (spec hT) id φ)

theorem eval_interp (hT : Skew T) (φ : ℝ → ℝ) {μ : ℝ} (hμ : μ ∈ spec hT) :
    (Lagrange.interpolate (spec hT) id φ).eval μ = φ μ :=
  Lagrange.eval_interpolate_at_node φ (Set.injOn_id _) hμ

theorem fc_eq_aeval (hT : Skew T) {φ : ℝ → ℝ} {p : ℝ[X]} (h : ∀ μ ∈ spec hT, p.eval μ = φ μ) :
    fc hT φ = aeval (T * T) p := by
  rw [fc, ← sub_eq_zero, ← map_sub]
  exact aeval_eq_zero hT fun μ hμ => by rw [eval_sub, eval_interp hT φ hμ, h μ hμ, sub_self]

theorem fc_congr (hT : Skew T) {φ ψ : ℝ → ℝ} (h : ∀ μ ∈ spec hT, φ μ = ψ μ) :
    fc hT φ = fc hT ψ :=
  fc_eq_aeval hT fun μ hμ => by rw [eval_interp hT ψ hμ, h μ hμ]

theorem fc_mul (hT : Skew T) (φ ψ : ℝ → ℝ) :
    fc hT (fun μ => φ μ * ψ μ) = fc hT φ * fc hT ψ := by
  rw [fc_eq_aeval hT (p := Lagrange.interpolate (spec hT) id φ *
    Lagrange.interpolate (spec hT) id ψ), map_mul]
  · rfl
  · intro μ hμ; rw [eval_mul, eval_interp hT φ hμ, eval_interp hT ψ hμ]

theorem fc_id (hT : Skew T) : fc hT id = T * T := by
  rw [fc_eq_aeval hT (p := X) fun μ _ => by simp, aeval_X]

theorem fc_const (hT : Skew T) (c : ℝ) : fc hT (fun _ => c) = c • 1 := by
  rw [fc_eq_aeval hT (p := C c) fun μ _ => by simp, aeval_C]; rfl

theorem fc_smul (hT : Skew T) (c : ℝ) (φ : ℝ → ℝ) : fc hT (fun μ => c * φ μ) = c • fc hT φ := by
  rw [fc_mul hT (fun _ => c) φ, fc_const, smul_mul_assoc, one_mul]

theorem fc_sub (hT : Skew T) (φ ψ : ℝ → ℝ) :
    fc hT (fun μ => φ μ - ψ μ) = fc hT φ - fc hT ψ := by
  rw [fc_eq_aeval hT (p := Lagrange.interpolate (spec hT) id φ -
    Lagrange.interpolate (spec hT) id ψ), map_sub]
  · rfl
  · intro μ hμ; rw [eval_sub, eval_interp hT φ hμ, eval_interp hT ψ hμ]

theorem fc_eigen (hT : Skew T) (φ : ℝ → ℝ) {v : E} {μ : ℝ} (hv : (T * T) v = μ • v)
    (hμ : μ ∈ spec hT) : fc hT φ v = φ μ • v := by
  rw [fc, aeval_eigen _ hv, eval_interp hT φ hμ]

theorem comm_fc (hT : Skew T) {U : E →ₗ[ℝ] E} (hU : U * T = T * U) (φ : ℝ → ℝ) :
    U * fc hT φ = fc hT φ * U :=
  comm_aeval (by rw [← mul_assoc, hU, mul_assoc, hU, mul_assoc]) _

theorem T_fc (hT : Skew T) (φ : ℝ → ℝ) : T * fc hT φ = fc hT φ * T := comm_fc hT rfl φ

theorem fc_symm (hT : Skew T) (φ : ℝ → ℝ) : (fc hT φ).IsSymmetric := by
  intro x y
  rw [fc, aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [((sq_symm hT).pow i) x y]

/-- Every eigenvalue of `T²` is in the listed spectrum. -/
theorem mem_spec (hT : Skew T) {v : E} (hv0 : v ≠ 0) {μ : ℝ} (hv : (T * T) v = μ • v) :
    μ ∈ spec hT := by
  by_contra hμ
  apply hv0
  have hc : ∀ i, ⟪ebasis hT i, v⟫_ℝ = 0 := by
    intro i
    have h1 : ⟪(T * T) (ebasis hT i), v⟫_ℝ = ⟪ebasis hT i, (T * T) v⟫_ℝ := sq_symm hT _ _
    rw [sq_ebasis, hv, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h1
    have hne : eig hT i ≠ μ := fun h => hμ (h ▸ eig_mem hT i)
    have : (eig hT i - μ) * ⟪ebasis hT i, v⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  rw [← (ebasis hT).sum_repr' v]
  simp [hc]

theorem spec_nonpos (hT : Skew T) {μ : ℝ} (hμ : μ ∈ spec hT) : μ ≤ 0 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hμ
  have h := sq_inner hT (ebasis hT i)
  rw [sq_ebasis, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    (ebasis hT).orthonormal.1 i] at h
  nlinarith [real_inner_self_nonneg (x := T (ebasis hT i))]

/-! ### The range projection and complex structures built from `T` -/

/-- Indicator of the nonzero part of the spectrum. -/
noncomputable def ind (μ : ℝ) : ℝ := if μ = 0 then 0 else 1

theorem ind_eq (μ : ℝ) : ind μ = μ⁻¹ * μ := by
  unfold ind; split_ifs with h <;> simp [h]

/-- The orthogonal projection onto `range T`, as a polynomial in `T²`. -/
noncomputable def proj (hT : Skew T) : E →ₗ[ℝ] E := fc hT ind

theorem fc_zero (hT : Skew T) : fc hT (fun _ => 0) = 0 := by rw [fc_const, zero_smul]

theorem fc_one (hT : Skew T) : fc hT (fun _ => 1) = 1 := by rw [fc_const, one_smul]

theorem T_proj (hT : Skew T) : T * proj hT = T := by
  have hS : (T * T) * (1 - proj hT) = 0 := by
    rw [← fc_id hT, ← fc_one hT, proj, ← fc_sub, ← fc_mul, ← fc_zero hT]
    refine fc_congr hT fun μ _ => ?_
    unfold ind; split_ifs with h <;> simp [h]
  refine LinearMap.ext fun x => ?_
  have h0 : (T * T) (x - proj hT x) = 0 := by
    have := congrArg (fun F => F x) hS
    simpa [Module.End.mul_apply, LinearMap.sub_apply] using this
  have h1 : ⟪T (x - proj hT x), T (x - proj hT x)⟫_ℝ = 0 := by
    rw [← neg_eq_zero, ← sq_inner hT, h0, inner_zero_left]
  have h2 := inner_self_eq_zero.1 h1
  rw [map_sub, sub_eq_zero] at h2
  exact h2.symm

theorem proj_range (hT : Skew T) {x : E} (hx : x ∈ LinearMap.range T) : proj hT x = x := by
  obtain ⟨y, rfl⟩ := hx
  have := congrArg (fun F => F y) (T_fc hT ind)
  simp only [Module.End.mul_apply] at this
  rw [proj, ← this, ← Module.End.mul_apply, ← proj, T_proj]

theorem proj_ker (hT : Skew T) {x : E} (hx : T x = 0) : proj hT x = 0 := by
  have h : proj hT = fc hT (fun μ => μ⁻¹) * (T * T) := by
    rw [proj, ← fc_id hT, ← fc_mul]; exact fc_congr hT fun μ _ => ind_eq μ
  rw [h, Module.End.mul_apply, Module.End.mul_apply, hx, map_zero, map_zero]

/-- `φ` turns `T` into a complex structure: `μ φ(μ)² = -1` on the nonzero spectrum of `T²`. -/
def IsCS (hT : Skew T) (φ : ℝ → ℝ) : Prop := ∀ μ ∈ spec hT, μ ≠ 0 → μ * φ μ ^ 2 = -1

/-- The operator `T φ(T²)`. -/
noncomputable def cs (hT : Skew T) (φ : ℝ → ℝ) : E →ₗ[ℝ] E := T * fc hT φ

theorem cs_skew (hT : Skew T) (φ : ℝ → ℝ) : Skew (cs hT φ) := by
  intro x
  have h1 := skew_adj hT (fc hT φ x) x
  have h2 := fc_symm hT φ x (T x)
  have h3 : fc hT φ (T x) = T (fc hT φ x) := by
    have := congrArg (fun F => F x) (T_fc hT φ); simpa [Module.End.mul_apply] using this.symm
  have h4 : ⟪fc hT φ x, T x⟫_ℝ = ⟪T (fc hT φ x), x⟫_ℝ := by rw [h2, h3, real_inner_comm]
  show ⟪T (fc hT φ x), x⟫_ℝ = 0
  linarith

theorem cs_comm_T (hT : Skew T) (φ : ℝ → ℝ) : cs hT φ * T = T * cs hT φ := by
  rw [cs, mul_assoc, ← T_fc]

theorem cs_sq (hT : Skew T) {φ : ℝ → ℝ} (h : IsCS hT φ) : cs hT φ * cs hT φ = -proj hT := by
  have e : cs hT φ * cs hT φ = (T * T) * (fc hT φ * fc hT φ) := by
    rw [cs, mul_assoc, ← mul_assoc (fc hT φ), ← T_fc, mul_assoc, mul_assoc]
  rw [e, ← fc_id hT, ← fc_mul, ← fc_mul, ← neg_one_smul ℝ (proj hT), proj, ← fc_smul]
  refine fc_congr hT fun μ hμ => ?_
  by_cases h0 : μ = 0
  · simp [h0, ind]
  · simp only [id, ind, h0, ite_false]
    have := h μ hμ h0
    nlinarith [this]

theorem cs_range (hT : Skew T) {φ : ℝ → ℝ} (h : IsCS hT φ) {x : E}
    (hx : x ∈ LinearMap.range T) : cs hT φ (cs hT φ x) = -x := by
  have := congrArg (fun F => F x) (cs_sq hT h)
  simp only [Module.End.mul_apply, LinearMap.neg_apply] at this
  rw [this, proj_range hT hx]

theorem cs_ker (hT : Skew T) (φ : ℝ → ℝ) {x : E} (hx : T x = 0) : cs hT φ x = 0 := by
  have := congrArg (fun F => F x) (T_fc hT φ)
  simp only [Module.End.mul_apply] at this
  rw [cs, Module.End.mul_apply, this, hx, map_zero]

theorem cs_mem_range (hT : Skew T) (φ : ℝ → ℝ) (x : E) : cs hT φ x ∈ LinearMap.range T :=
  ⟨fc hT φ x, rfl⟩

theorem cs_norm (hT : Skew T) {φ : ℝ → ℝ} (h : IsCS hT φ) {x : E}
    (hx : x ∈ LinearMap.range T) : ‖cs hT φ x‖ = ‖x‖ := by
  have e : ⟪cs hT φ x, cs hT φ x⟫_ℝ = ⟪x, x⟫_ℝ := by
    rw [skew_adj (cs_skew hT φ), cs_range hT h hx, inner_neg_right, neg_neg]
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, e]

theorem cs_comm (hT : Skew T) (φ : ℝ → ℝ) {U : E →ₗ[ℝ] E} (hU : U * T = T * U) :
    U * cs hT φ = cs hT φ * U := by
  rw [cs, ← mul_assoc, hU, mul_assoc, comm_fc hT hU, mul_assoc]

/-! ### The polar part `J = T (-T²)^{-1/2}` and the frequency operator `|T|` -/

/-- `μ ↦ (-μ)^{-1/2}` (zero at `0`). -/
noncomputable def gInv (μ : ℝ) : ℝ := (Real.sqrt (-μ))⁻¹

/-- **The native complex structure**: the polar part of the skew operator `T`. -/
noncomputable def polarJ (hT : Skew T) : E →ₗ[ℝ] E := cs hT gInv

/-- The frequency operator `|T| = (-T²)^{1/2}`. -/
noncomputable def absT (hT : Skew T) : E →ₗ[ℝ] E := fc hT fun μ => Real.sqrt (-μ)

theorem isCS_gInv (hT : Skew T) : IsCS hT gInv := by
  intro μ hμ h0
  have hneg : μ < 0 := lt_of_le_of_ne (spec_nonpos hT hμ) h0
  rw [gInv, inv_pow, Real.sq_sqrt (by linarith)]
  field_simp

theorem gInv_ne_zero (hT : Skew T) {μ : ℝ} (hμ : μ ∈ spec hT) (h0 : μ ≠ 0) : gInv μ ≠ 0 := by
  have hneg : μ < 0 := lt_of_le_of_ne (spec_nonpos hT hμ) h0
  exact inv_ne_zero (Real.sqrt_ne_zero'.2 (by linarith))

/-- `T = J |T|`: the polar decomposition. -/
theorem polar_decomp (hT : Skew T) : polarJ hT * absT hT = T := by
  rw [polarJ, cs, absT, mul_assoc, ← fc_mul]
  conv_rhs => rw [← T_proj hT]
  congr 1
  refine fc_congr hT fun μ hμ => ?_
  by_cases h0 : μ = 0
  · simp [h0, ind, gInv]
  · have hneg : μ < 0 := lt_of_le_of_ne (spec_nonpos hT hμ) h0
    have : Real.sqrt (-μ) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp [ind, h0, gInv, this]

/-- `|T|` acts on each eigenvector of `T²` (eigenvalue `μ`) by the frequency `√(-μ)`. -/
theorem absT_eigen (hT : Skew T) {v : E} (hv0 : v ≠ 0) {μ : ℝ} (hv : (T * T) v = μ • v) :
    absT hT v = Real.sqrt (-μ) • v :=
  fc_eigen hT _ hv (mem_spec hT hv0 hv)

theorem absT_symm (hT : Skew T) : (absT hT).IsSymmetric := fc_symm hT _

/-- **The commutant splits by frequency.** An operator commutes with `T` iff it commutes with
the complex structure `J` and with the frequency operator `|T|` (so it preserves each frequency
eigenspace of `|T|` and is complex-linear there: a product of unitary groups on isometries). -/
theorem commutant_iff (hT : Skew T) (U : E →ₗ[ℝ] E) :
    U * T = T * U ↔ U * polarJ hT = polarJ hT * U ∧ U * absT hT = absT hT * U := by
  constructor
  · intro hU
    exact ⟨cs_comm hT gInv hU, comm_fc hT hU _⟩
  · rintro ⟨h1, h2⟩
    conv_lhs => rw [← polar_decomp hT]
    conv_rhs => rw [← polar_decomp hT]
    rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem T_ne_zero_of_eigen {v : E} (hv0 : v ≠ 0) {μ : ℝ} (h0 : μ ≠ 0)
    (hv : (T * T) v = μ • v) : T v ≠ 0 := by
  intro h
  rw [Module.End.mul_apply, h, map_zero] at hv
  exact (smul_eq_zero.1 hv.symm).elim h0 hv0

theorem exists_eigvec (hT : Skew T) {μ : ℝ} (hμ : μ ∈ spec hT) :
    ∃ v : E, v ≠ 0 ∧ (T * T) v = μ • v := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hμ
  exact ⟨ebasis hT i, (ebasis hT).orthonormal.ne_zero i, sq_ebasis hT i⟩

/-- **Non-uniqueness with two frequencies.** If `T²` has two distinct nonzero eigenvalues, flipping
the sign of `J` on one frequency gives another complex structure built from `T` (skew, commuting
with `T`, squaring to `-1` on `range T`), different from both `J` and `-J`. -/
theorem two_frequencies (hT : Skew T) {μ₁ μ₂ : ℝ} (h₁ : μ₁ ∈ spec hT) (h₂ : μ₂ ∈ spec hT)
    (h₁0 : μ₁ ≠ 0) (h₂0 : μ₂ ≠ 0) (h12 : μ₁ ≠ μ₂) :
    ∃ φ : ℝ → ℝ, IsCS hT φ ∧ cs hT φ ≠ polarJ hT ∧ cs hT φ ≠ -polarJ hT := by
  let φ : ℝ → ℝ := fun μ => if μ = μ₁ then -gInv μ else gInv μ
  have hφ : IsCS hT φ := by
    intro μ hμ h0
    have := isCS_gInv hT μ hμ h0
    simp only [φ]; split_ifs <;> simp [this]
  have hφ1 : φ μ₁ = -gInv μ₁ := by simp [φ]
  have hφ2 : φ μ₂ = gInv μ₂ := by simp [φ, Ne.symm h12]
  refine ⟨φ, hφ, ?_, ?_⟩
  · intro h
    obtain ⟨v, hv0, hv⟩ := exists_eigvec hT h₁
    have e := congrArg (fun F => F v) h
    simp only [polarJ, cs, Module.End.mul_apply, fc_eigen hT _ hv h₁, map_smul] at e
    rw [hφ1, neg_smul] at e
    have : (2 * gInv μ₁) • T v = 0 := by
      rw [mul_smul, two_smul]; nth_rewrite 1 [← e]; simp
    rcases smul_eq_zero.1 this with h' | h'
    · exact gInv_ne_zero hT h₁ h₁0 (by linarith)
    · exact T_ne_zero_of_eigen hv0 h₁0 hv h'
  · intro h
    obtain ⟨v, hv0, hv⟩ := exists_eigvec hT h₂
    have e := congrArg (fun F => F v) h
    simp only [polarJ, cs, Module.End.mul_apply, LinearMap.neg_apply, fc_eigen hT _ hv h₂,
      map_smul] at e
    rw [hφ2] at e
    have : (2 * gInv μ₂) • T v = 0 := by
      rw [mul_smul, two_smul]; nth_rewrite 1 [e]; simp
    rcases smul_eq_zero.1 this with h' | h'
    · exact gInv_ne_zero hT h₂ h₂0 (by linarith)
    · exact T_ne_zero_of_eigen hv0 h₂0 hv h'

/-- **One frequency.** If the nonzero spectrum of `T²` is the single value `μ₀`, then the polar
part is `T` rescaled: `J = T / √(-μ₀)`. -/
theorem polarJ_single (hT : Skew T) {μ₀ : ℝ} (h : ∀ μ ∈ spec hT, μ = 0 ∨ μ = μ₀) :
    polarJ hT = gInv μ₀ • T := by
  have e : fc hT (fun μ => ind μ * gInv μ) = gInv μ₀ • proj hT := by
    rw [proj, ← fc_smul]
    refine fc_congr hT fun μ hμ => ?_
    rcases h μ hμ with rfl | rfl
    · simp [ind]
    · ring
  rw [polarJ, cs]
  calc T * fc hT gInv = (T * proj hT) * fc hT gInv := by rw [T_proj]
    _ = T * fc hT (fun μ => ind μ * gInv μ) := by rw [mul_assoc, proj, ← fc_mul]
    _ = T * (gInv μ₀ • proj hT) := by rw [e]
    _ = gInv μ₀ • T := by rw [mul_smul_comm, T_proj]

theorem polarJ_eq_zero_iff (hT : Skew T) : polarJ hT = 0 ↔ T = 0 := by
  constructor
  · intro h; rw [← polar_decomp hT, h, zero_mul]
  · intro h; subst h; rw [polarJ, cs, zero_mul]

end General

section Spine

open ToE.SpineJoin (E tau tau_skew)
open ToE.LastingDynamics (tau_ne_zero_iff spine_lasting_iff)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The spine coupling `τσ` as a linear operator on `E ι`. -/
noncomputable def Tσ (σ : Equiv.Perm ι) : E ι →ₗ[ℝ] E ι := (tau σ).toLinearMap

theorem skew_Tσ (σ : Equiv.Perm ι) : Skew (Tσ σ) := tau_skew σ

omit [DecidableEq ι] in
theorem Tσ_eq_zero_iff (σ : Equiv.Perm ι) : Tσ σ = 0 ↔ tau σ = 0 :=
  ⟨fun h => ContinuousLinearMap.coe_injective (by simpa [Tσ] using h), fun h => by simp [Tσ, h]⟩

/-- **The native complex structure exists exactly when σ is not an involution.** -/
theorem spine_J_ne_zero_iff (σ : Equiv.Perm ι) :
    polarJ (skew_Tσ σ) ≠ 0 ↔ ∃ a, σ (σ a) ≠ a := by
  rw [Ne, polarJ_eq_zero_iff, Tσ_eq_zero_iff, ← Ne, tau_ne_zero_iff]

/-- **A native complex structure exists iff lasting motion exists** (`λ ≠ 0`). -/
theorem native_complex_iff_lasting (σ : Equiv.Perm ι) {lam : ℝ} (hlam : lam ≠ 0) :
    polarJ (skew_Tσ σ) ≠ 0 ↔
      ∃ y : E ι, ∀ k,
        (ToE.ParityAndReversibility.replay (tau σ) (tau_skew σ) lam)^[k + 1] y ≠
            (ToE.ParityAndReversibility.replay (tau σ) (tau_skew σ) lam)^[k] y ∧
        ‖(ToE.ParityAndReversibility.replay (tau σ) (tau_skew σ) lam)^[k + 1] y‖ <
          ‖(ToE.ParityAndReversibility.replay (tau σ) (tau_skew σ) lam)^[k] y‖ := by
  rw [spine_J_ne_zero_iff, spine_lasting_iff σ hlam]

end Spine

/-! ### Generic facts about the range projection -/

section ProjFacts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {T : E →ₗ[ℝ] E}

theorem proj_idem (hT : Skew T) : IsIdempotentElem (proj hT) := by
  show proj hT * proj hT = proj hT
  rw [proj, ← fc_mul]
  exact fc_congr hT fun μ _ => by unfold ind; split_ifs <;> simp

theorem range_proj (hT : Skew T) : LinearMap.range (proj hT) = LinearMap.range T := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have h : proj hT = fc hT (fun μ => μ⁻¹) * (T * T) := by
      rw [proj, ← fc_id hT, ← fc_mul]; exact fc_congr hT fun μ _ => ind_eq μ
    have hc := congrArg (fun F => F (T x)) (T_fc hT (fun μ => μ⁻¹))
    simp only [Module.End.mul_apply] at hc
    refine ⟨fc hT (fun μ => μ⁻¹) (T x), ?_⟩
    rw [hc, h, Module.End.mul_apply, Module.End.mul_apply]
  · intro x hx
    exact ⟨x, proj_range hT hx⟩

/-- The real dimension of `range T` is the trace of the range projection. -/
theorem finrank_range_eq_trace (hT : Skew T) :
    (finrank ℝ (LinearMap.range T) : ℝ) = LinearMap.trace ℝ E (proj hT) := by
  rw [(LinearMap.IsIdempotentElem.isProj_range _ (proj_idem hT)).trace, range_proj]

end ProjFacts

/-! ## Order-3 relative permutations: one frequency, `J = τσ/√3`, and the dimension count -/

section Order3

open ToE.SpineJoin (E tau tau_skew selfAction)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The relabelling `A = (σ × σ)⁎` on `E ι`. -/
noncomputable def Aσ (σ : Equiv.Perm ι) : E ι →ₗ[ℝ] E ι := (selfAction σ).toLinearEquiv.toLinearMap

omit [DecidableEq ι] in
theorem Aσ_apply (σ : Equiv.Perm ι) (x : E ι) (p : ι × ι) :
    Aσ σ x p = x ((σ.prodCongr σ).symm p) := rfl

omit [DecidableEq ι] in
theorem Tσ_apply (σ : Equiv.Perm ι) (x : E ι) (p : ι × ι) :
    Tσ σ x p = x ((σ.prodCongr σ).symm p) - x (σ.prodCongr σ p) := by
  simp [Tσ, tau, selfAction]

omit [DecidableEq ι] in
theorem Aσ_sq (σ : Equiv.Perm ι) : Aσ σ * Aσ σ = Aσ (σ * σ) := by
  refine LinearMap.ext fun x => ?_
  ext p
  simp only [Module.End.mul_apply, Aσ_apply]
  rfl

/-- Number of fixed points of a permutation. -/
def fixCount (σ : Equiv.Perm ι) : ℕ := (Finset.univ.filter fun a => σ a = a).card

theorem trace_Aσ (σ : Equiv.Perm ι) :
    LinearMap.trace ℝ (E ι) (Aσ σ) = (fixCount σ : ℝ) ^ 2 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (ι × ι) ℝ).toBasis, Matrix.trace]
  have h : ∀ p : ι × ι, LinearMap.toMatrix (EuclideanSpace.basisFun (ι × ι) ℝ).toBasis
      (EuclideanSpace.basisFun (ι × ι) ℝ).toBasis (Aσ σ) p p =
      (if σ p.1 = p.1 then 1 else 0) * (if σ p.2 = p.2 then 1 else 0) := by
    intro p
    rw [LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, Aσ_apply]
    obtain ⟨a, b⟩ := p
    simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, PiLp.single_apply,
      Prod.mk.injEq]
    have hc : ∀ c, σ.symm c = c ↔ σ c = c := fun c => by rw [Equiv.symm_apply_eq]; exact eq_comm
    by_cases ha : σ a = a <;> by_cases hb : σ b = b <;> simp [ha, hb, hc]
  have hc : (fixCount σ : ℝ) = ∑ a, if σ a = a then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]; simp [fixCount]
  simp only [Matrix.diag, h, Fintype.sum_prod_type]
  rw [hc, sq, Finset.sum_mul_sum]

variable (σ : Equiv.Perm ι)

omit [Fintype ι] [DecidableEq ι] in
theorem cube_apply (h3 : σ ^ 3 = 1) (a : ι) : σ (σ (σ a)) = a := by
  have : (σ ^ 3) a = a := by rw [h3]; rfl
  simpa [pow_succ, Equiv.Perm.mul_apply] using this

omit [Fintype ι] [DecidableEq ι] in
theorem symm_apply3 (h3 : σ ^ 3 = 1) (a : ι) : σ.symm a = σ (σ a) := by
  rw [Equiv.symm_apply_eq, cube_apply σ h3]

omit [DecidableEq ι] in
/-- **One frequency.** For `σ³ = 1`, `(τσ)³ = -3 τσ`. -/
theorem Tσ_cube (h3 : σ ^ 3 = 1) : Tσ σ * Tσ σ * Tσ σ = -(3 : ℝ) • Tσ σ := by
  refine LinearMap.ext fun x => ?_
  ext ⟨a, b⟩
  simp only [Module.End.mul_apply, LinearMap.smul_apply, PiLp.smul_apply, Tσ_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, symm_apply3 σ h3,
    cube_apply σ h3, smul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem Tσ_sq (h3 : σ ^ 3 = 1) :
    Tσ σ * Tσ σ = Aσ (σ * σ) + Aσ σ - (2 : ℝ) • 1 := by
  refine LinearMap.ext fun x => ?_
  ext ⟨a, b⟩
  simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, Module.End.one_apply, PiLp.smul_apply, PiLp.add_apply, Tσ_apply,
    Aσ_apply, PiLp.sub_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    symm_apply3 σ h3, cube_apply σ h3, smul_eq_mul,
    Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  ring

omit [DecidableEq ι] in
/-- For `σ³ = 1` the coupling is `A - A²`. -/
theorem Tσ_order3 (h3 : σ ^ 3 = 1) : Tσ σ = Aσ σ - Aσ (σ * σ) := by
  refine LinearMap.ext fun x => ?_
  ext ⟨a, b⟩
  simp only [LinearMap.sub_apply, Tσ_apply, Aσ_apply, PiLp.sub_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map, symm_apply3 σ h3, cube_apply σ h3, Equiv.Perm.mul_def,
    Equiv.symm_trans_apply]

omit [DecidableEq ι] in
/-- For `σ³ = 1` the relabelling itself is `A = 1 + T²/2 + T/2`. -/
theorem Aσ_eq (h3 : σ ^ 3 = 1) :
    Aσ σ = 1 + (1 / 2 : ℝ) • (Tσ σ * Tσ σ) + (1 / 2 : ℝ) • Tσ σ := by
  rw [Tσ_sq σ h3, Tσ_order3 σ h3]
  module

theorem spec_order3 (h3 : σ ^ 3 = 1) {μ : ℝ} (hμ : μ ∈ spec (skew_Tσ σ)) : μ = 0 ∨ μ = -3 := by
  obtain ⟨v, hv0, hv⟩ := exists_eigvec (skew_Tσ σ) hμ
  have h := congrArg (fun F => F v) (Tσ_cube σ h3)
  simp only [Module.End.mul_apply, LinearMap.smul_apply] at h
  rw [Module.End.mul_apply] at hv
  rw [hv, map_smul] at h
  have h' : (μ + 3) • Tσ σ v = 0 := by rw [add_smul, h]; simp
  rcases smul_eq_zero.1 h' with h1 | h1
  · right; linarith
  · left
    rw [h1, map_zero] at hv
    exact (smul_eq_zero.1 hv.symm).resolve_right hv0

/-- **For order-3 σ the native complex structure is `J = τσ/√3`**, single frequency `√3`. -/
theorem polarJ_order3 (h3 : σ ^ 3 = 1) :
    polarJ (skew_Tσ σ) = (Real.sqrt 3)⁻¹ • Tσ σ := by
  rw [polarJ_single (skew_Tσ σ) (fun μ hμ => spec_order3 σ h3 hμ), gInv, neg_neg]

/-- **Dimension count.** For `σ³ = 1` with `f` fixed points on `n` points, the range of the
coupling (the lasting sector) has real dimension `2(n² - f²)/3`; the native complex dimension is
`(n² - f²)/3`. -/
theorem finrank_range_order3 (h3 : σ ^ 3 = 1) :
    3 * finrank ℝ (LinearMap.range (Tσ σ)) + 2 * fixCount σ ^ 2 =
      2 * Fintype.card ι ^ 2 := by
  have hfix : fixCount (σ * σ) = fixCount σ := by
    unfold fixCount
    congr 1
    apply Finset.filter_congr
    intro a _
    rw [Equiv.Perm.mul_apply]
    constructor
    · intro h
      have := cube_apply σ h3 a
      rw [h] at this; exact this
    · intro h; rw [h, h]
  have hP : proj (skew_Tσ σ) = (-(1 / 3 : ℝ)) • (Tσ σ * Tσ σ) := by
    rw [proj, ← fc_id, ← fc_smul]
    refine fc_congr _ fun μ hμ => ?_
    rcases spec_order3 σ h3 hμ with rfl | rfl <;> norm_num [ind]
  have htr := finrank_range_eq_trace (skew_Tσ σ)
  rw [hP, map_smul, Tσ_sq σ h3, map_sub, map_add, map_smul, trace_Aσ, trace_Aσ, hfix,
    LinearMap.trace_one] at htr
  simp only [finrank_euclideanSpace, Fintype.card_prod, smul_eq_mul] at htr
  have : (3 * finrank ℝ (LinearMap.range (Tσ σ)) + 2 * fixCount σ ^ 2 : ℝ) =
      2 * Fintype.card ι ^ 2 := by
    rw [htr]; push_cast; ring
  exact_mod_cast this

/-- **Single frequency: the commutant of `τσ` is the commutant of `J`** (all `J`-complex-linear
maps), so on burden isometries of the range it is the full unitary group of `(range τσ, J)`,
of complex dimension `(n² - f²)/3`. -/
theorem order3_commutant (h3 : σ ^ 3 = 1) (U : E ι →ₗ[ℝ] E ι) :
    U * Tσ σ = Tσ σ * U ↔ U * polarJ (skew_Tσ σ) = polarJ (skew_Tσ σ) * U := by
  rw [polarJ_order3 σ h3, mul_smul_comm, smul_mul_assoc]
  exact ⟨fun h => by rw [h], fun h => smul_right_injective _ (inv_ne_zero (by positivity)) h⟩

end Order3

/-! ## Complex frames: the commutant is the unitary group -/

section Frame

open scoped Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ} (J : E →ₗ[ℝ] E) (e : Fin d → E)

/-- Complex coordinates of a state in the frame `e` for the complex structure `J`. -/
noncomputable def chiL : E →ₗ[ℝ] (Fin d → ℂ) where
  toFun x k := ⟨⟪e k, x⟫_ℝ, ⟪J (e k), x⟫_ℝ⟩
  map_add' x y := by funext k; apply Complex.ext <;> simp [inner_add_right]
  map_smul' r x := by funext k; apply Complex.ext <;> simp [inner_smul_right]

/-- The frame map `ℂ^d → E`, `z ↦ Σ (Re z_k) e_k + (Im z_k) J e_k`. -/
noncomputable def Phi : (Fin d → ℂ) →ₗ[ℝ] E where
  toFun z := ∑ k, ((z k).re • e k + (z k).im • J (e k))
  map_add' z w := by
    simp only [Pi.add_apply, Complex.add_re, Complex.add_im, add_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by abel
  map_smul' r z := by
    simp only [Pi.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_smul,
      Finset.smul_sum, smul_add, RingHom.id_apply]

variable {J e}

theorem chiL_re (x : E) (k : Fin d) : (chiL J e x k).re = ⟪e k, x⟫_ℝ := rfl
theorem chiL_im (x : E) (k : Fin d) : (chiL J e x k).im = ⟪J (e k), x⟫_ℝ := rfl
theorem Phi_apply (z : Fin d → ℂ) : Phi J e z = ∑ k, ((z k).re • e k + (z k).im • J (e k)) := rfl

/-- `e` is a complex orthonormal frame for `J`: `{e_k, J e_k}` orthonormal, `J² e_k = -e_k`. -/
structure IsFrame (J : E →ₗ[ℝ] E) (e : Fin d → E) : Prop where
  skew : Skew J
  jj : ∀ k, J (J (e k)) = -e k
  orth : ∀ k l, ⟪e k, e l⟫_ℝ = if k = l then 1 else 0
  orthJ : ∀ k l, ⟪e k, J (e l)⟫_ℝ = 0

theorem IsFrame.Je_e (h : IsFrame J e) (k l : Fin d) : ⟪J (e k), e l⟫_ℝ = 0 := by
  rw [skew_adj h.skew, h.orthJ, neg_zero]

theorem IsFrame.Je_Je (h : IsFrame J e) (k l : Fin d) :
    ⟪J (e k), J (e l)⟫_ℝ = if k = l then 1 else 0 := by
  rw [skew_adj h.skew, h.jj, inner_neg_right, neg_neg, h.orth]

theorem inner_Phi_right (r : E) (z : Fin d → ℂ) :
    ⟪r, Phi J e z⟫_ℝ = ∑ k, ((z k).re * ⟪r, e k⟫_ℝ + (z k).im * ⟪r, J (e k)⟫_ℝ) := by
  simp [Phi_apply, inner_sum, inner_add_right, inner_smul_right]

theorem inner_Phi_left (z : Fin d → ℂ) (y : E) :
    ⟪Phi J e z, y⟫_ℝ = ∑ k, ((z k).re * (chiL J e y k).re + (z k).im * (chiL J e y k).im) := by
  simp [Phi_apply, sum_inner, inner_add_left, inner_smul_left, chiL_re, chiL_im]

theorem chi_Phi (h : IsFrame J e) (z : Fin d → ℂ) : chiL J e (Phi J e z) = z := by
  funext k
  apply Complex.ext
  · rw [chiL_re, inner_Phi_right]
    simp [h.orth, h.orthJ]
  · rw [chiL_im, inner_Phi_right]
    simp [h.Je_e, h.Je_Je]

theorem chi_J (h : IsFrame J e) (x : E) : chiL J e (J x) = Complex.I • chiL J e x := by
  funext k
  apply Complex.ext
  · simp only [chiL_re, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re,
      Complex.I_im, chiL_im]
    rw [real_inner_comm, skew_adj h.skew, real_inner_comm]; ring
  · simp only [chiL_im, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.I_re,
      Complex.I_im, chiL_re]
    have := skew_adj h.skew (J (e k)) x
    rw [h.jj, inner_neg_left] at this
    linarith

theorem Phi_I (h : IsFrame J e) (z : Fin d → ℂ) : Phi J e (Complex.I • z) = J (Phi J e z) := by
  simp only [Phi_apply, map_sum, map_add, map_smul, h.jj, Pi.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [zero_mul, one_mul, zero_sub, neg_smul, smul_neg]
  abel_nf

theorem JJ_Phi (h : IsFrame J e) (z : Fin d → ℂ) : J (J (Phi J e z)) = -Phi J e z := by
  rw [← Phi_I h, ← Phi_I h, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]

theorem Phi_csmul (h : IsFrame J e) (c : ℂ) (z : Fin d → ℂ) :
    Phi J e (c • z) = c.re • Phi J e z + c.im • J (Phi J e z) := by
  have : c • z = c.re • z + c.im • (Complex.I • z) := by
    funext k
    apply Complex.ext
    · simp [Complex.mul_re]; ring
    · simp [Complex.mul_im]
  rw [this, map_add, map_smul, map_smul, Phi_I h]

theorem chi_ker (h : IsFrame J e) {x : E} (hx : J x = 0) : chiL J e x = 0 := by
  funext k
  apply Complex.ext
  · rw [chiL_re]
    have := skew_adj h.skew (J (e k)) x
    rw [h.jj, hx, inner_zero_right, inner_neg_left, neg_zero, neg_eq_zero] at this
    simpa using this
  · rw [chiL_im, skew_adj h.skew, hx, inner_zero_right, neg_zero]; rfl

theorem chi_e (h : IsFrame J e) (l : Fin d) : chiL J e (e l) = Pi.single l 1 := by
  funext k
  apply Complex.ext
  · rw [chiL_re, h.orth]; by_cases hk : k = l <;> simp [hk]
  · rw [chiL_im, h.Je_e]; by_cases hk : k = l <;> simp [hk]

/-- The action of a complex matrix: identity on `ker J`, `W` in the frame on `range J`. -/
noncomputable def act (J : E →ₗ[ℝ] E) (e : Fin d → E) (W : Matrix (Fin d) (Fin d) ℂ) :
    E →ₗ[ℝ] E :=
  LinearMap.id - Phi J e ∘ₗ chiL J e + Phi J e ∘ₗ (W.mulVecLin.restrictScalars ℝ) ∘ₗ chiL J e

theorem act_apply (W : Matrix (Fin d) (Fin d) ℂ) (x : E) :
    act J e W x = x - Phi J e (chiL J e x) + Phi J e (W *ᵥ chiL J e x) := rfl

theorem chi_act (h : IsFrame J e) (W : Matrix (Fin d) (Fin d) ℂ) (x : E) :
    chiL J e (act J e W x) = W *ᵥ chiL J e x := by
  rw [act_apply, map_add, map_sub, chi_Phi h, chi_Phi h, sub_self, zero_add]

theorem act_mul (h : IsFrame J e) (W W' : Matrix (Fin d) (Fin d) ℂ) (x : E) :
    act J e (W * W') x = act J e W (act J e W' x) := by
  rw [act_apply (J := J) (e := e) W, chi_act h, act_apply, act_apply, Matrix.mulVec_mulVec]
  abel

theorem act_one (x : E) : act J e 1 x = x := by
  rw [act_apply, Matrix.one_mulVec, sub_add_cancel]

theorem act_ker (h : IsFrame J e) (W : Matrix (Fin d) (Fin d) ℂ) {x : E} (hx : J x = 0) :
    act J e W x = x := by
  rw [act_apply, chi_ker h hx, Matrix.mulVec_zero, sub_add_cancel]

theorem act_J (h : IsFrame J e) (W : Matrix (Fin d) (Fin d) ℂ) (x : E) :
    act J e W (J x) = J (act J e W x) := by
  rw [act_apply, act_apply, chi_J h, Matrix.mulVec_smul, Phi_I h, Phi_I h, map_add, map_sub]

theorem dot_re (v : Fin d → ℂ) :
    (star v ⬝ᵥ v).re = ∑ k, ((v k).re * (v k).re + (v k).im * (v k).im) := by
  simp [dotProduct, Complex.re_sum, Complex.mul_re]

theorem inner_Phi_Phi (h : IsFrame J e) (z : Fin d → ℂ) :
    ⟪Phi J e z, Phi J e z⟫_ℝ = (star z ⬝ᵥ z).re := by
  rw [inner_Phi_left, chi_Phi h, dot_re]

theorem unitary_dot {W : Matrix (Fin d) (Fin d) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (v : Fin d → ℂ) : star (W *ᵥ v) ⬝ᵥ (W *ᵥ v) = star v ⬝ᵥ v := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').1 hW, Matrix.vecMul_one]

theorem rest_orth (h : IsFrame J e) (x : E) (w : Fin d → ℂ) :
    ⟪x - Phi J e (chiL J e x), Phi J e w⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_Phi_left, map_sub, chi_Phi h, sub_self]
  simp

/-- Unitary matrices act by burden isometries. -/
theorem act_norm (h : IsFrame J e) {W : Matrix (Fin d) (Fin d) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (x : E) : ‖act J e W x‖ = ‖x‖ := by
  set y := x - Phi J e (chiL J e x)
  have h1 : ‖act J e W x‖ ^ 2 = ‖y‖ ^ 2 + (star (chiL J e x) ⬝ᵥ chiL J e x).re := by
    rw [act_apply, norm_add_sq_real, rest_orth h, ← real_inner_self_eq_norm_sq (Phi J e _),
      inner_Phi_Phi h, unitary_dot hW]; ring
  have h2 : ‖x‖ ^ 2 = ‖y‖ ^ 2 + (star (chiL J e x) ⬝ᵥ chiL J e x).re := by
    have : x = y + Phi J e (chiL J e x) := by simp [y]
    conv_lhs => rw [this]
    rw [norm_add_sq_real, rest_orth h, ← real_inner_self_eq_norm_sq (Phi J e _),
      inner_Phi_Phi h]; ring
  have := h1.trans h2.symm
  rwa [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at this

theorem act_injective (h : IsFrame J e) {W W' : Matrix (Fin d) (Fin d) ℂ}
    (hWW : act J e W = act J e W') : W = W' := by
  ext l k
  have := congrArg (fun F => chiL J e (F (e k))) hWW
  simp only [chi_act h, chi_e h, Matrix.mulVec_single_one] at this
  exact congrFun this l

/-- **Every burden isometry commuting with `J` and fixing `ker J` is a unitary matrix in the
frame** (given that the frame spans `range J`). -/
theorem act_surj (h : IsFrame J e) (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0)
    (U : E →ₗ[ℝ] E) (hU : ∀ x, ‖U x‖ = ‖x‖) (hUJ : U * J = J * U)
    (hUk : ∀ x, J x = 0 → U x = x) :
    ∃ W ∈ Matrix.unitaryGroup (Fin d) ℂ, U = act J e W := by
  have hUJ' : ∀ x, U (J x) = J (U x) := fun x => by
    have := congrArg (fun F => F x) hUJ; simpa [Module.End.mul_apply] using this
  let Ui : E →ₗᵢ[ℝ] E := { toLinearMap := U, norm_map' := hU }
  have hinner : ∀ a b, ⟪U a, U b⟫_ℝ = ⟪a, b⟫_ℝ := Ui.inner_map_map
  let c : Fin d → Fin d → ℂ := fun k => chiL J e (U (e k))
  let W : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun l k => c k l
  have hUe : ∀ k, U (e k) = Phi J e (c k) := by
    intro k
    have hJy := hspan (U (e k))
    have hJJ : J (J (U (e k) - Phi J e (c k))) = -(U (e k) - Phi J e (c k)) := by
      rw [map_sub, map_sub, ← hUJ', ← hUJ', h.jj, map_neg, JJ_Phi h, neg_sub, neg_sub_neg]
    rw [hJy, map_zero] at hJJ
    exact (sub_eq_zero.1 (neg_eq_zero.1 hJJ.symm))
  have hvec : ∀ z : Fin d → ℂ, W *ᵥ z = ∑ k, ((z k).re • c k + (z k).im • (Complex.I • c k)) := by
    intro z
    funext l
    simp only [Matrix.mulVec, dotProduct, W, Matrix.of_apply, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← Complex.re_add_im (z k)]
    ring
  have hUPhi : ∀ z, U (Phi J e z) = Phi J e (W *ᵥ z) := by
    intro z
    rw [hvec, map_sum, Phi_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hUJ', hUe, Phi_I h]
  refine ⟨W, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext j k
    have hre : ⟪Phi J e (c j), Phi J e (c k)⟫_ℝ = if j = k then 1 else 0 := by
      rw [← hUe, ← hUe, hinner, h.orth]
    have him : ⟪Phi J e (c j), J (Phi J e (c k))⟫_ℝ = 0 := by
      rw [← hUe, ← hUe, ← hUJ', hinner, h.orthJ]
    rw [inner_Phi_left, chi_Phi h] at hre
    rw [← Phi_I h, inner_Phi_left, chi_Phi h] at him
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at him
    apply Complex.ext
    · simp only [Matrix.mul_apply, Matrix.star_apply, W, Matrix.of_apply, Complex.re_sum,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Matrix.one_apply]
      rw [show (if j = k then (1 : ℂ) else 0).re = if j = k then 1 else 0 by split_ifs <;> simp,
        ← hre]
      exact Finset.sum_congr rfl fun l _ => by ring
    · simp only [Matrix.mul_apply, Matrix.star_apply, W, Matrix.of_apply, Complex.im_sum,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Matrix.one_apply]
      have : ∑ l, ((c j l).re * (c k l).im - (c j l).im * (c k l).re) = 0 := by
        rw [← neg_eq_zero, ← him, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [show (if j = k then (1 : ℂ) else 0).im = 0 by split_ifs <;> simp, ← this]
      exact Finset.sum_congr rfl fun l _ => by ring
  · refine LinearMap.ext fun x => ?_
    have hx : U (x - Phi J e (chiL J e x)) = x - Phi J e (chiL J e x) := hUk _ (hspan x)
    rw [map_sub, hUPhi, sub_eq_iff_eq_add] at hx
    rw [hx, act_apply]

/-- **The commutant is `U(d)`.** For a complex frame spanning `range J`, `W ↦ act J e W` is an
injective group homomorphism from the unitary group onto the burden isometries commuting with
`J` that fix `ker J`. -/
theorem frame_unitary (h : IsFrame J e) (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0) :
    (∀ W W' x, act J e (W * W') x = act J e W (act J e W' x)) ∧
    (∀ W W', act J e W = act J e W' → W = W') ∧
    ∀ U : E →ₗ[ℝ] E, ((∀ x, ‖U x‖ = ‖x‖) ∧ U * J = J * U ∧ ∀ x, J x = 0 → U x = x) ↔
      ∃ W ∈ Matrix.unitaryGroup (Fin d) ℂ, U = act J e W := by
  refine ⟨fun W W' x => act_mul h W W' x, fun W W' => act_injective h, fun U => ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2, h3⟩; exact act_surj h hspan U h1 h2 h3
  · rintro ⟨W, hW, rfl⟩
    refine ⟨act_norm h hW, LinearMap.ext fun x => ?_, fun x hx => act_ker h W hx⟩
    simp only [Module.End.mul_apply, act_J h]

/-- The spanning condition from a dimension count: `2d` orthonormal vectors in a `2d`-dimensional
`range J` span it. -/
theorem span_of_finrank [FiniteDimensional ℝ E] (h : IsFrame J e)
    (hr : finrank ℝ (LinearMap.range J) = 2 * d) (x : E) :
    J (x - Phi J e (chiL J e x)) = 0 := by
  let b : Fin d ⊕ Fin d → E := Sum.elim e fun k => J (e k)
  have hb : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    rintro (k | k) (l | l) <;> simp [b, h.orth, h.orthJ, h.Je_e, h.Je_Je]
  have hle : Submodule.span ℝ (Set.range b) ≤ LinearMap.range J := by
    rw [Submodule.span_le]
    rintro _ ⟨k | k, rfl⟩
    · exact ⟨-J (e k), by simp [b, h.jj]⟩
    · exact ⟨e k, rfl⟩
  have heq : Submodule.span ℝ (Set.range b) = LinearMap.range J := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card hb.linearIndependent, hr]
    simp; ring
  set y := x - Phi J e (chiL J e x)
  have hy : chiL J e y = 0 := by simp [y, chi_Phi h]
  have horth : ∀ v ∈ Submodule.span ℝ (Set.range b), ⟪v, y⟫_ℝ = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k | k, rfl⟩ := hv
      · have := congrArg Complex.re (congrFun hy k); simpa [chiL_re, b] using this
      · have := congrArg Complex.im (congrFun hy k); simpa [chiL_im, b] using this
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul r a _ ha => rw [inner_smul_left, ha, mul_zero]
  have hmem : J (J y) ∈ Submodule.span ℝ (Set.range b) := by rw [heq]; exact ⟨J y, rfl⟩
  have h0 : ⟪J y, J y⟫_ℝ = 0 := by
    have := skew_adj h.skew (J y) y
    rw [horth _ hmem] at this; linarith
  exact inner_self_eq_zero.1 h0

/-! ### Preserving a constraint vector -/

theorem inner_Phi_single (r : E) (k0 : Fin d)
    (hr : ∀ k, k ≠ k0 → ⟪r, e k⟫_ℝ = 0 ∧ ⟪r, J (e k)⟫_ℝ = 0) (z : Fin d → ℂ) :
    ⟪r, Phi J e z⟫_ℝ = (z k0).re * ⟪r, e k0⟫_ℝ + (z k0).im * ⟪r, J (e k0)⟫_ℝ := by
  rw [inner_Phi_right, Finset.sum_eq_single k0]
  · intro k _ hk; rw [(hr k hk).1, (hr k hk).2]; ring
  · simp

/-- If `r` only sees the frame line `k0`, then `⟪r, act J e W x⟫` changes only through the `k0`-th
coordinate. -/
theorem inner_act (r : E) (k0 : Fin d) (hr : ∀ k, k ≠ k0 → ⟪r, e k⟫_ℝ = 0 ∧ ⟪r, J (e k)⟫_ℝ = 0)
    (W : Matrix (Fin d) (Fin d) ℂ) (x : E) (hx : chiL J e x k0 = 0)
    (hW : (W *ᵥ chiL J e x) k0 = 0) : ⟪r, act J e W x⟫_ℝ = ⟪r, x⟫_ℝ := by
  rw [act_apply, inner_add_right, inner_sub_right, inner_Phi_single r k0 hr,
    inner_Phi_single r k0 hr, hx, hW]
  simp

/-- If `act J e W` keeps `⟪r, ·⟫ = 0` on `e l` and `J e l` (`l ≠ k0`) and `⟪r, e k0⟫ ≠ 0`, then the
entry `W k0 l` vanishes. -/
theorem entry_zero (h : IsFrame J e) (r : E) (k0 : Fin d)
    (hr : ∀ k, k ≠ k0 → ⟪r, e k⟫_ℝ = 0 ∧ ⟪r, J (e k)⟫_ℝ = 0) (hα : ⟪r, e k0⟫_ℝ ≠ 0)
    (W : Matrix (Fin d) (Fin d) ℂ) (l : Fin d) (hl : l ≠ k0)
    (h1 : ⟪r, act J e W (e l)⟫_ℝ = 0) (h2 : ⟪r, act J e W (J (e l))⟫_ℝ = 0) : W k0 l = 0 := by
  have hs : (Pi.single l (1 : ℂ) : Fin d → ℂ) k0 = 0 := by simp [Ne.symm hl]
  rw [act_apply, inner_add_right, inner_sub_right, inner_Phi_single r k0 hr,
    inner_Phi_single r k0 hr, chi_e h, (hr l hl).1, hs, Matrix.mulVec_single_one] at h1
  rw [act_apply, inner_add_right, inner_sub_right, inner_Phi_single r k0 hr,
    inner_Phi_single r k0 hr, chi_J h, chi_e h, (hr l hl).2, Matrix.mulVec_smul,
    Matrix.mulVec_single_one] at h2
  simp only [Matrix.col_apply, Complex.zero_re, Complex.zero_im, zero_mul, add_zero,
    sub_zero, zero_add, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Ne.symm hl, ite_false,
    mul_zero, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, one_mul,
    zero_sub] at h1 h2
  set α := ⟪r, e k0⟫_ℝ
  set β := ⟪r, J (e k0)⟫_ℝ
  have hpos : 0 < α ^ 2 + β ^ 2 := by positivity
  have ha : (W k0 l).re * (α ^ 2 + β ^ 2) = 0 := by linear_combination α * h1 + β * h2
  have hb : (W k0 l).im * (α ^ 2 + β ^ 2) = 0 := by linear_combination β * h1 - α * h2
  apply Complex.ext
  · simpa [hpos.ne'] using ha
  · simpa [hpos.ne'] using hb

/-! ### Unitary block structure -/

theorem unitary_row_normSq {W : Matrix (Fin d) (Fin d) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (k : Fin d) :
    ∑ l, Complex.normSq (W k l) = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hW) k) k
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have := congrArg Complex.re h
  simpa [Complex.re_sum, Complex.mul_re, Complex.normSq_apply, ← sq] using this

theorem unitary_col_normSq {W : Matrix (Fin d) (Fin d) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (l : Fin d) :
    ∑ k, Complex.normSq (W k l) = 1 := by
  have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').1 hW) l) l
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have := congrArg Complex.re h
  simpa [Complex.re_sum, Complex.mul_re, Complex.normSq_apply, ← sq] using this

/-- **Block structure.** If a unitary matrix maps the coordinate block `S` into itself in its
rows (`W k l = 0` for `k ∈ S`, `l ∉ S`), it does so in its columns too: it is block diagonal,
`U(|S|) × U(d - |S|)`. -/
theorem unitary_block {W : Matrix (Fin d) (Fin d) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (S : Finset (Fin d)) (h : ∀ k ∈ S, ∀ l ∉ S, W k l = 0) : ∀ l ∈ S, ∀ k ∉ S, W k l = 0 := by
  have hrow : ∑ k ∈ S, ∑ l ∈ S, Complex.normSq (W k l) = S.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.cast_one, ← unitary_row_normSq hW k,
      ← Finset.sum_add_sum_compl S (fun l => Complex.normSq (W k l))]
    rw [Finset.sum_eq_zero (s := Sᶜ) fun l hl => by
      rw [h k hk l (Finset.mem_compl.1 hl), map_zero], add_zero]
  have hcol : ∑ l ∈ S, (∑ k ∈ S, Complex.normSq (W k l) + ∑ k ∈ Sᶜ, Complex.normSq (W k l)) =
      S.card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_add_sum_compl S (fun k => Complex.normSq (W k l)), unitary_col_normSq hW l,
      Nat.cast_one]
  rw [Finset.sum_add_distrib, Finset.sum_comm, hrow, add_eq_left] at hcol
  have hnn : ∀ l ∈ S, 0 ≤ ∑ k ∈ Sᶜ, Complex.normSq (W k l) :=
    fun l _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  intro l hl k hk
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hcol l hl
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg (W k l)).1 h1 k
    (Finset.mem_compl.2 hk)
  exact Complex.normSq_eq_zero.1 h2

end Frame

/-! ## `n = 4`, σ a three-cycle with one fixed point: ℂ⁵, `U(5)` and what the constraints leave -/

section N4

open ToE.SpineJoin (E toE)
open scoped Matrix

/-- The relative permutation: the three-cycle `0 → 1 → 2 → 0`, fixing `3`. -/
def σ4 : Equiv.Perm (Fin 4) := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

theorem σ4_cube : σ4 ^ 3 = 1 := by decide

theorem σ4_fix : fixCount σ4 = 1 := by decide

/-- **Dimension**: the lasting sector of `E 4` has real dimension 10. -/
theorem finrank_range4 : finrank ℝ (LinearMap.range (Tσ σ4)) = 10 := by
  have := finrank_range_order3 σ4 σ4_cube
  rw [σ4_fix] at this
  simp at this
  omega

/-- The native complex structure on `E 4`. -/
noncomputable def J4 : E (Fin 4) →ₗ[ℝ] E (Fin 4) := polarJ (skew_Tσ σ4)

theorem J4_eq : J4 = (Real.sqrt 3)⁻¹ • Tσ σ4 := polarJ_order3 σ4 σ4_cube

/-! ### An integer model for the explicit frame -/

/-- Integer frame vectors (as 4 × 4 arrays): `w₀ = r₀ - r₁` (rows), `w₁ = c₀ - c₁` (columns),
`w₂, w₃, w₄` spanning the rest. -/
def wz : Fin 5 → Fin 4 × Fin 4 → ℤ := fun k p => ![
  ![![1, 1, 1, 1], ![-1, -1, -1, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]],
  ![![1, -1, 0, 0], ![1, -1, 0, 0], ![1, -1, 0, 0], ![1, -1, 0, 0]],
  ![![1, 0, -1, 0], ![0, -1, 1, 0], ![-1, 1, 0, 0], ![0, 0, 0, 0]],
  ![![0, -1, -1, 2], ![1, 0, 0, -1], ![1, 0, 0, -1], ![-2, 1, 1, 0]],
  ![![2, 0, 1, -3], ![0, -2, -1, 3], ![1, -1, 0, 0], ![-3, 3, 0, 0]]] k p.1 p.2

/-- Squared norms of the frame vectors. -/
def nz : Fin 5 → ℤ := ![8, 8, 6, 16, 48]

/-- Row and column indicator arrays. -/
def rz (i : Fin 4) : Fin 4 × Fin 4 → ℤ := fun p => if p.1 = i then 1 else 0
def cz (j : Fin 4) : Fin 4 × Fin 4 → ℤ := fun p => if p.2 = j then 1 else 0

/-- The coupling on integer arrays. -/
def Tz (v : Fin 4 × Fin 4 → ℤ) : Fin 4 × Fin 4 → ℤ :=
  fun p => v (σ4.symm p.1, σ4.symm p.2) - v (σ4 p.1, σ4 p.2)

def dotz (u v : Fin 4 × Fin 4 → ℤ) : ℤ := ∑ p, u p * v p

theorem z_orth : ∀ k l : Fin 5, dotz (wz k) (wz l) = if k = l then nz k else 0 := by
  decide +kernel
theorem z_orthT : ∀ k l : Fin 5, dotz (wz k) (Tz (wz l)) = 0 := by decide +kernel
theorem z_TT : ∀ k : Fin 5, ∀ a b : Fin 4, Tz (Tz (wz k)) (a, b) = -3 * wz k (a, b) := by
  decide +kernel
theorem z_rows : ∀ i : Fin 4, ∀ k : Fin 5, k ≠ 0 →
    dotz (rz i) (wz k) = 0 ∧ dotz (rz i) (Tz (wz k)) = 0 := by decide +kernel
theorem z_cols : ∀ j : Fin 4, ∀ k : Fin 5, k ≠ 1 →
    dotz (cz j) (wz k) = 0 ∧ dotz (cz j) (Tz (wz k)) = 0 := by decide +kernel
theorem z_row0 : dotz (rz 0) (wz 0) = 4 := by decide +kernel
theorem z_col0 : dotz (cz 0) (wz 1) = 4 := by decide +kernel
theorem z_w0 : ∀ a b : Fin 4, wz 0 (a, b) = rz 0 (a, b) - rz 1 (a, b) := by decide +kernel
theorem z_Tw0 : ∀ a b : Fin 4, Tz (wz 0) (a, b) = rz 0 (a, b) + rz 1 (a, b) - 2 * rz 2 (a, b) := by
  decide +kernel
theorem z_w1 : ∀ a b : Fin 4, wz 1 (a, b) = cz 0 (a, b) - cz 1 (a, b) := by decide +kernel
theorem z_Tw1 : ∀ a b : Fin 4, Tz (wz 1) (a, b) = cz 0 (a, b) + cz 1 (a, b) - 2 * cz 2 (a, b) := by
  decide +kernel
theorem nz_pos : ∀ k : Fin 5, 0 < nz k := by decide

/-- An integer array as a spine state. -/
noncomputable def castE (v : Fin 4 × Fin 4 → ℤ) : E (Fin 4) := WithLp.toLp 2 fun p => (v p : ℝ)

theorem castE_apply (v : Fin 4 × Fin 4 → ℤ) (p : Fin 4 × Fin 4) : castE v p = v p := rfl

theorem inner_castE (u v : Fin 4 × Fin 4 → ℤ) : ⟪castE u, castE v⟫_ℝ = (dotz u v : ℝ) := by
  simp [castE, dotz, PiLp.inner_apply, mul_comm]

theorem T_castE (v : Fin 4 × Fin 4 → ℤ) : Tσ σ4 (castE v) = castE (Tz v) := by
  ext ⟨a, b⟩
  simp [Tσ_apply, castE, Tz]

/-- The normalised frame `e_k = w_k / √N_k`. -/
noncomputable def e4 (k : Fin 5) : E (Fin 4) := (Real.sqrt (nz k))⁻¹ • castE (wz k)

theorem sqrt_nz (k : Fin 5) : Real.sqrt (nz k) ≠ 0 :=
  Real.sqrt_ne_zero'.2 (by exact_mod_cast nz_pos k)

theorem J4_e4 (k : Fin 5) :
    J4 (e4 k) = ((Real.sqrt 3)⁻¹ * (Real.sqrt (nz k))⁻¹) • castE (Tz (wz k)) := by
  rw [J4_eq, e4, LinearMap.smul_apply, map_smul, T_castE, smul_smul]

theorem frame4 : IsFrame J4 e4 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨cs_skew _ _, fun k => ?_, fun k l => ?_, fun k l => ?_⟩
  · rw [J4_e4, map_smul, J4_eq, LinearMap.smul_apply, T_castE, smul_smul, e4, ← neg_smul]
    have : castE (Tz (Tz (wz k))) = (-3 : ℝ) • castE (wz k) := by
      ext ⟨a, b⟩
      simp only [castE_apply, PiLp.smul_apply, smul_eq_mul, z_TT]
      push_cast; ring
    rw [this, smul_smul]
    congr 1
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · rw [e4, e4, inner_smul_left, inner_smul_right, inner_castE, z_orth]
    have hk := sqrt_nz k
    have hn : Real.sqrt (nz k) * Real.sqrt (nz k) = nz k :=
      Real.mul_self_sqrt (by exact_mod_cast (nz_pos k).le)
    split_ifs with h
    · subst h; simp only [RCLike.conj_to_real]; field_simp; linarith [hn]
    · simp
  · rw [J4_e4, e4, inner_smul_left, inner_smul_right, inner_castE, z_orthT]
    simp

theorem range_J4 : LinearMap.range J4 = LinearMap.range (Tσ σ4) := by
  rw [J4_eq]
  exact LinearMap.range_smul _ _ (inv_ne_zero (by positivity))

theorem span4 (x : E (Fin 4)) : J4 (x - Phi J4 e4 (chiL J4 e4 x)) = 0 :=
  span_of_finrank frame4 (by rw [range_J4, finrank_range4]) x

theorem J4_ker_iff (x : E (Fin 4)) : J4 x = 0 ↔ Tσ σ4 x = 0 := by
  rw [J4_eq, LinearMap.smul_apply, smul_eq_zero]
  simp

theorem comm_J4_iff (U : E (Fin 4) →ₗ[ℝ] E (Fin 4)) :
    U * J4 = J4 * U ↔ U * Tσ σ4 = Tσ σ4 * U := by
  rw [J4_eq, mul_smul_comm, smul_mul_assoc]
  exact ⟨fun h => smul_right_injective _ (inv_ne_zero (by positivity)) h, fun h => by rw [h]⟩

/-- **`n = 4`: the commutant is `U(5)`.** A real-linear map of `E 4` is a burden isometry
commuting with the coupling `τσ` and fixing its kernel iff it is `act W` for a unitary `5 × 5`
matrix `W` (in the native complex structure `J = τσ/√3`); `W ↦ act W` is an injective group
homomorphism (`act_mul`, `act_injective`). -/
theorem n4_U5 (U : E (Fin 4) →ₗ[ℝ] E (Fin 4)) :
    ((∀ x, ‖U x‖ = ‖x‖) ∧ U * Tσ σ4 = Tσ σ4 * U ∧ ∀ x, Tσ σ4 x = 0 → U x = x) ↔
      ∃ W ∈ Matrix.unitaryGroup (Fin 5) ℂ, U = act J4 e4 W := by
  rw [← (frame_unitary frame4 span4).2.2 U, comm_J4_iff]
  simp only [J4_ker_iff]

/-! ### The closure constraints -/

/-- Row and column sums of a spine state. -/
def rowS (x : E (Fin 4)) (i : Fin 4) : ℝ := ∑ j, x (i, j)
def colS (x : E (Fin 4)) (j : Fin 4) : ℝ := ∑ i, x (i, j)

theorem rowS_eq (x : E (Fin 4)) (i : Fin 4) : rowS x i = ⟪castE (rz i), x⟫_ℝ := by
  have h1 : ⟪castE (rz i), x⟫_ℝ = ∑ p : Fin 4 × Fin 4, (rz i p : ℝ) * x p := by
    simp [castE, PiLp.inner_apply, mul_comm]
  rw [h1, Fintype.sum_prod_type, Finset.sum_comm, rowS]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [rz, ha]) (by simp)]
  simp [rz]

theorem colS_eq (x : E (Fin 4)) (j : Fin 4) : colS x j = ⟪castE (cz j), x⟫_ℝ := by
  simp [colS, castE, cz, PiLp.inner_apply, Fintype.sum_prod_type]

/-- `act W` keeps the row-sum-zero directions (the row constraint of `K`). -/
def PresRows (U : E (Fin 4) →ₗ[ℝ] E (Fin 4)) : Prop :=
  ∀ x, (∀ i, rowS x i = 0) → ∀ i, rowS (U x) i = 0

/-- `act W` keeps the column-sum-zero directions. -/
def PresCols (U : E (Fin 4) →ₗ[ℝ] E (Fin 4)) : Prop :=
  ∀ x, (∀ j, colS x j = 0) → ∀ j, colS (U x) j = 0

/-- `act W` keeps the joint direction space of `K` (row and column sums both zero). -/
def PresJoint (U : E (Fin 4) →ₗ[ℝ] E (Fin 4)) : Prop :=
  ∀ x, ((∀ i, rowS x i = 0) ∧ ∀ j, colS x j = 0) →
    (∀ i, rowS (U x) i = 0) ∧ ∀ j, colS (U x) j = 0

theorem row_sees (i : Fin 4) : ∀ k, k ≠ 0 →
    ⟪castE (rz i), e4 k⟫_ℝ = 0 ∧ ⟪castE (rz i), J4 (e4 k)⟫_ℝ = 0 := by
  intro k hk
  rw [J4_e4, e4, inner_smul_right, inner_smul_right, inner_castE, inner_castE,
    (z_rows i k hk).1, (z_rows i k hk).2]
  simp

theorem col_sees (j : Fin 4) : ∀ k, k ≠ 1 →
    ⟪castE (cz j), e4 k⟫_ℝ = 0 ∧ ⟪castE (cz j), J4 (e4 k)⟫_ℝ = 0 := by
  intro k hk
  rw [J4_e4, e4, inner_smul_right, inner_smul_right, inner_castE, inner_castE,
    (z_cols j k hk).1, (z_cols j k hk).2]
  simp

theorem row_alpha : ⟪castE (rz 0), e4 0⟫_ℝ ≠ 0 := by
  rw [e4, inner_smul_right, inner_castE, z_row0]
  exact mul_ne_zero (inv_ne_zero (sqrt_nz 0)) (by norm_num)

theorem col_alpha : ⟪castE (cz 0), e4 1⟫_ℝ ≠ 0 := by
  rw [e4, inner_smul_right, inner_castE, z_col0]
  exact mul_ne_zero (inv_ne_zero (sqrt_nz 1)) (by norm_num)

/-- Equal row sums force the row line coordinate to vanish. -/
theorem chi0_of_rows {x : E (Fin 4)} {s : ℝ} (hx : ∀ i, rowS x i = s) : chiL J4 e4 x 0 = 0 := by
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
  rw [rowS_eq] at h0 h1 h2
  have hw : castE (wz 0) = castE (rz 0) - castE (rz 1) := by
    ext ⟨a, b⟩; simp only [castE_apply, PiLp.sub_apply, z_w0]; push_cast; ring
  have hTw : castE (Tz (wz 0)) = castE (rz 0) + castE (rz 1) - (2 : ℝ) • castE (rz 2) := by
    ext ⟨a, b⟩
    simp only [castE_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z_Tw0]
    push_cast; ring
  apply Complex.ext
  · rw [chiL_re, Complex.zero_re, e4, inner_smul_left, hw, inner_sub_left, h0, h1, sub_self,
      mul_zero]
  · rw [chiL_im, Complex.zero_im, J4_e4, inner_smul_left, hTw, inner_sub_left, inner_add_left,
      inner_smul_left, h0, h1, h2]
    simp only [RCLike.conj_to_real]
    ring

/-- Equal column sums force the column line coordinate to vanish. -/
theorem chi1_of_cols {x : E (Fin 4)} {s : ℝ} (hx : ∀ j, colS x j = s) : chiL J4 e4 x 1 = 0 := by
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
  rw [colS_eq] at h0 h1 h2
  have hw : castE (wz 1) = castE (cz 0) - castE (cz 1) := by
    ext ⟨a, b⟩; simp only [castE_apply, PiLp.sub_apply, z_w1]; push_cast; ring
  have hTw : castE (Tz (wz 1)) = castE (cz 0) + castE (cz 1) - (2 : ℝ) • castE (cz 2) := by
    ext ⟨a, b⟩
    simp only [castE_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z_Tw1]
    push_cast; ring
  apply Complex.ext
  · rw [chiL_re, Complex.zero_re, e4, inner_smul_left, hw, inner_sub_left, h0, h1, sub_self,
      mul_zero]
  · rw [chiL_im, Complex.zero_im, J4_e4, inner_smul_left, hTw, inner_sub_left, inner_add_left,
      inner_smul_left, h0, h1, h2]
    simp only [RCLike.conj_to_real]
    ring

theorem rows_e4 (k : Fin 5) (hk : k ≠ 0) (i : Fin 4) : rowS (e4 k) i = 0 := by
  rw [rowS_eq]; exact (row_sees i k hk).1

theorem rows_Je4 (k : Fin 5) (hk : k ≠ 0) (i : Fin 4) : rowS (J4 (e4 k)) i = 0 := by
  rw [rowS_eq]; exact (row_sees i k hk).2

theorem cols_e4 (k : Fin 5) (hk : k ≠ 1) (j : Fin 4) : colS (e4 k) j = 0 := by
  rw [colS_eq]; exact (col_sees j k hk).1

theorem cols_Je4 (k : Fin 5) (hk : k ≠ 1) (j : Fin 4) : colS (J4 (e4 k)) j = 0 := by
  rw [colS_eq]; exact (col_sees j k hk).2

theorem mulVec_zero_of (W : Matrix (Fin 5) (Fin 5) ℂ) (v : Fin 5 → ℂ) (k : Fin 5)
    (h : ∀ l, W k l = 0 ∨ v l = 0) : (W *ᵥ v) k = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun l _ => by rcases h l with h | h <;> simp [h]

/-- **Row constraint**: `act W` preserves it iff row `0` of `W` is `(W₀₀, 0, 0, 0, 0)`. -/
theorem rows_iff (W : Matrix (Fin 5) (Fin 5) ℂ) :
    PresRows (act J4 e4 W) ↔ ∀ l, l ≠ 0 → W 0 l = 0 := by
  constructor
  · intro hP l hl
    refine entry_zero frame4 _ 0 (row_sees 0) row_alpha W l hl ?_ ?_
    · rw [← rowS_eq]; exact hP _ (rows_e4 l hl) 0
    · rw [← rowS_eq]; exact hP _ (rows_Je4 l hl) 0
  · intro hW x hx i
    have h0 := chi0_of_rows hx
    rw [rowS_eq, inner_act _ 0 (row_sees i) W x h0, ← rowS_eq, hx]
    exact mulVec_zero_of _ _ 0 fun l => by
      by_cases hl : l = 0
      · right; rw [hl, h0]
      · left; exact hW l hl

/-- **Column constraint**: `act W` preserves it iff row `1` of `W` is `(0, W₁₁, 0, 0, 0)`. -/
theorem cols_iff (W : Matrix (Fin 5) (Fin 5) ℂ) :
    PresCols (act J4 e4 W) ↔ ∀ l, l ≠ 1 → W 1 l = 0 := by
  constructor
  · intro hP l hl
    refine entry_zero frame4 _ 1 (col_sees 0) col_alpha W l hl ?_ ?_
    · rw [← colS_eq]; exact hP _ (cols_e4 l hl) 0
    · rw [← colS_eq]; exact hP _ (cols_Je4 l hl) 0
  · intro hW x hx j
    have h1 := chi1_of_cols hx
    rw [colS_eq, inner_act _ 1 (col_sees j) W x h1, ← colS_eq, hx]
    exact mulVec_zero_of _ _ 1 fun l => by
      by_cases hl : l = 1
      · right; rw [hl, h1]
      · left; exact hW l hl

/-- **Joint direction space of `K`** (row and column sums zero together): `act W` preserves it
iff rows `0` and `1` of `W` vanish outside the block `{0, 1}`. -/
theorem joint_iff (W : Matrix (Fin 5) (Fin 5) ℂ) :
    PresJoint (act J4 e4 W) ↔ ∀ l, l ≠ 0 → l ≠ 1 → W 0 l = 0 ∧ W 1 l = 0 := by
  constructor
  · intro hP l hl0 hl1
    refine ⟨entry_zero frame4 _ 0 (row_sees 0) row_alpha W l hl0 ?_ ?_,
      entry_zero frame4 _ 1 (col_sees 0) col_alpha W l hl1 ?_ ?_⟩
    · rw [← rowS_eq]; exact (hP _ ⟨rows_e4 l hl0, cols_e4 l hl1⟩).1 0
    · rw [← rowS_eq]; exact (hP _ ⟨rows_Je4 l hl0, cols_Je4 l hl1⟩).1 0
    · rw [← colS_eq]; exact (hP _ ⟨rows_e4 l hl0, cols_e4 l hl1⟩).2 0
    · rw [← colS_eq]; exact (hP _ ⟨rows_Je4 l hl0, cols_Je4 l hl1⟩).2 0
  · rintro hW x ⟨hr, hc⟩
    have h0 := chi0_of_rows hr
    have h1 := chi1_of_cols hc
    have hv : ∀ k, k = 0 ∨ k = 1 → (W *ᵥ chiL J4 e4 x) k = 0 := by
      intro k hk
      refine mulVec_zero_of _ _ k fun l => ?_
      by_cases hl0 : l = 0
      · right; rw [hl0, h0]
      by_cases hl1 : l = 1
      · right; rw [hl1, h1]
      · left; rcases hk with rfl | rfl
        · exact (hW l hl0 hl1).1
        · exact (hW l hl0 hl1).2
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [rowS_eq, inner_act _ 0 (row_sees i) W x h0 (hv 0 (Or.inl rfl)), ← rowS_eq, hr]
    · rw [colS_eq, inner_act _ 1 (col_sees j) W x h1 (hv 1 (Or.inr rfl)), ← colS_eq, hc]

/-- **Row constraint on unitaries: `U(1) × U(4)`.** -/
theorem rows_unitary {W : Matrix (Fin 5) (Fin 5) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    PresRows (act J4 e4 W) ↔ ∀ l, l ≠ 0 → W 0 l = 0 ∧ W l 0 = 0 := by
  rw [rows_iff]
  refine ⟨fun h l hl => ⟨h l hl, ?_⟩, fun h l hl => (h l hl).1⟩
  exact unitary_block hW {0} (fun k hk l hl => by
    rw [Finset.mem_singleton.1 hk]; exact h l (by simpa using hl)) 0 (by simp) l (by simpa using hl)

/-- **Column constraint on unitaries: `U(1) × U(4)`** (a different line). -/
theorem cols_unitary {W : Matrix (Fin 5) (Fin 5) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    PresCols (act J4 e4 W) ↔ ∀ l, l ≠ 1 → W 1 l = 0 ∧ W l 1 = 0 := by
  rw [cols_iff]
  refine ⟨fun h l hl => ⟨h l hl, ?_⟩, fun h l hl => (h l hl).1⟩
  exact unitary_block hW {1} (fun k hk l hl => by
    rw [Finset.mem_singleton.1 hk]; exact h l (by simpa using hl)) 1 (by simp) l (by simpa using hl)

/-- **Row and column constraints, each kept: `U(1) × U(1) × U(3)`.** -/
theorem rows_cols_unitary {W : Matrix (Fin 5) (Fin 5) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    PresRows (act J4 e4 W) ∧ PresCols (act J4 e4 W) ↔
      (∀ l, l ≠ 0 → W 0 l = 0 ∧ W l 0 = 0) ∧ (∀ l, l ≠ 1 → W 1 l = 0 ∧ W l 1 = 0) := by
  rw [rows_unitary hW, cols_unitary hW]

/-- **The joint direction space of `K`: `U(2) × U(3)`.** A unitary `W` keeps the doubly
stochastic directions iff it is block diagonal for `{0, 1} ⊔ {2, 3, 4}`. -/
theorem joint_unitary {W : Matrix (Fin 5) (Fin 5) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    PresJoint (act J4 e4 W) ↔
      ∀ k l, (k = 0 ∨ k = 1) → l ≠ 0 → l ≠ 1 → W k l = 0 ∧ W l k = 0 := by
  rw [joint_iff]
  constructor
  · intro h k l hk hl0 hl1
    have hb := unitary_block hW {0, 1} (fun k hk l hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
      rcases hk with rfl | rfl
      · exact (h l hl.1 hl.2).1
      · exact (h l hl.1 hl.2).2)
    refine ⟨?_, hb k (by simpa using hk) l (by simp [hl0, hl1])⟩
    rcases hk with rfl | rfl
    · exact (h l hl0 hl1).1
    · exact (h l hl0 hl1).2
  · intro h l hl0 hl1
    exact ⟨(h 0 l (Or.inl rfl) hl0 hl1).1, (h 1 l (Or.inr rfl) hl0 hl1).1⟩

/-! ### The cone `K` -/

theorem rowS_toE {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin 4))
    (i : Fin 4) : rowS (toE M) i = 1 := by
  simp only [rowS, ToE.SpineJoin.toE_apply]
  exact sum_row_of_mem_doublyStochastic hM i

theorem colS_toE {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin 4))
    (j : Fin 4) : colS (toE M) j = 1 := by
  simp only [colS, ToE.SpineJoin.toE_apply]
  exact sum_col_of_mem_doublyStochastic hM j

/-- **The cone leaves a `U(2)`.** Every `W` that is the identity outside the block `{0, 1}`
(any `2 × 2` block there, e.g. any unitary one) fixes every doubly stochastic registration: the
lines `0, 1` are orthogonal to the span of `K`. -/
theorem cone_fixed_U2 (W : Matrix (Fin 5) (Fin 5) ℂ)
    (hW : ∀ k l, (k ≠ 0 ∧ k ≠ 1) ∨ (l ≠ 0 ∧ l ≠ 1) → W k l = if k = l then 1 else 0)
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin 4)) :
    act J4 e4 W (toE M) = toE M := by
  have h0 := chi0_of_rows (rowS_toE hM)
  have h1 := chi1_of_cols (colS_toE hM)
  have hv : W *ᵥ chiL J4 e4 (toE M) = chiL J4 e4 (toE M) := by
    funext k
    simp only [Matrix.mulVec, dotProduct]
    by_cases hk : k ≠ 0 ∧ k ≠ 1
    · rw [Finset.sum_eq_single k]
      · simp [hW k k (Or.inl hk)]
      · intro l _ hl; simp [hW k l (Or.inl hk), Ne.symm hl]
      · simp
    · have hk' : k = 0 ∨ k = 1 := by tauto
      have hck : chiL J4 e4 (toE M) k = 0 := by rcases hk' with rfl | rfl <;> assumption
      rw [hck]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l ≠ 0 ∧ l ≠ 1
      · have hkl : k ≠ l := by rintro rfl; tauto
        simp [hW k l (Or.inr hl), hkl]
      · have hl' : l = 0 ∨ l = 1 := by tauto
        rcases hl' with rfl | rfl <;> simp [h0, h1]
  rw [act_apply, hv, sub_add_cancel]

/-- A primitive cube root of unity. -/
noncomputable def ω3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem ω3_unitary : ω3 • (1 : Matrix (Fin 5) (Fin 5) ℂ) ∈ Matrix.unitaryGroup (Fin 5) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_smul, star_one, smul_mul_smul_comm, one_mul]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have : star ω3 * ω3 = 1 := by
    apply Complex.ext <;> simp [ω3, Complex.mul_re, Complex.mul_im] <;> nlinarith [h3]
  rw [this, one_smul]

/-- **The cube-root element is the relabelling `A = (σ × σ)⁎` itself.** -/
theorem act_ω3 : act J4 e4 (ω3 • 1) = Aσ σ4 := by
  refine LinearMap.ext fun x => ?_
  have hJ : J4 (Phi J4 e4 (chiL J4 e4 x)) = J4 x := by
    have := span4 x; rw [map_sub, sub_eq_zero] at this; exact this.symm
  have hP : Phi J4 e4 (chiL J4 e4 x) = -J4 (J4 x) := by
    rw [← hJ, JJ_Phi frame4, neg_neg]
  rw [act_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Phi_csmul frame4, hJ, hP,
    Aσ_eq σ4 σ4_cube]
  simp only [J4_eq, LinearMap.smul_apply, map_smul, LinearMap.add_apply, Module.End.one_apply,
    Module.End.mul_apply, ω3]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hi : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by rw [← mul_inv, h3]; norm_num
  match_scalars
  · rfl
  · rw [hi]; norm_num
  · field_simp

theorem Aσ4_toE (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Aσ σ4 (toE M) = toE (M.reindex σ4 σ4) := by
  ext ⟨a, b⟩
  simp [Aσ_apply, ToE.SpineJoin.toE_apply, Matrix.reindex_apply]

/-- **The cone keeps a `ℤ₃`.** The cube-root element `ω · 1` (the relabelling `A`) maps every
doubly stochastic registration to a doubly stochastic one. With `cone_fixed_U2` the stabiliser
of `K` in `U(5)` contains `U(2) × ℤ₃` (`ℤ₃` acting by `ω` on the complementary `ℂ³`). -/
theorem cone_ω3 {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin 4)) :
    act J4 e4 (ω3 • 1) (toE M) = toE (M.reindex σ4 σ4) ∧
      M.reindex σ4 σ4 ∈ doublyStochastic ℝ (Fin 4) := by
  rw [act_ω3, Aσ4_toE]
  exact ⟨rfl, reindex_mem_doublyStochastic hM⟩

end N4

end ToE.NativeComplex
