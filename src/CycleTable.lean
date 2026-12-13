import Mathlib
import NativeComplex

/-!
# The cycle-type table for the native coupling `τσ`, `n ≤ 5`

Everything is over ℝ, on the spine state space `E n = ℝ^(n × n)`, with the coupling
`τσ = A - A⁻¹` where `A` relabels both indices by σ. Nothing about a gauge group is assumed: the
groups below are the symmetries that the coupling and the closure constraints leave, read off
through the native complex structure `J` of `NativeComplex`.

## General results (any σ, any `n`)

* `cube_add_three`: `(τσ)³ + 3 τσ = τ(σ³)`; `quintic`: `(τσ)⁵ + 5(τσ)³ + 5 τσ = τ(σ⁵)`.
  These are polynomial identities in `A`, true for every permutation.
* `Tσ_involution`, `finrank_involution`: an involution gives `τσ = 0`, rank 0 (this is
  `LastingDynamics.tau_ne_zero_iff` read backwards).
* `σ⁶ = 1` (orders 1, 2, 3, 6): `cube_div6` (`(τσ)³ = -3 τσ`), `spec_div6`, `polarJ_div6`
  (`J = τσ/√3`, one frequency `√3`), `finrank_div6` (`3·dim + 2 f₂² = 2 n²`, `f₂` = fixed points
  of σ²). So the order-6 type `[3,2]` still has a single frequency.
* `σ⁴ = 1` (orders 1, 2, 4): `cube_div4` (`(τσ)³ = -4 τσ`), `spec_div4`, `polarJ_div4`
  (`J = τσ/2`, one frequency `2`), `finrank_div4` (`2·dim + f₂² = n²`).
* `σ¹⁰ = 1` (orders 1, 2, 5, 10): `quintic_div10`, `spec_div10` (eigenvalues of `(τσ)²` are `0` or
  roots of `μ² + 5μ + 5`), `finrank_div10` (`5·dim + 2 f₂² + 2 f₄² = 4 n²`).
* Traces: `trace_sq`, `trace_four` (`tr A(τ) = (fixed points of τ)²`).
* `commutant_of_int`: for one frequency `√c`, an integer frame (`frame_of_int`, finite checks by
  `decide +kernel`) and `dim range = 2d`, the burden isometries commuting with `τσ` and fixing
  its kernel are exactly `act W`, `W ∈ U(d)` (via `NativeComplex.frame_unitary`).
* `CData`: integer data adapting a frame to the row line and the column line; from it
  `CData.rows_unitary`, `cols_unitary`, `joint_unitary` (block forms), `cone_fixed_U2`, and
  `act_scalar` (`z·1` acts as `1 + (1 - Re z) J² + (Im z) J`).

## The rows

Each case fixes σ on `Fin n` (`σ_n3`, `σ_n4c4`, `σ_n311`, `σ_n32`, `σ_n41`, `σ_n5`).

* `[3]`, `n = 3`: `finrank_n3` (6), `J_n3`, `minpoly_facts_n3`, `U_n3` (`U(3)`), `rows_n3`
  (`U(1) × U(2)`), `cols_n3`, `rows_cols_n3` (`U(1)³`), `joint_n3` (`U(2) × U(1)`), `cone_U2_n3`
  (a `U(2)` fixes `K`), `act_ω_n3`, `cone_ω_n3` (`ω·1` is the relabelling `A` and keeps `K`).
* `[4]`, `n = 4`: `finrank_n4c4` (8), `J_n4c4` (`J = τσ/2`), `minpoly_facts_n4c4`, `U_n4c4`
  (`U(4)`), `rows_n4c4` (`U(1) × U(3)`), `rows_cols_n4c4` (`U(1)² × U(2)`), `joint_n4c4`
  (`U(2) × U(2)`), `cone_U2_n4c4`, `act_neg_n4c4`, `cone_neg_n4c4` (`-1` is the relabelling by
  σ² and keeps `K`; that `i·1` is not the relabelling `A`, since `A = -1` on part of
  `ker τσ`, is computed, not proved).
* `[3,1,1]`, `[3,2]`, `n = 5`: dimension 14, `J = τσ/√3`, `U(7)` (`finrank_n311`, `U_n311`,
  `finrank_n32`, `U_n32`, with `minpoly_facts_*`).
* `[4,1]`, `n = 5`: dimension 12, `J = τσ/2`, `U(6)` (`finrank_n41`, `U_n41`).
* `[5]`, `n = 5`: `finrank_n5` (20); `two_freq_n5`: the nonzero spectrum of `(τσ)²` is exactly
  `{μ₁, μ₂} = {(-5 ± √5)/2}` (frequencies `2 sin(2π/5)`, `2 sin(4π/5)`); `finrank_eig_n5`: each
  frequency eigenspace has real dimension 10 (complex dimension 5); `nonunique_n5`: the complex
  structure built from `τσ` is not unique (negative result kept: for `[5]` there is no canonical
  single `J`); `minpoly_facts_n5`.

## Status table

"P" = proved here (or in the cited module), "C" = computed, not proved.

| n | type    | real dim | freq × mult      | commutant   | row         | rows+cols    | joint       | cone          |
|---|---------|----------|------------------|-------------|-------------|--------------|-------------|---------------|
| 3 | [3]     | 6 P      | √3 × 3 P         | U(3) P      | U(1)×U(2) P | U(1)³ P      | U(2)×U(1) P | ⊇ U(2), ℤ₃ P; = U(2)·ℤ₃ C |
| 4 | [4]     | 8 P      | 2 × 4 P          | U(4) P      | U(1)×U(3) P | U(1)²×U(2) P | U(2)×U(2) P | ⊇ U(2), ℤ₂ P; = U(2)×ℤ₂ C |
| 5 | [3,1,1] | 14 P     | √3 × 7 P         | U(7) P      | —           | —            | —           | —             |
| 5 | [3,2]   | 14 P     | √3 × 7 P         | U(7) P      | —           | —            | —           | —             |
| 5 | [4,1]   | 12 P     | 2 × 6 P          | U(6) P      | —           | —            | —           | —             |
| 5 | [5]     | 20 P     | two freqs × 5 P  | U(5)×U(5) C | —           | —            | —           | —             |
| any | involution | 0 P   | none P           | —           | —           | —            | —           | —             |

Notes on the cells.

* "freq × mult" for `[5]`: both frequencies occur and each eigenspace has complex dimension 5
  (proved). The commutant of `τσ` is the commutant of `J` and `|τσ|` (`NativeComplex.commutant_iff`),
  so it preserves both 5-dimensional eigenspaces; identifying the isometry group with
  `U(5) × U(5)` needs a frame for each eigenspace (entries in `ℚ(√5)`) and is computed, not proved.
* Minimal polynomials: `minpoly_facts_*` prove that `X³ + cX` (resp. `X⁵ + 5X³ + 5X`) annihilates
  `τσ` and that no proper monic factor does; the step to Mathlib's `minpoly` is not stated.
* Cones: the inclusions are proved; that the stabiliser of `K` is exactly the listed group is
  computed, not proved here (for `n = 4`, σ = (0 1 2) it is `OmegaLaw`).
* The table for `n = 4`, σ = (0 1 2) (dimension 10, `U(5)`, `U(1)×U(4)`, ..., `U(2)×ℤ₃`) is
  `NativeComplex` / `OmegaLaw`, not repeated here.

## Assumptions

σ is extra data (the six conditions do not supply it). Frames are explicit integer arrays found
by integer complex Gram–Schmidt (`frames.py`, computed) and then checked by `decide +kernel`; no
`native_decide`.
-/

namespace ToE.CycleTable

open scoped InnerProductSpace
open Polynomial Module
open ToE.SpineJoin (E tau tau_skew)
open ToE.NativeComplex (Skew spec exists_eigvec polarJ polarJ_single gInv Tσ skew_Tσ Tσ_apply
  Aσ Aσ_apply fixCount trace_Aσ proj fc fc_congr fc_id fc_smul fc_mul finrank_range_eq_trace ind
  Tσ_eq_zero_iff)

section General

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem Tσ_pt (σ : Equiv.Perm ι) (x : E ι) (a b : ι) :
    Tσ σ x (a, b) = x (σ.symm a, σ.symm b) - x (σ a, σ b) := by
  simp [Tσ_apply]

omit [DecidableEq ι] in
theorem Aσ_pt (σ : Equiv.Perm ι) (x : E ι) (a b : ι) :
    Aσ σ x (a, b) = x (σ.symm a, σ.symm b) := by
  simp [Aσ_apply]

omit [DecidableEq ι] in
/-- **General identity (any σ).** `(τσ)³ + 3 τσ = τ(σ³)`. -/
theorem cube_add_three (σ : Equiv.Perm ι) :
    Tσ σ * Tσ σ * Tσ σ + (3 : ℝ) • Tσ σ = Tσ (σ * σ * σ) := by
  refine LinearMap.ext fun x => ?_
  ext ⟨a, b⟩
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, Tσ_pt, Equiv.apply_symm_apply, Equiv.symm_apply_apply, smul_eq_mul,
    Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.trans_apply]
  ring

omit [DecidableEq ι] in
/-- **General identity (any σ).** `(τσ)⁵ + 5 (τσ)³ + 5 τσ = τ(σ⁵)`. -/
theorem quintic (σ : Equiv.Perm ι) :
    Tσ σ * Tσ σ * Tσ σ * Tσ σ * Tσ σ + (5 : ℝ) • (Tσ σ * Tσ σ * Tσ σ) + (5 : ℝ) • Tσ σ =
      Tσ (σ * σ * σ * σ * σ) := by
  refine LinearMap.ext fun x => ?_
  ext ⟨a, b⟩
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, Tσ_pt, Equiv.apply_symm_apply, Equiv.symm_apply_apply, smul_eq_mul,
    Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.trans_apply]
  ring

omit [DecidableEq ι] in
/-- `(τσ)² = A(σ²) + A(σ⁻²) - 2` for any σ. -/
theorem sq_eq (σ : Equiv.Perm ι) :
    Tσ σ * Tσ σ = Aσ (σ * σ) + Aσ (σ * σ)⁻¹ - (2 : ℝ) • 1 := by
  refine LinearMap.ext fun x => ?_
  ext ⟨a, b⟩
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Tσ_pt, Aσ_pt,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply, smul_eq_mul, Equiv.Perm.inv_def,
    Equiv.symm_symm, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.trans_apply]
  ring

omit [DecidableEq ι] in
/-- `(τσ)⁴ = A(σ⁴) + A(σ⁻⁴) - 4A(σ²) - 4A(σ⁻²) + 6` for any σ. -/
theorem four_eq (σ : Equiv.Perm ι) :
    Tσ σ * Tσ σ * (Tσ σ * Tσ σ) = Aσ (σ * σ * (σ * σ)) + Aσ (σ * σ * (σ * σ))⁻¹ -
      (4 : ℝ) • Aσ (σ * σ) - (4 : ℝ) • Aσ (σ * σ)⁻¹ + (6 : ℝ) • 1 := by
  refine LinearMap.ext fun x => ?_
  ext ⟨a, b⟩
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Tσ_pt, Aσ_pt,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply, smul_eq_mul, Equiv.Perm.inv_def,
    Equiv.symm_symm, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.trans_apply]
  ring

theorem fixCount_inv (τ : Equiv.Perm ι) : fixCount τ⁻¹ = fixCount τ := by
  unfold fixCount
  congr 1
  apply Finset.filter_congr
  intro a _
  rw [Equiv.Perm.inv_eq_iff_eq, eq_comm]

/-- The trace of `(τσ)²` is `2 f₂² - 2 n²` (`f₂` the fixed points of σ²). -/
theorem trace_sq (σ : Equiv.Perm ι) :
    LinearMap.trace ℝ (E ι) (Tσ σ * Tσ σ) =
      2 * (fixCount (σ * σ) : ℝ) ^ 2 - 2 * (Fintype.card ι : ℝ) ^ 2 := by
  rw [sq_eq, map_sub, map_add, map_smul, trace_Aσ, trace_Aσ, fixCount_inv, LinearMap.trace_one]
  simp only [finrank_euclideanSpace, Fintype.card_prod, smul_eq_mul]
  push_cast; ring

/-- The trace of `(τσ)⁴` is `2 f₄² - 8 f₂² + 6 n²`. -/
theorem trace_four (σ : Equiv.Perm ι) :
    LinearMap.trace ℝ (E ι) (Tσ σ * Tσ σ * (Tσ σ * Tσ σ)) =
      2 * (fixCount (σ * σ * (σ * σ)) : ℝ) ^ 2 - 8 * (fixCount (σ * σ) : ℝ) ^ 2 +
        6 * (Fintype.card ι : ℝ) ^ 2 := by
  rw [four_eq, map_add, map_sub, map_sub, map_add, map_smul, map_smul, map_smul, trace_Aσ,
    trace_Aσ, trace_Aσ, trace_Aσ, fixCount_inv, fixCount_inv, LinearMap.trace_one]
  simp only [finrank_euclideanSpace, Fintype.card_prod, smul_eq_mul]
  push_cast; ring

/-! ### Involutions -/

/-- **Every involution gives `τσ = 0`** (rank 0). This is `LastingDynamics.tau_ne_zero_iff`
read backwards. -/
theorem Tσ_involution (σ : Equiv.Perm ι) (h : σ * σ = 1) : Tσ σ = 0 := by
  rw [Tσ_eq_zero_iff]
  by_contra hne
  obtain ⟨a, ha⟩ := (ToE.LastingDynamics.tau_ne_zero_iff σ).1 hne
  exact ha (by simpa using congrArg (fun τ : Equiv.Perm ι => τ a) h)

theorem finrank_involution (σ : Equiv.Perm ι) (h : σ * σ = 1) :
    finrank ℝ (LinearMap.range (Tσ σ)) = 0 := by
  rw [Tσ_involution σ h, LinearMap.range_zero, finrank_bot]

/-! ### Minimal polynomials -/

/-- **σ⁶ = 1 (orders 1, 2, 3, 6): `(τσ)³ = -3 τσ`.** -/
theorem cube_div6 (σ : Equiv.Perm ι) (h6 : σ ^ 6 = 1) :
    Tσ σ * Tσ σ * Tσ σ = -(3 : ℝ) • Tσ σ := by
  have h : Tσ (σ * σ * σ) = 0 := Tσ_involution _ (by rw [← h6]; simp [pow_succ, mul_assoc])
  have e := cube_add_three σ
  rw [h] at e
  rw [neg_smul, eq_neg_iff_add_eq_zero, e]

omit [DecidableEq ι] in
/-- **σ⁴ = 1 (orders 1, 2, 4): `(τσ)³ = -4 τσ`.** -/
theorem cube_div4 (σ : Equiv.Perm ι) (h4 : σ ^ 4 = 1) :
    Tσ σ * Tσ σ * Tσ σ = -(4 : ℝ) • Tσ σ := by
  have h1 : ∀ a, σ (σ (σ (σ a))) = a := fun a => by
    have : (σ ^ 4) a = a := by rw [h4]; rfl
    simpa [pow_succ, Equiv.Perm.mul_apply] using this
  have h2 : ∀ a, σ.symm a = σ (σ (σ a)) := fun a => by rw [Equiv.symm_apply_eq, h1]
  refine LinearMap.ext fun x => ?_
  ext ⟨a, b⟩
  simp only [Module.End.mul_apply, LinearMap.smul_apply, PiLp.smul_apply, Tσ_pt, h2, h1,
    smul_eq_mul]
  ring

/-- **σ¹⁰ = 1 (orders 1, 2, 5, 10): `(τσ)⁵ + 5 (τσ)³ + 5 τσ = 0`.** -/
theorem quintic_div10 (σ : Equiv.Perm ι) (h10 : σ ^ 10 = 1) :
    Tσ σ * Tσ σ * Tσ σ * Tσ σ * Tσ σ + (5 : ℝ) • (Tσ σ * Tσ σ * Tσ σ) + (5 : ℝ) • Tσ σ = 0 := by
  rw [quintic]
  exact Tσ_involution _ (by rw [← h10]; simp [pow_succ, mul_assoc])

/-! ### Spectra -/

theorem spec_of_cube (σ : Equiv.Perm ι) {c : ℝ} (h : Tσ σ * Tσ σ * Tσ σ = -c • Tσ σ) {μ : ℝ}
    (hμ : μ ∈ spec (skew_Tσ σ)) : μ = 0 ∨ μ = -c := by
  obtain ⟨v, hv0, hv⟩ := exists_eigvec (skew_Tσ σ) hμ
  have e := congrArg (fun F => F v) h
  simp only [Module.End.mul_apply, LinearMap.smul_apply] at e
  rw [Module.End.mul_apply] at hv
  rw [hv, map_smul] at e
  have h' : (μ + c) • Tσ σ v = 0 := by rw [add_smul, e]; simp
  rcases smul_eq_zero.1 h' with h1 | h1
  · right; linarith
  · left
    rw [h1, map_zero] at hv
    exact (smul_eq_zero.1 hv.symm).resolve_right hv0

/-- For σ⁶ = 1 the nonzero spectrum of `(τσ)²` is `{-3}`: one frequency `√3`. -/
theorem spec_div6 (σ : Equiv.Perm ι) (h6 : σ ^ 6 = 1) {μ : ℝ} (hμ : μ ∈ spec (skew_Tσ σ)) :
    μ = 0 ∨ μ = -3 := spec_of_cube σ (cube_div6 σ h6) hμ

/-- For σ⁴ = 1 the nonzero spectrum of `(τσ)²` is `{-4}`: one frequency `2`. -/
theorem spec_div4 (σ : Equiv.Perm ι) (h4 : σ ^ 4 = 1) {μ : ℝ} (hμ : μ ∈ spec (skew_Tσ σ)) :
    μ = 0 ∨ μ = -4 := spec_of_cube σ (cube_div4 σ h4) hμ

/-- For σ¹⁰ = 1 every eigenvalue of `(τσ)²` is `0` or a root of `μ² + 5μ + 5`. -/
theorem spec_div10 (σ : Equiv.Perm ι) (h10 : σ ^ 10 = 1) {μ : ℝ}
    (hμ : μ ∈ spec (skew_Tσ σ)) : μ = 0 ∨ μ ^ 2 + 5 * μ + 5 = 0 := by
  obtain ⟨v, hv0, hv⟩ := exists_eigvec (skew_Tσ σ) hμ
  have e := congrArg (fun F => F v) (quintic_div10 σ h10)
  have hv' : Tσ σ (Tσ σ v) = μ • v := by rw [← Module.End.mul_apply]; exact hv
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, hv', map_smul] at e
  have h' : (μ ^ 2 + 5 * μ + 5) • Tσ σ v = 0 := by
    rw [← e]; module
  rcases smul_eq_zero.1 h' with h1 | h1
  · right; exact h1
  · left
    rw [h1, map_zero] at hv'
    exact (smul_eq_zero.1 hv'.symm).resolve_right hv0

/-! ### The polar part -/

/-- **σ⁶ = 1: `J = τσ/√3`.** -/
theorem polarJ_div6 (σ : Equiv.Perm ι) (h6 : σ ^ 6 = 1) :
    polarJ (skew_Tσ σ) = (Real.sqrt 3)⁻¹ • Tσ σ := by
  rw [polarJ_single (skew_Tσ σ) (fun μ hμ => spec_div6 σ h6 hμ), gInv, neg_neg]

/-- **σ⁴ = 1: `J = τσ/2`.** -/
theorem polarJ_div4 (σ : Equiv.Perm ι) (h4 : σ ^ 4 = 1) :
    polarJ (skew_Tσ σ) = (Real.sqrt 4)⁻¹ • Tσ σ := by
  rw [polarJ_single (skew_Tσ σ) (fun μ hμ => spec_div4 σ h4 hμ), gInv, neg_neg]

theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### Dimension counts by the trace of the range projection -/

/-- **σ⁶ = 1: `3 · dim range(τσ) + 2 f₂² = 2 n²`.** -/
theorem finrank_div6 (σ : Equiv.Perm ι) (h6 : σ ^ 6 = 1) :
    3 * finrank ℝ (LinearMap.range (Tσ σ)) + 2 * fixCount (σ * σ) ^ 2 =
      2 * Fintype.card ι ^ 2 := by
  have hP : proj (skew_Tσ σ) = (-(1 / 3 : ℝ)) • (Tσ σ * Tσ σ) := by
    rw [proj, ← fc_id, ← fc_smul]
    refine fc_congr _ fun μ hμ => ?_
    rcases spec_div6 σ h6 hμ with rfl | rfl <;> norm_num [ind]
  have htr := finrank_range_eq_trace (skew_Tσ σ)
  rw [hP, map_smul, trace_sq, smul_eq_mul] at htr
  have : (3 * finrank ℝ (LinearMap.range (Tσ σ)) + 2 * fixCount (σ * σ) ^ 2 : ℝ) =
      2 * Fintype.card ι ^ 2 := by rw [htr]; ring
  exact_mod_cast this

/-- **σ⁴ = 1: `2 · dim range(τσ) + f₂² = n²`.** -/
theorem finrank_div4 (σ : Equiv.Perm ι) (h4 : σ ^ 4 = 1) :
    2 * finrank ℝ (LinearMap.range (Tσ σ)) + fixCount (σ * σ) ^ 2 = Fintype.card ι ^ 2 := by
  have hP : proj (skew_Tσ σ) = (-(1 / 4 : ℝ)) • (Tσ σ * Tσ σ) := by
    rw [proj, ← fc_id, ← fc_smul]
    refine fc_congr _ fun μ hμ => ?_
    rcases spec_div4 σ h4 hμ with rfl | rfl <;> norm_num [ind]
  have htr := finrank_range_eq_trace (skew_Tσ σ)
  rw [hP, map_smul, trace_sq, smul_eq_mul] at htr
  have : (2 * finrank ℝ (LinearMap.range (Tσ σ)) + fixCount (σ * σ) ^ 2 : ℝ) =
      Fintype.card ι ^ 2 := by rw [htr]; ring
  exact_mod_cast this

/-- **σ¹⁰ = 1: `5 · dim range(τσ) + 2 f₂² + 2 f₄² = 4 n²`.** -/
theorem finrank_div10 (σ : Equiv.Perm ι) (h10 : σ ^ 10 = 1) :
    5 * finrank ℝ (LinearMap.range (Tσ σ)) + 2 * fixCount (σ * σ) ^ 2 +
      2 * fixCount (σ * σ * (σ * σ)) ^ 2 = 4 * Fintype.card ι ^ 2 := by
  have hP : proj (skew_Tσ σ) =
      (-(1 / 5 : ℝ)) • (Tσ σ * Tσ σ * (Tσ σ * Tσ σ)) - Tσ σ * Tσ σ := by
    rw [proj, ToE.NativeComplex.fc_eq_aeval (skew_Tσ σ)
      (p := C (-(1 / 5 : ℝ)) * (X * X) - X)]
    · simp only [map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
    · intro μ hμ
      rcases spec_div10 σ h10 hμ with rfl | h
      · simp [ind]
      · have h0 : μ ≠ 0 := by rintro rfl; norm_num at h
        simp only [eval_sub, eval_mul, eval_C, eval_X, ind, h0, ite_false]
        linear_combination (-(1 / 5 : ℝ)) * h
  have htr := finrank_range_eq_trace (skew_Tσ σ)
  rw [hP, map_sub, map_smul, trace_four, trace_sq, smul_eq_mul] at htr
  have : (5 * finrank ℝ (LinearMap.range (Tσ σ)) + 2 * fixCount (σ * σ) ^ 2 +
      2 * fixCount (σ * σ * (σ * σ)) ^ 2 : ℝ) = 4 * Fintype.card ι ^ 2 := by rw [htr]; ring
  exact_mod_cast this

end General

/-! ## Integer frames and the commutant `U(d)` -/

section IntFrame

open ToE.NativeComplex (IsFrame chiL Phi act frame_unitary span_of_finrank skew_adj)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coupling on integer arrays. -/
def zT (σ : Equiv.Perm ι) (v : ι × ι → ℤ) : ι × ι → ℤ :=
  fun p => v (σ.symm p.1, σ.symm p.2) - v (σ p.1, σ p.2)

/-- The integer dot product. -/
def zdot (u v : ι × ι → ℤ) : ℤ := ∑ p, u p * v p

/-- An integer array as a spine state. -/
noncomputable def zE (v : ι × ι → ℤ) : E ι := WithLp.toLp 2 fun p => (v p : ℝ)

omit [DecidableEq ι] in
theorem zE_apply (v : ι × ι → ℤ) (p : ι × ι) : zE v p = v p := rfl

omit [DecidableEq ι] in
theorem inner_zE (u v : ι × ι → ℤ) : ⟪zE u, zE v⟫_ℝ = (zdot u v : ℝ) := by
  simp [zE, zdot, PiLp.inner_apply, mul_comm]

omit [DecidableEq ι] in
theorem T_zE (σ : Equiv.Perm ι) (v : ι × ι → ℤ) : Tσ σ (zE v) = zE (zT σ v) := by
  ext ⟨a, b⟩
  simp [Tσ_pt, zE, zT]

omit [DecidableEq ι] in
/-- A nonzero value of `(τσ)² v + c v` at one entry of an integer array shows `(τσ)² + c ≠ 0`. -/
theorem sq_add_ne_zero (σ : Equiv.Perm ι) (c : ℤ) (v : ι × ι → ℤ) (p : ι × ι)
    (hv : zT σ (zT σ v) p + c * v p ≠ 0) : Tσ σ * Tσ σ + (c : ℝ) • 1 ≠ 0 := by
  intro h
  have e := congrArg (fun F => F (zE v) p) h
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply, T_zE, PiLp.add_apply, PiLp.smul_apply, zE_apply, smul_eq_mul,
    LinearMap.zero_apply, PiLp.zero_apply] at e
  exact hv (by exact_mod_cast e)

omit [DecidableEq ι] in
theorem Tσ_ne_zero_of_finrank (σ : Equiv.Perm ι) (h : finrank ℝ (LinearMap.range (Tσ σ)) ≠ 0) :
    Tσ σ ≠ 0 := by
  intro h0; rw [h0, LinearMap.range_zero, finrank_bot] at h; exact h rfl

variable {d : ℕ}

/-- The normalised frame `e_k = w_k / √N_k`. -/
noncomputable def ef (w : Fin d → ι × ι → ℤ) (N : Fin d → ℤ) (k : Fin d) : E ι :=
  (Real.sqrt (N k))⁻¹ • zE (w k)

theorem skew_smul (σ : Equiv.Perm ι) (r : ℝ) : Skew (r • Tσ σ) := fun x => by
  rw [LinearMap.smul_apply, real_inner_smul_left, skew_Tσ σ x, mul_zero]

/-- **Integer frame.** Integer arrays `w_k` that are pairwise orthogonal, orthogonal to every
`τσ w_l`, and satisfy `(τσ)² w_k = -c w_k`, normalise to a complex frame for `J = τσ/√c`. -/
theorem frame_of_int (σ : Equiv.Perm ι) {c : ℕ} (hc : 0 < c) (w : Fin d → ι × ι → ℤ)
    (N : Fin d → ℤ) (hN : ∀ k, 0 < N k)
    (horth : ∀ k l, zdot (w k) (w l) = if k = l then N k else 0)
    (horthT : ∀ k l, zdot (w k) (zT σ (w l)) = 0)
    (hTT : ∀ k a b, zT σ (zT σ (w k)) (a, b) = -(c : ℤ) * w k (a, b)) :
    IsFrame ((Real.sqrt c)⁻¹ • Tσ σ) (ef w N) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hsc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc'.le
  have hsc0 : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc').ne'
  have hJe : ∀ k, ((Real.sqrt c)⁻¹ • Tσ σ) (ef w N k) =
      ((Real.sqrt c)⁻¹ * (Real.sqrt (N k))⁻¹) • zE (zT σ (w k)) := fun k => by
    rw [ef, LinearMap.smul_apply, map_smul, T_zE, smul_smul]
  have hsN : ∀ k, Real.sqrt (N k) ≠ 0 := fun k =>
    Real.sqrt_ne_zero'.2 (by exact_mod_cast hN k)
  refine ⟨skew_smul σ _, fun k => ?_, fun k l => ?_, fun k l => ?_⟩
  · rw [hJe, map_smul, LinearMap.smul_apply, T_zE, smul_smul, ef, ← neg_smul]
    have : zE (zT σ (zT σ (w k))) = (-(c : ℝ)) • zE (w k) := by
      ext ⟨a, b⟩
      simp only [zE_apply, PiLp.smul_apply, smul_eq_mul, hTT]
      push_cast; ring
    rw [this, smul_smul]
    congr 1
    field_simp
    rw [Real.sq_sqrt hc'.le]
  · rw [ef, ef, inner_smul_left, inner_smul_right, inner_zE, horth]
    have hn : Real.sqrt (N k) * Real.sqrt (N k) = N k :=
      Real.mul_self_sqrt (by exact_mod_cast (hN k).le)
    split_ifs with h
    · subst h; simp only [RCLike.conj_to_real]; field_simp [hsN k]; linarith [hn]
    · simp
  · rw [hJe, ef, inner_smul_left, inner_smul_right, inner_zE, horthT]
    simp

/-- **The commutant is `U(d)`.** For a single frequency `√c` (`J = τσ/√c`) and an integer frame
of `d` lines with `dim range(τσ) = 2d`: a real-linear map is a burden isometry commuting with `τσ`
and fixing its kernel iff it is `act W` for a unitary `d × d` matrix `W`, and `W ↦ act W` is an
injective group homomorphism. -/
theorem commutant_of_int (σ : Equiv.Perm ι) {c : ℕ} (hc : 0 < c)
    (hJ : polarJ (skew_Tσ σ) = (Real.sqrt c)⁻¹ • Tσ σ) (w : Fin d → ι × ι → ℤ)
    (N : Fin d → ℤ) (hN : ∀ k, 0 < N k)
    (horth : ∀ k l, zdot (w k) (w l) = if k = l then N k else 0)
    (horthT : ∀ k l, zdot (w k) (zT σ (w l)) = 0)
    (hTT : ∀ k a b, zT σ (zT σ (w k)) (a, b) = -(c : ℤ) * w k (a, b))
    (hr : finrank ℝ (LinearMap.range (Tσ σ)) = 2 * d) :
    (∀ W W' x, act (polarJ (skew_Tσ σ)) (ef w N) (W * W') x =
        act (polarJ (skew_Tσ σ)) (ef w N) W (act (polarJ (skew_Tσ σ)) (ef w N) W' x)) ∧
    (∀ W W', act (polarJ (skew_Tσ σ)) (ef w N) W = act (polarJ (skew_Tσ σ)) (ef w N) W' →
        W = W') ∧
    ∀ U : E ι →ₗ[ℝ] E ι,
      ((∀ x, ‖U x‖ = ‖x‖) ∧ U * Tσ σ = Tσ σ * U ∧ ∀ x, Tσ σ x = 0 → U x = x) ↔
        ∃ W ∈ Matrix.unitaryGroup (Fin d) ℂ, U = act (polarJ (skew_Tσ σ)) (ef w N) W := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hs : (Real.sqrt c)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hc').ne'
  have hF := frame_of_int σ hc w N hN horth horthT hTT
  rw [← hJ] at hF
  have hrange : LinearMap.range (polarJ (skew_Tσ σ)) = LinearMap.range (Tσ σ) := by
    rw [hJ]; exact LinearMap.range_smul _ _ hs
  have hspan := span_of_finrank hF (by rw [hrange, hr])
  obtain ⟨h1, h2, h3⟩ := frame_unitary hF hspan
  refine ⟨h1, h2, fun U => ?_⟩
  rw [← h3 U, hJ, mul_smul_comm, smul_mul_assoc]
  have hk : ∀ x, ((Real.sqrt c)⁻¹ • Tσ σ) x = 0 ↔ Tσ σ x = 0 := fun x => by
    rw [LinearMap.smul_apply, smul_eq_zero]; simp [hs]
  simp only [hk]
  exact and_congr Iff.rfl (and_congr ⟨fun h => by rw [h], fun h => smul_right_injective _ hs h⟩
    Iff.rfl)

end IntFrame

/-! ## Closure constraints and the cone, for any integer frame adapted to them -/

section Constraints

open ToE.SpineJoin (toE)
open scoped Matrix
open ToE.NativeComplex (IsFrame chiL Phi act chiL_re chiL_im act_apply entry_zero inner_act
  unitary_block)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Row and column sums of a spine state. -/
def rowSum (x : E ι) (i : ι) : ℝ := ∑ j, x (i, j)
def colSum (x : E ι) (j : ι) : ℝ := ∑ i, x (i, j)

/-- Row and column indicator arrays. -/
def rI (i : ι) : ι × ι → ℤ := fun p => if p.1 = i then 1 else 0
def cI (j : ι) : ι × ι → ℤ := fun p => if p.2 = j then 1 else 0

omit [DecidableEq ι] in
theorem inner_zE_left (v : ι × ι → ℤ) (x : E ι) : ⟪zE v, x⟫_ℝ = ∑ p, (v p : ℝ) * x p := by
  simp [zE, PiLp.inner_apply, mul_comm]

theorem rowSum_eq (x : E ι) (i : ι) : rowSum x i = ⟪zE (rI i), x⟫_ℝ := by
  rw [inner_zE_left, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [rI, rowSum]
  · intro a _ ha; simp [rI, ha]
  · simp

theorem colSum_eq (x : E ι) (j : ι) : colSum x j = ⟪zE (cI j), x⟫_ℝ := by
  rw [inner_zE_left, Fintype.sum_prod_type, colSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [cI]
  · intro b _ hb; simp [cI, hb]
  · simp

omit [DecidableEq ι] in
/-- An array constant along rows with zero total sees nothing of a state with equal row sums. -/
theorem inner_rowConst (v : ι × ι → ℤ) (i0 : ι) (hv : ∀ a b, v (a, b) = v (a, i0))
    (hs : ∑ a, v (a, i0) = 0) {x : E ι} {s : ℝ} (hx : ∀ i, rowSum x i = s) :
    ⟪zE v, x⟫_ℝ = 0 := by
  rw [inner_zE_left, Fintype.sum_prod_type]
  have h : ∀ a, ∑ b, (v (a, b) : ℝ) * x (a, b) = (v (a, i0) : ℝ) * s := fun a => by
    rw [← hx a, rowSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hv a b]
  rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.sum_mul, ← Int.cast_sum, hs]
  simp

omit [DecidableEq ι] in
/-- An array constant along columns with zero total sees nothing of a state with equal column
sums. -/
theorem inner_colConst (v : ι × ι → ℤ) (i0 : ι) (hv : ∀ a b, v (a, b) = v (i0, b))
    (hs : ∑ b, v (i0, b) = 0) {x : E ι} {s : ℝ} (hx : ∀ j, colSum x j = s) :
    ⟪zE v, x⟫_ℝ = 0 := by
  rw [inner_zE_left, Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ b, ∑ a, (v (a, b) : ℝ) * x (a, b) = (v (i0, b) : ℝ) * s := fun b => by
    rw [← hx b, colSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hv a b]
  rw [Finset.sum_congr rfl fun b _ => h b, ← Finset.sum_mul, ← Int.cast_sum, hs]
  simp

/-- `U` keeps the row-sum-zero directions. -/
def KeepRows (U : E ι →ₗ[ℝ] E ι) : Prop := ∀ x, (∀ i, rowSum x i = 0) → ∀ i, rowSum (U x) i = 0

/-- `U` keeps the column-sum-zero directions. -/
def KeepCols (U : E ι →ₗ[ℝ] E ι) : Prop := ∀ x, (∀ j, colSum x j = 0) → ∀ j, colSum (U x) j = 0

/-- `U` keeps the joint direction space of `K` (row and column sums both zero). -/
def KeepJoint (U : E ι →ₗ[ℝ] E ι) : Prop :=
  ∀ x, ((∀ i, rowSum x i = 0) ∧ ∀ j, colSum x j = 0) →
    (∀ i, rowSum (U x) i = 0) ∧ ∀ j, colSum (U x) j = 0

variable {d : ℕ}

/-- Integer data for a frame whose line `kr` carries the row constraint and line `kc` the column
constraint (all fields are finite integer checks). -/
structure CData (σ : Equiv.Perm ι) (c : ℕ) (w : Fin d → ι × ι → ℤ) (N : Fin d → ℤ)
    (kr kc : Fin d) (i0 : ι) : Prop where
  hc : 0 < c
  hJ : polarJ (skew_Tσ σ) = (Real.sqrt c)⁻¹ • Tσ σ
  hN : ∀ k, 0 < N k
  orth : ∀ k l, zdot (w k) (w l) = if k = l then N k else 0
  orthT : ∀ k l, zdot (w k) (zT σ (w l)) = 0
  TT : ∀ k a b, zT σ (zT σ (w k)) (a, b) = -(c : ℤ) * w k (a, b)
  rank : finrank ℝ (LinearMap.range (Tσ σ)) = 2 * d
  rows : ∀ i k, k ≠ kr → zdot (rI i) (w k) = 0 ∧ zdot (rI i) (zT σ (w k)) = 0
  cols : ∀ j k, k ≠ kc → zdot (cI j) (w k) = 0 ∧ zdot (cI j) (zT σ (w k)) = 0
  row0 : zdot (rI i0) (w kr) ≠ 0
  col0 : zdot (cI i0) (w kc) ≠ 0
  wr : ∀ a b, w kr (a, b) = w kr (a, i0)
  wrs : ∑ a, w kr (a, i0) = 0
  Twr : ∀ a b, zT σ (w kr) (a, b) = zT σ (w kr) (a, i0)
  Twrs : ∑ a, zT σ (w kr) (a, i0) = 0
  wc : ∀ a b, w kc (a, b) = w kc (i0, b)
  wcs : ∑ b, w kc (i0, b) = 0
  Twc : ∀ a b, zT σ (w kc) (a, b) = zT σ (w kc) (i0, b)
  Twcs : ∑ b, zT σ (w kc) (i0, b) = 0

variable {σ : Equiv.Perm ι} {c : ℕ} {w : Fin d → ι × ι → ℤ} {N : Fin d → ℤ} {kr kc : Fin d}
  {i0 : ι}

local notation "JJ" => polarJ (skew_Tσ σ)

theorem CData.frame (h : CData σ c w N kr kc i0) : IsFrame JJ (ef w N) := by
  rw [h.hJ]; exact frame_of_int σ h.hc w N h.hN h.orth h.orthT h.TT

theorem CData.Je (h : CData σ c w N kr kc i0) (k : Fin d) :
    JJ (ef w N k) = ((Real.sqrt c)⁻¹ * (Real.sqrt (N k))⁻¹) • zE (zT σ (w k)) := by
  rw [h.hJ, ef, LinearMap.smul_apply, map_smul, T_zE, smul_smul]

theorem CData.row_sees (h : CData σ c w N kr kc i0) (i : ι) : ∀ k, k ≠ kr →
    ⟪zE (rI i), ef w N k⟫_ℝ = 0 ∧ ⟪zE (rI i), JJ (ef w N k)⟫_ℝ = 0 := by
  intro k hk
  rw [h.Je, ef, inner_smul_right, inner_smul_right, inner_zE, inner_zE, (h.rows i k hk).1,
    (h.rows i k hk).2]
  simp

theorem CData.col_sees (h : CData σ c w N kr kc i0) (j : ι) : ∀ k, k ≠ kc →
    ⟪zE (cI j), ef w N k⟫_ℝ = 0 ∧ ⟪zE (cI j), JJ (ef w N k)⟫_ℝ = 0 := by
  intro k hk
  rw [h.Je, ef, inner_smul_right, inner_smul_right, inner_zE, inner_zE, (h.cols j k hk).1,
    (h.cols j k hk).2]
  simp

theorem CData.sqrtN (h : CData σ c w N kr kc i0) (k : Fin d) : Real.sqrt (N k) ≠ 0 :=
  Real.sqrt_ne_zero'.2 (by exact_mod_cast h.hN k)

theorem CData.row_alpha (h : CData σ c w N kr kc i0) : ⟪zE (rI i0), ef w N kr⟫_ℝ ≠ 0 := by
  rw [ef, inner_smul_right, inner_zE]
  exact mul_ne_zero (inv_ne_zero (h.sqrtN kr)) (by exact_mod_cast h.row0)

theorem CData.col_alpha (h : CData σ c w N kr kc i0) : ⟪zE (cI i0), ef w N kc⟫_ℝ ≠ 0 := by
  rw [ef, inner_smul_right, inner_zE]
  exact mul_ne_zero (inv_ne_zero (h.sqrtN kc)) (by exact_mod_cast h.col0)

/-- Equal row sums force the row-line coordinate to vanish. -/
theorem CData.chi_rows (h : CData σ c w N kr kc i0) {x : E ι} {s : ℝ}
    (hx : ∀ i, rowSum x i = s) : chiL JJ (ef w N) x kr = 0 := by
  apply Complex.ext
  · rw [chiL_re, Complex.zero_re, ef, real_inner_smul_left,
      inner_rowConst _ i0 h.wr h.wrs hx, mul_zero]
  · rw [chiL_im, Complex.zero_im, h.Je, real_inner_smul_left,
      inner_rowConst _ i0 h.Twr h.Twrs hx, mul_zero]

/-- Equal column sums force the column-line coordinate to vanish. -/
theorem CData.chi_cols (h : CData σ c w N kr kc i0) {x : E ι} {s : ℝ}
    (hx : ∀ j, colSum x j = s) : chiL JJ (ef w N) x kc = 0 := by
  apply Complex.ext
  · rw [chiL_re, Complex.zero_re, ef, real_inner_smul_left,
      inner_colConst _ i0 h.wc h.wcs hx, mul_zero]
  · rw [chiL_im, Complex.zero_im, h.Je, real_inner_smul_left,
      inner_colConst _ i0 h.Twc h.Twcs hx, mul_zero]

theorem mulVec_zero_of (W : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) (k : Fin d)
    (h : ∀ l, W k l = 0 ∨ v l = 0) : (W *ᵥ v) k = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun l _ => by rcases h l with h | h <;> simp [h]

/-- **Row constraint**: `act W` keeps it iff row `kr` of `W` vanishes off the diagonal. -/
theorem CData.rows_iff (h : CData σ c w N kr kc i0) (W : Matrix (Fin d) (Fin d) ℂ) :
    KeepRows (act JJ (ef w N) W) ↔ ∀ l, l ≠ kr → W kr l = 0 := by
  constructor
  · intro hP l hl
    refine entry_zero h.frame _ kr (h.row_sees i0) h.row_alpha W l hl ?_ ?_
    · rw [← rowSum_eq]
      exact hP _ (fun i => by rw [rowSum_eq]; exact (h.row_sees i l hl).1) i0
    · rw [← rowSum_eq]
      exact hP _ (fun i => by rw [rowSum_eq]; exact (h.row_sees i l hl).2) i0
  · intro hW x hx i
    have h0 := h.chi_rows hx
    rw [rowSum_eq, inner_act _ kr (h.row_sees i) W x h0, ← rowSum_eq, hx]
    exact mulVec_zero_of _ _ kr fun l => by
      by_cases hl : l = kr
      · right; rw [hl, h0]
      · left; exact hW l hl

/-- **Column constraint**: `act W` keeps it iff row `kc` of `W` vanishes off the diagonal. -/
theorem CData.cols_iff (h : CData σ c w N kr kc i0) (W : Matrix (Fin d) (Fin d) ℂ) :
    KeepCols (act JJ (ef w N) W) ↔ ∀ l, l ≠ kc → W kc l = 0 := by
  constructor
  · intro hP l hl
    refine entry_zero h.frame _ kc (h.col_sees i0) h.col_alpha W l hl ?_ ?_
    · rw [← colSum_eq]
      exact hP _ (fun j => by rw [colSum_eq]; exact (h.col_sees j l hl).1) i0
    · rw [← colSum_eq]
      exact hP _ (fun j => by rw [colSum_eq]; exact (h.col_sees j l hl).2) i0
  · intro hW x hx j
    have h1 := h.chi_cols hx
    rw [colSum_eq, inner_act _ kc (h.col_sees j) W x h1, ← colSum_eq, hx]
    exact mulVec_zero_of _ _ kc fun l => by
      by_cases hl : l = kc
      · right; rw [hl, h1]
      · left; exact hW l hl

/-- **Joint direction space**: `act W` keeps it iff rows `kr`, `kc` vanish outside `{kr, kc}`. -/
theorem CData.joint_iff (h : CData σ c w N kr kc i0) (W : Matrix (Fin d) (Fin d) ℂ) :
    KeepJoint (act JJ (ef w N) W) ↔ ∀ l, l ≠ kr → l ≠ kc → W kr l = 0 ∧ W kc l = 0 := by
  constructor
  · intro hP l hl0 hl1
    have hr1 : ∀ i, rowSum (ef w N l) i = 0 := fun i => by
      rw [rowSum_eq]; exact (h.row_sees i l hl0).1
    have hr2 : ∀ i, rowSum (JJ (ef w N l)) i = 0 := fun i => by
      rw [rowSum_eq]; exact (h.row_sees i l hl0).2
    have hc1 : ∀ j, colSum (ef w N l) j = 0 := fun j => by
      rw [colSum_eq]; exact (h.col_sees j l hl1).1
    have hc2 : ∀ j, colSum (JJ (ef w N l)) j = 0 := fun j => by
      rw [colSum_eq]; exact (h.col_sees j l hl1).2
    refine ⟨entry_zero h.frame _ kr (h.row_sees i0) h.row_alpha W l hl0 ?_ ?_,
      entry_zero h.frame _ kc (h.col_sees i0) h.col_alpha W l hl1 ?_ ?_⟩
    · rw [← rowSum_eq]; exact (hP _ ⟨hr1, hc1⟩).1 i0
    · rw [← rowSum_eq]; exact (hP _ ⟨hr2, hc2⟩).1 i0
    · rw [← colSum_eq]; exact (hP _ ⟨hr1, hc1⟩).2 i0
    · rw [← colSum_eq]; exact (hP _ ⟨hr2, hc2⟩).2 i0
  · rintro hW x ⟨hr, hc⟩
    have h0 := h.chi_rows hr
    have h1 := h.chi_cols hc
    have hv : ∀ k, k = kr ∨ k = kc → (W *ᵥ chiL JJ (ef w N) x) k = 0 := by
      intro k hk
      refine mulVec_zero_of _ _ k fun l => ?_
      by_cases hl0 : l = kr
      · right; rw [hl0, h0]
      by_cases hl1 : l = kc
      · right; rw [hl1, h1]
      · left; rcases hk with rfl | rfl
        · exact (hW l hl0 hl1).1
        · exact (hW l hl0 hl1).2
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [rowSum_eq, inner_act _ kr (h.row_sees i) W x h0 (hv kr (Or.inl rfl)), ← rowSum_eq, hr]
    · rw [colSum_eq, inner_act _ kc (h.col_sees j) W x h1 (hv kc (Or.inr rfl)), ← colSum_eq, hc]

/-- **Row constraint on unitaries: `U(1) × U(d-1)`.** -/
theorem CData.rows_unitary (h : CData σ c w N kr kc i0) {W : Matrix (Fin d) (Fin d) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    KeepRows (act JJ (ef w N) W) ↔ ∀ l, l ≠ kr → W kr l = 0 ∧ W l kr = 0 := by
  rw [h.rows_iff]
  refine ⟨fun h' l hl => ⟨h' l hl, ?_⟩, fun h' l hl => (h' l hl).1⟩
  exact unitary_block hW {kr} (fun k hk l hl => by
    rw [Finset.mem_singleton.1 hk]; exact h' l (by simpa using hl)) kr (by simp) l
    (by simpa using hl)

/-- **Column constraint on unitaries: `U(1) × U(d-1)`** (another line). -/
theorem CData.cols_unitary (h : CData σ c w N kr kc i0) {W : Matrix (Fin d) (Fin d) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    KeepCols (act JJ (ef w N) W) ↔ ∀ l, l ≠ kc → W kc l = 0 ∧ W l kc = 0 := by
  rw [h.cols_iff]
  refine ⟨fun h' l hl => ⟨h' l hl, ?_⟩, fun h' l hl => (h' l hl).1⟩
  exact unitary_block hW {kc} (fun k hk l hl => by
    rw [Finset.mem_singleton.1 hk]; exact h' l (by simpa using hl)) kc (by simp) l
    (by simpa using hl)

/-- **The joint direction space on unitaries: `U(2) × U(d-2)`.** -/
theorem CData.joint_unitary (h : CData σ c w N kr kc i0) {W : Matrix (Fin d) (Fin d) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    KeepJoint (act JJ (ef w N) W) ↔
      ∀ k l, (k = kr ∨ k = kc) → l ≠ kr → l ≠ kc → W k l = 0 ∧ W l k = 0 := by
  rw [h.joint_iff]
  constructor
  · intro h' k l hk hl0 hl1
    have hb := unitary_block hW {kr, kc} (fun k hk l hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
      rcases hk with rfl | rfl
      · exact (h' l hl.1 hl.2).1
      · exact (h' l hl.1 hl.2).2)
    refine ⟨?_, hb k (by simpa using hk) l (by simp [hl0, hl1])⟩
    rcases hk with rfl | rfl
    · exact (h' l hl0 hl1).1
    · exact (h' l hl0 hl1).2
  · intro h' l hl0 hl1
    exact ⟨(h' kr l (Or.inl rfl) hl0 hl1).1, (h' kc l (Or.inr rfl) hl0 hl1).1⟩

theorem rowSum_toE {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) (i : ι) :
    rowSum (toE M) i = 1 := by
  simp only [rowSum, ToE.SpineJoin.toE_apply]
  exact sum_row_of_mem_doublyStochastic hM i

theorem colSum_toE {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) (j : ι) :
    colSum (toE M) j = 1 := by
  simp only [colSum, ToE.SpineJoin.toE_apply]
  exact sum_col_of_mem_doublyStochastic hM j

/-- **The cone leaves a `U(2)`.** Every `W` that is the identity outside the block `{kr, kc}`
fixes every doubly stochastic registration. -/
theorem CData.cone_fixed_U2 (h : CData σ c w N kr kc i0) (W : Matrix (Fin d) (Fin d) ℂ)
    (hW : ∀ k l, (k ≠ kr ∧ k ≠ kc) ∨ (l ≠ kr ∧ l ≠ kc) → W k l = if k = l then 1 else 0)
    {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) :
    act JJ (ef w N) W (toE M) = toE M := by
  have h0 := h.chi_rows (rowSum_toE hM)
  have h1 := h.chi_cols (colSum_toE hM)
  have hv : W *ᵥ chiL JJ (ef w N) (toE M) = chiL JJ (ef w N) (toE M) := by
    funext k
    simp only [Matrix.mulVec, dotProduct]
    by_cases hk : k ≠ kr ∧ k ≠ kc
    · rw [Finset.sum_eq_single k]
      · simp [hW k k (Or.inl hk)]
      · intro l _ hl; simp [hW k l (Or.inl hk), Ne.symm hl]
      · simp
    · have hk' : k = kr ∨ k = kc := by tauto
      have hck : chiL JJ (ef w N) (toE M) k = 0 := by rcases hk' with rfl | rfl <;> assumption
      rw [hck]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l ≠ kr ∧ l ≠ kc
      · have hkl : k ≠ l := by rintro rfl; tauto
        simp [hW k l (Or.inr hl), hkl]
      · have hl' : l = kr ∨ l = kc := by tauto
        rcases hl' with rfl | rfl <;> simp [h0, h1]
  rw [act_apply, hv, sub_add_cancel]

open ToE.NativeComplex (span_of_finrank JJ_Phi Phi_csmul) in
/-- The frame spans the range. -/
theorem CData.span (h : CData σ c w N kr kc i0) (x : E ι) :
    JJ (x - Phi JJ (ef w N) (chiL JJ (ef w N) x)) = 0 := by
  have hs : (Real.sqrt c)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (by exact_mod_cast h.hc)).ne'
  have hrange : LinearMap.range JJ = LinearMap.range (Tσ σ) := by
    rw [h.hJ]; exact LinearMap.range_smul _ _ hs
  exact span_of_finrank h.frame (by rw [hrange, h.rank]) x

open ToE.NativeComplex (JJ_Phi Phi_csmul) in
/-- **A scalar `z · 1` acts as `1 + (1 - Re z) J² + (Im z) J`.** -/
theorem CData.act_scalar (h : CData σ c w N kr kc i0) (z : ℂ) :
    act JJ (ef w N) (z • 1) = 1 + (1 - z.re) • (JJ * JJ) + z.im • JJ := by
  refine LinearMap.ext fun x => ?_
  have hJx : JJ (Phi JJ (ef w N) (chiL JJ (ef w N) x)) = JJ x := by
    have := h.span x; rw [map_sub, sub_eq_zero] at this; exact this.symm
  have hP : Phi JJ (ef w N) (chiL JJ (ef w N) x) = -JJ (JJ x) := by
    rw [← hJx, JJ_Phi h.frame, neg_neg]
  rw [act_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Phi_csmul h.frame, hJx, hP]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    Module.End.mul_apply]
  module

theorem scalar_unitary (z : ℂ) (hz : star z * z = 1) :
    z • (1 : Matrix (Fin d) (Fin d) ℂ) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_smul, star_one, smul_mul_smul_comm, one_mul, hz,
    one_smul]

omit [DecidableEq ι] in
theorem Aσ_toE (τ : Equiv.Perm ι) (M : Matrix ι ι ℝ) :
    Aσ τ (toE M) = toE (M.reindex τ τ) := by
  ext ⟨a, b⟩
  simp [Aσ_apply, ToE.SpineJoin.toE_apply, Matrix.reindex_apply]

end Constraints

section Cases
open ToE.NativeComplex (act)
open ToE.SpineJoin (toE)

/-! ### `n = 3`, cycle type `[3]`: dimension 6, one frequency, commutant `U(3)` -/

section N3

/-- The relative permutation for `n = 3`, cycle type `[3]`. -/
def σ_n3 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

theorem σ_n3_pow : σ_n3 ^ 6 = 1 := by decide

theorem fix2_n3 : fixCount (σ_n3 * σ_n3) = 0 := by decide

/-- **Range dimension 6** (complex dimension 3). -/
theorem finrank_n3 : finrank ℝ (LinearMap.range (Tσ σ_n3)) = 6 := by
  have := finrank_div6 σ_n3 σ_n3_pow
  rw [fix2_n3] at this
  simp at this
  omega

/-- **One frequency `√3`**: `J = τσ/√3`. -/
theorem J_n3 : polarJ (skew_Tσ σ_n3) = (Real.sqrt ((3 : ℕ) : ℝ))⁻¹ • Tσ σ_n3 := by
  rw [polarJ_div6 σ_n3 σ_n3_pow]; norm_num

def w_n3 : Fin 3 → Fin 3 × Fin 3 → ℤ := fun k p => ![
  ![![1, 1, 1], ![-1, -1, -1], ![0, 0, 0]],
  ![![1, -1, 0], ![1, -1, 0], ![1, -1, 0]],
  ![![0, -1, 1], ![-1, 1, 0], ![1, 0, -1]]] k p.1 p.2
def N_n3 : Fin 3 → ℤ := ![6, 6, 6]

/-- **Minimal polynomial `X³ + 3X`.** `τσ` is annihilated by `X(X² + 3)` and by neither proper
monic factor `X` nor `X² + 3` (checked at the unit array at `(0, 0)`). -/
theorem minpoly_facts_n3 : Tσ σ_n3 ≠ 0 ∧ Tσ σ_n3 * Tσ σ_n3 + ((3 : ℤ) : ℝ) • 1 ≠ 0 ∧
    Tσ σ_n3 * Tσ σ_n3 * Tσ σ_n3 = -(3 : ℝ) • Tσ σ_n3 :=
  ⟨Tσ_ne_zero_of_finrank _ (by rw [finrank_n3]; norm_num),
    sq_add_ne_zero _ 3 (fun p => if p = (0, 0) then 1 else 0) (0, 0) (by decide +kernel),
    cube_div6 _ σ_n3_pow⟩

theorem N_n3_pos : ∀ k, 0 < N_n3 k := by decide
theorem orth_n3 : ∀ k l, zdot (w_n3 k) (w_n3 l) = if k = l then N_n3 k else 0 := by
  decide +kernel
theorem orthT_n3 : ∀ k l, zdot (w_n3 k) (zT σ_n3 (w_n3 l)) = 0 := by decide +kernel
theorem TT_n3 : ∀ k a b, zT σ_n3 (zT σ_n3 (w_n3 k)) (a, b) = -((3 : ℕ) : ℤ) * w_n3 k (a, b) := by
  decide +kernel

/-- **`n = 3`, cycle type `[3]`: the commutant is `U(3)`.** -/
theorem U_n3 (U : E (Fin 3) →ₗ[ℝ] E (Fin 3)) :
    ((∀ x, ‖U x‖ = ‖x‖) ∧ U * Tσ σ_n3 = Tσ σ_n3 * U ∧ ∀ x, Tσ σ_n3 x = 0 → U x = x) ↔
      ∃ W ∈ Matrix.unitaryGroup (Fin 3) ℂ, U = act (polarJ (skew_Tσ σ_n3)) (ef w_n3 N_n3) W :=
  (commutant_of_int σ_n3 (by norm_num) J_n3 w_n3 N_n3 N_n3_pos orth_n3 orthT_n3 TT_n3
    (by rw [finrank_n3])).2.2 U

/-- The `n3` frame is adapted to the row line `0` and the column line `1`. -/
theorem cdata_n3 : CData σ_n3 3 w_n3 N_n3 0 1 0 where
  hc := by norm_num
  hJ := J_n3
  hN := N_n3_pos
  orth := orth_n3
  orthT := orthT_n3
  TT := TT_n3
  rank := by rw [finrank_n3]
  rows := by decide +kernel
  cols := by decide +kernel
  row0 := by decide +kernel
  col0 := by decide +kernel
  wr := by decide +kernel
  wrs := by decide +kernel
  Twr := by decide +kernel
  Twrs := by decide +kernel
  wc := by decide +kernel
  wcs := by decide +kernel
  Twc := by decide +kernel
  Twcs := by decide +kernel

/-- **Rows: `U(1) × U(2)`.** -/
theorem rows_n3 {W : Matrix (Fin 3) (Fin 3) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    KeepRows (act (polarJ (skew_Tσ σ_n3)) (ef w_n3 N_n3) W) ↔
      ∀ l, l ≠ 0 → W 0 l = 0 ∧ W l 0 = 0 := cdata_n3.rows_unitary hW

/-- **Columns: `U(1) × U(2)`** (another line). -/
theorem cols_n3 {W : Matrix (Fin 3) (Fin 3) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    KeepCols (act (polarJ (skew_Tσ σ_n3)) (ef w_n3 N_n3) W) ↔
      ∀ l, l ≠ 1 → W 1 l = 0 ∧ W l 1 = 0 := cdata_n3.cols_unitary hW

/-- **Rows and columns, each kept: `U(1) × U(1) × U(1)`.** -/
theorem rows_cols_n3 {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    KeepRows (act (polarJ (skew_Tσ σ_n3)) (ef w_n3 N_n3) W) ∧
      KeepCols (act (polarJ (skew_Tσ σ_n3)) (ef w_n3 N_n3) W) ↔
      (∀ l, l ≠ 0 → W 0 l = 0 ∧ W l 0 = 0) ∧ (∀ l, l ≠ 1 → W 1 l = 0 ∧ W l 1 = 0) := by
  rw [rows_n3 hW, cols_n3 hW]

/-- **Joint direction space of `K`: `U(2) × U(1)`.** -/
theorem joint_n3 {W : Matrix (Fin 3) (Fin 3) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    KeepJoint (act (polarJ (skew_Tσ σ_n3)) (ef w_n3 N_n3) W) ↔
      ∀ k l, (k = 0 ∨ k = 1) → l ≠ 0 → l ≠ 1 → W k l = 0 ∧ W l k = 0 :=
  cdata_n3.joint_unitary hW

/-- **The cone leaves a `U(2)`**: any `W` that is the identity outside the block `{0, 1}` fixes
every doubly stochastic registration. -/
theorem cone_U2_n3 (W : Matrix (Fin 3) (Fin 3) ℂ)
    (hW : ∀ k l, (k ≠ 0 ∧ k ≠ 1) ∨ (l ≠ 0 ∧ l ≠ 1) → W k l = if k = l then 1 else 0)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin 3)) :
    act (polarJ (skew_Tσ σ_n3)) (ef w_n3 N_n3) W (toE M) = toE M :=
  cdata_n3.cone_fixed_U2 W hW hM

theorem σ_n3_cube : σ_n3 ^ 3 = 1 := by decide

/-- **`n = 3`: the cube-root element `ω · 1` is the relabelling `A = (σ × σ)⁎`.** -/
theorem act_ω_n3 : act (polarJ (skew_Tσ σ_n3)) (ef w_n3 N_n3) (ToE.NativeComplex.ω3 • 1) =
    Aσ σ_n3 := by
  rw [cdata_n3.act_scalar, J_n3, ToE.NativeComplex.Aσ_eq σ_n3 σ_n3_cube]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hi : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by rw [← mul_inv, h3]; norm_num
  simp only [ToE.NativeComplex.ω3, Nat.cast_ofNat, smul_mul_smul_comm, smul_smul, hi]
  have h3' : Real.sqrt 3 / 2 * (Real.sqrt 3)⁻¹ = 1 / 2 := by
    field_simp
  rw [h3']
  module

/-- **`n = 3`: the cone keeps a `ℤ₃`.** `ω · 1` is unitary and maps every doubly stochastic
registration to a doubly stochastic one. With `cone_U2_n3`, the stabiliser of `K` contains
`U(2)` (on the lines `0, 1`) and the scalar cube roots. -/
theorem cone_ω_n3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin 3)) :
    ToE.NativeComplex.ω3 • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      act (polarJ (skew_Tσ σ_n3)) (ef w_n3 N_n3) (ToE.NativeComplex.ω3 • 1) (toE M) =
        toE (M.reindex σ_n3 σ_n3) ∧ M.reindex σ_n3 σ_n3 ∈ doublyStochastic ℝ (Fin 3) := by
  refine ⟨scalar_unitary _ ?_, by rw [act_ω_n3, Aσ_toE], reindex_mem_doublyStochastic hM⟩
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [ToE.NativeComplex.ω3, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [h3]

end N3

/-! ### `n = 4`, cycle type `[4]`: dimension 8, one frequency, commutant `U(4)` -/

section N4C4

/-- The relative permutation for `n = 4`, cycle type `[4]`. -/
def σ_n4c4 : Equiv.Perm (Fin 4) := ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩

theorem σ_n4c4_pow : σ_n4c4 ^ 4 = 1 := by decide

theorem fix2_n4c4 : fixCount (σ_n4c4 * σ_n4c4) = 0 := by decide

/-- **Range dimension 8** (complex dimension 4). -/
theorem finrank_n4c4 : finrank ℝ (LinearMap.range (Tσ σ_n4c4)) = 8 := by
  have := finrank_div4 σ_n4c4 σ_n4c4_pow
  rw [fix2_n4c4] at this
  simp at this
  omega

/-- **One frequency `2`**: `J = τσ/2`. -/
theorem J_n4c4 : polarJ (skew_Tσ σ_n4c4) = (Real.sqrt ((4 : ℕ) : ℝ))⁻¹ • Tσ σ_n4c4 := by
  rw [polarJ_div4 σ_n4c4 σ_n4c4_pow]; norm_num

def w_n4c4 : Fin 4 → Fin 4 × Fin 4 → ℤ := fun k p => ![
  ![![1, 1, 1, 1], ![0, 0, 0, 0], ![-1, -1, -1, -1], ![0, 0, 0, 0]],
  ![![1, 0, -1, 0], ![1, 0, -1, 0], ![1, 0, -1, 0], ![1, 0, -1, 0]],
  ![![0, -1, 0, 1], ![-1, 2, -1, 0], ![0, -1, 0, 1], ![1, 0, 1, -2]],
  ![![0, 0, -1, 1], ![0, 0, 1, -1], ![1, -1, 0, 0], ![-1, 1, 0, 0]]] k p.1 p.2
def N_n4c4 : Fin 4 → ℤ := ![8, 8, 16, 8]

/-- **Minimal polynomial `X³ + 4X`.** `τσ` is annihilated by `X(X² + 4)` and by neither proper
monic factor `X` nor `X² + 4` (checked at the unit array at `(0, 0)`). -/
theorem minpoly_facts_n4c4 : Tσ σ_n4c4 ≠ 0 ∧ Tσ σ_n4c4 * Tσ σ_n4c4 + ((4 : ℤ) : ℝ) • 1 ≠ 0 ∧
    Tσ σ_n4c4 * Tσ σ_n4c4 * Tσ σ_n4c4 = -(4 : ℝ) • Tσ σ_n4c4 :=
  ⟨Tσ_ne_zero_of_finrank _ (by rw [finrank_n4c4]; norm_num),
    sq_add_ne_zero _ 4 (fun p => if p = (0, 0) then 1 else 0) (0, 0) (by decide +kernel),
    cube_div4 _ σ_n4c4_pow⟩

theorem N_n4c4_pos : ∀ k, 0 < N_n4c4 k := by decide
theorem orth_n4c4 : ∀ k l, zdot (w_n4c4 k) (w_n4c4 l) = if k = l then N_n4c4 k else 0 := by
  decide +kernel
theorem orthT_n4c4 : ∀ k l, zdot (w_n4c4 k) (zT σ_n4c4 (w_n4c4 l)) = 0 := by decide +kernel
theorem TT_n4c4 : ∀ k a b, zT σ_n4c4 (zT σ_n4c4 (w_n4c4 k)) (a, b) = -((4 : ℕ) : ℤ) * w_n4c4 k (a, b) := by
  decide +kernel

/-- **`n = 4`, cycle type `[4]`: the commutant is `U(4)`.** -/
theorem U_n4c4 (U : E (Fin 4) →ₗ[ℝ] E (Fin 4)) :
    ((∀ x, ‖U x‖ = ‖x‖) ∧ U * Tσ σ_n4c4 = Tσ σ_n4c4 * U ∧ ∀ x, Tσ σ_n4c4 x = 0 → U x = x) ↔
      ∃ W ∈ Matrix.unitaryGroup (Fin 4) ℂ, U = act (polarJ (skew_Tσ σ_n4c4)) (ef w_n4c4 N_n4c4) W :=
  (commutant_of_int σ_n4c4 (by norm_num) J_n4c4 w_n4c4 N_n4c4 N_n4c4_pos orth_n4c4 orthT_n4c4 TT_n4c4
    (by rw [finrank_n4c4])).2.2 U

/-- The `n4c4` frame is adapted to the row line `0` and the column line `1`. -/
theorem cdata_n4c4 : CData σ_n4c4 4 w_n4c4 N_n4c4 0 1 0 where
  hc := by norm_num
  hJ := J_n4c4
  hN := N_n4c4_pos
  orth := orth_n4c4
  orthT := orthT_n4c4
  TT := TT_n4c4
  rank := by rw [finrank_n4c4]
  rows := by decide +kernel
  cols := by decide +kernel
  row0 := by decide +kernel
  col0 := by decide +kernel
  wr := by decide +kernel
  wrs := by decide +kernel
  Twr := by decide +kernel
  Twrs := by decide +kernel
  wc := by decide +kernel
  wcs := by decide +kernel
  Twc := by decide +kernel
  Twcs := by decide +kernel

/-- **Rows: `U(1) × U(3)`.** -/
theorem rows_n4c4 {W : Matrix (Fin 4) (Fin 4) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    KeepRows (act (polarJ (skew_Tσ σ_n4c4)) (ef w_n4c4 N_n4c4) W) ↔
      ∀ l, l ≠ 0 → W 0 l = 0 ∧ W l 0 = 0 := cdata_n4c4.rows_unitary hW

/-- **Columns: `U(1) × U(3)`** (another line). -/
theorem cols_n4c4 {W : Matrix (Fin 4) (Fin 4) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    KeepCols (act (polarJ (skew_Tσ σ_n4c4)) (ef w_n4c4 N_n4c4) W) ↔
      ∀ l, l ≠ 1 → W 1 l = 0 ∧ W l 1 = 0 := cdata_n4c4.cols_unitary hW

/-- **Rows and columns, each kept: `U(1) × U(1) × U(2)`.** -/
theorem rows_cols_n4c4 {W : Matrix (Fin 4) (Fin 4) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    KeepRows (act (polarJ (skew_Tσ σ_n4c4)) (ef w_n4c4 N_n4c4) W) ∧
      KeepCols (act (polarJ (skew_Tσ σ_n4c4)) (ef w_n4c4 N_n4c4) W) ↔
      (∀ l, l ≠ 0 → W 0 l = 0 ∧ W l 0 = 0) ∧ (∀ l, l ≠ 1 → W 1 l = 0 ∧ W l 1 = 0) := by
  rw [rows_n4c4 hW, cols_n4c4 hW]

/-- **Joint direction space of `K`: `U(2) × U(2)`.** -/
theorem joint_n4c4 {W : Matrix (Fin 4) (Fin 4) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    KeepJoint (act (polarJ (skew_Tσ σ_n4c4)) (ef w_n4c4 N_n4c4) W) ↔
      ∀ k l, (k = 0 ∨ k = 1) → l ≠ 0 → l ≠ 1 → W k l = 0 ∧ W l k = 0 :=
  cdata_n4c4.joint_unitary hW

/-- **The cone leaves a `U(2)`**: any `W` that is the identity outside the block `{0, 1}` fixes
every doubly stochastic registration. -/
theorem cone_U2_n4c4 (W : Matrix (Fin 4) (Fin 4) ℂ)
    (hW : ∀ k l, (k ≠ 0 ∧ k ≠ 1) ∨ (l ≠ 0 ∧ l ≠ 1) → W k l = if k = l then 1 else 0)
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin 4)) :
    act (polarJ (skew_Tσ σ_n4c4)) (ef w_n4c4 N_n4c4) W (toE M) = toE M :=
  cdata_n4c4.cone_fixed_U2 W hW hM

theorem σ_n4c4_sq_inv : (σ_n4c4 * σ_n4c4)⁻¹ = σ_n4c4 * σ_n4c4 := by decide

/-- **`n = 4`, `[4]`: the element `-1` is the relabelling by `σ²`.** -/
theorem act_neg_n4c4 : act (polarJ (skew_Tσ σ_n4c4)) (ef w_n4c4 N_n4c4) ((-1 : ℂ) • 1) =
    Aσ (σ_n4c4 * σ_n4c4) := by
  rw [cdata_n4c4.act_scalar, J_n4c4]
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by rw [Nat.cast_ofNat, sqrt_four]
  rw [h4, smul_mul_smul_comm, sq_eq, σ_n4c4_sq_inv]
  simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero, zero_smul,
    add_zero]
  module

/-- **`n = 4`, `[4]`: the cone keeps a `ℤ₂`.** `-1` is unitary and maps every doubly stochastic
registration to a doubly stochastic one (it is the relabelling by `σ²`). With `cone_U2_n4c4`,
the stabiliser of `K` contains `U(2)` (on the lines `0, 1`) and `±1`. -/
theorem cone_neg_n4c4 {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin 4)) :
    (-1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
      act (polarJ (skew_Tσ σ_n4c4)) (ef w_n4c4 N_n4c4) ((-1 : ℂ) • 1) (toE M) =
        toE (M.reindex (σ_n4c4 * σ_n4c4) (σ_n4c4 * σ_n4c4)) ∧
      M.reindex (σ_n4c4 * σ_n4c4) (σ_n4c4 * σ_n4c4) ∈ doublyStochastic ℝ (Fin 4) :=
  ⟨scalar_unitary _ (by simp), by rw [act_neg_n4c4, Aσ_toE], reindex_mem_doublyStochastic hM⟩

end N4C4

/-! ### `n = 5`, cycle type `[3,1,1]`: dimension 14, one frequency, commutant `U(7)` -/

section N311

/-- The relative permutation for `n = 5`, cycle type `[3,1,1]`. -/
def σ_n311 : Equiv.Perm (Fin 5) := ⟨![1, 2, 0, 3, 4], ![2, 0, 1, 3, 4], by decide, by decide⟩

theorem σ_n311_pow : σ_n311 ^ 6 = 1 := by decide

theorem fix2_n311 : fixCount (σ_n311 * σ_n311) = 2 := by decide

/-- **Range dimension 14** (complex dimension 7). -/
theorem finrank_n311 : finrank ℝ (LinearMap.range (Tσ σ_n311)) = 14 := by
  have := finrank_div6 σ_n311 σ_n311_pow
  rw [fix2_n311] at this
  simp at this
  omega

/-- **One frequency `√3`**: `J = τσ/√3`. -/
theorem J_n311 : polarJ (skew_Tσ σ_n311) = (Real.sqrt ((3 : ℕ) : ℝ))⁻¹ • Tσ σ_n311 := by
  rw [polarJ_div6 σ_n311 σ_n311_pow]; norm_num

def w_n311 : Fin 7 → Fin 5 × Fin 5 → ℤ := fun k p => ![
  ![![0, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, -1, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![-1, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, -1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, -1, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, -1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 1, -1, 0, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 1, -1, 0, 0]]] k p.1 p.2
def N_n311 : Fin 7 → ℤ := ![2, 2, 2, 2, 2, 2, 2]

/-- **Minimal polynomial `X³ + 3X`.** `τσ` is annihilated by `X(X² + 3)` and by neither proper
monic factor `X` nor `X² + 3` (checked at the unit array at `(0, 0)`). -/
theorem minpoly_facts_n311 : Tσ σ_n311 ≠ 0 ∧ Tσ σ_n311 * Tσ σ_n311 + ((3 : ℤ) : ℝ) • 1 ≠ 0 ∧
    Tσ σ_n311 * Tσ σ_n311 * Tσ σ_n311 = -(3 : ℝ) • Tσ σ_n311 :=
  ⟨Tσ_ne_zero_of_finrank _ (by rw [finrank_n311]; norm_num),
    sq_add_ne_zero _ 3 (fun p => if p = (0, 0) then 1 else 0) (0, 0) (by decide +kernel),
    cube_div6 _ σ_n311_pow⟩

theorem N_n311_pos : ∀ k, 0 < N_n311 k := by decide
theorem orth_n311 : ∀ k l, zdot (w_n311 k) (w_n311 l) = if k = l then N_n311 k else 0 := by
  decide +kernel
theorem orthT_n311 : ∀ k l, zdot (w_n311 k) (zT σ_n311 (w_n311 l)) = 0 := by decide +kernel
theorem TT_n311 : ∀ k a b, zT σ_n311 (zT σ_n311 (w_n311 k)) (a, b) = -((3 : ℕ) : ℤ) * w_n311 k (a, b) := by
  decide +kernel

/-- **`n = 5`, cycle type `[3,1,1]`: the commutant is `U(7)`.** -/
theorem U_n311 (U : E (Fin 5) →ₗ[ℝ] E (Fin 5)) :
    ((∀ x, ‖U x‖ = ‖x‖) ∧ U * Tσ σ_n311 = Tσ σ_n311 * U ∧ ∀ x, Tσ σ_n311 x = 0 → U x = x) ↔
      ∃ W ∈ Matrix.unitaryGroup (Fin 7) ℂ, U = act (polarJ (skew_Tσ σ_n311)) (ef w_n311 N_n311) W :=
  (commutant_of_int σ_n311 (by norm_num) J_n311 w_n311 N_n311 N_n311_pos orth_n311 orthT_n311 TT_n311
    (by rw [finrank_n311])).2.2 U

end N311

/-! ### `n = 5`, cycle type `[3,2]` (order 6): dimension 14, one frequency, commutant `U(7)` -/

section N32

/-- The relative permutation for `n = 5`, cycle type `[3,2]` (order 6). -/
def σ_n32 : Equiv.Perm (Fin 5) := ⟨![1, 2, 0, 4, 3], ![2, 0, 1, 4, 3], by decide, by decide⟩

theorem σ_n32_pow : σ_n32 ^ 6 = 1 := by decide

theorem fix2_n32 : fixCount (σ_n32 * σ_n32) = 2 := by decide

/-- **Range dimension 14** (complex dimension 7). -/
theorem finrank_n32 : finrank ℝ (LinearMap.range (Tσ σ_n32)) = 14 := by
  have := finrank_div6 σ_n32 σ_n32_pow
  rw [fix2_n32] at this
  simp at this
  omega

/-- **One frequency `√3`**: `J = τσ/√3`. -/
theorem J_n32 : polarJ (skew_Tσ σ_n32) = (Real.sqrt ((3 : ℕ) : ℝ))⁻¹ • Tσ σ_n32 := by
  rw [polarJ_div6 σ_n32 σ_n32_pow]; norm_num

def w_n32 : Fin 7 → Fin 5 × Fin 5 → ℤ := fun k p => ![
  ![![0, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, -1, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![-1, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, -1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, -1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, -1, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 1, -1, 0, 0]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![-2, 1, 1, 0, 0]]] k p.1 p.2
def N_n32 : Fin 7 → ℤ := ![2, 2, 2, 2, 2, 2, 6]

/-- **Minimal polynomial `X³ + 3X`.** `τσ` is annihilated by `X(X² + 3)` and by neither proper
monic factor `X` nor `X² + 3` (checked at the unit array at `(0, 0)`). -/
theorem minpoly_facts_n32 : Tσ σ_n32 ≠ 0 ∧ Tσ σ_n32 * Tσ σ_n32 + ((3 : ℤ) : ℝ) • 1 ≠ 0 ∧
    Tσ σ_n32 * Tσ σ_n32 * Tσ σ_n32 = -(3 : ℝ) • Tσ σ_n32 :=
  ⟨Tσ_ne_zero_of_finrank _ (by rw [finrank_n32]; norm_num),
    sq_add_ne_zero _ 3 (fun p => if p = (0, 0) then 1 else 0) (0, 0) (by decide +kernel),
    cube_div6 _ σ_n32_pow⟩

theorem N_n32_pos : ∀ k, 0 < N_n32 k := by decide
theorem orth_n32 : ∀ k l, zdot (w_n32 k) (w_n32 l) = if k = l then N_n32 k else 0 := by
  decide +kernel
theorem orthT_n32 : ∀ k l, zdot (w_n32 k) (zT σ_n32 (w_n32 l)) = 0 := by decide +kernel
theorem TT_n32 : ∀ k a b, zT σ_n32 (zT σ_n32 (w_n32 k)) (a, b) = -((3 : ℕ) : ℤ) * w_n32 k (a, b) := by
  decide +kernel

/-- **`n = 5`, cycle type `[3,2]` (order 6): the commutant is `U(7)`.** -/
theorem U_n32 (U : E (Fin 5) →ₗ[ℝ] E (Fin 5)) :
    ((∀ x, ‖U x‖ = ‖x‖) ∧ U * Tσ σ_n32 = Tσ σ_n32 * U ∧ ∀ x, Tσ σ_n32 x = 0 → U x = x) ↔
      ∃ W ∈ Matrix.unitaryGroup (Fin 7) ℂ, U = act (polarJ (skew_Tσ σ_n32)) (ef w_n32 N_n32) W :=
  (commutant_of_int σ_n32 (by norm_num) J_n32 w_n32 N_n32 N_n32_pos orth_n32 orthT_n32 TT_n32
    (by rw [finrank_n32])).2.2 U

end N32

/-! ### `n = 5`, cycle type `[4,1]`: dimension 12, one frequency, commutant `U(6)` -/

section N41

/-- The relative permutation for `n = 5`, cycle type `[4,1]`. -/
def σ_n41 : Equiv.Perm (Fin 5) := ⟨![1, 2, 3, 0, 4], ![3, 0, 1, 2, 4], by decide, by decide⟩

theorem σ_n41_pow : σ_n41 ^ 4 = 1 := by decide

theorem fix2_n41 : fixCount (σ_n41 * σ_n41) = 1 := by decide

/-- **Range dimension 12** (complex dimension 6). -/
theorem finrank_n41 : finrank ℝ (LinearMap.range (Tσ σ_n41)) = 12 := by
  have := finrank_div4 σ_n41 σ_n41_pow
  rw [fix2_n41] at this
  simp at this
  omega

/-- **One frequency `2`**: `J = τσ/2`. -/
theorem J_n41 : polarJ (skew_Tσ σ_n41) = (Real.sqrt ((4 : ℕ) : ℝ))⁻¹ • Tσ σ_n41 := by
  rw [polarJ_div4 σ_n41 σ_n41_pow]; norm_num

def w_n41 : Fin 6 → Fin 5 × Fin 5 → ℤ := fun k p => ![
  ![![0, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, -1, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 0], ![0, -1, 0, 0, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, -1, 0, 0], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, -1], ![0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 1, 0, -1, 0]]] k p.1 p.2
def N_n41 : Fin 6 → ℤ := ![2, 2, 2, 2, 2, 2]

/-- **Minimal polynomial `X³ + 4X`.** `τσ` is annihilated by `X(X² + 4)` and by neither proper
monic factor `X` nor `X² + 4` (checked at the unit array at `(0, 0)`). -/
theorem minpoly_facts_n41 : Tσ σ_n41 ≠ 0 ∧ Tσ σ_n41 * Tσ σ_n41 + ((4 : ℤ) : ℝ) • 1 ≠ 0 ∧
    Tσ σ_n41 * Tσ σ_n41 * Tσ σ_n41 = -(4 : ℝ) • Tσ σ_n41 :=
  ⟨Tσ_ne_zero_of_finrank _ (by rw [finrank_n41]; norm_num),
    sq_add_ne_zero _ 4 (fun p => if p = (0, 0) then 1 else 0) (0, 0) (by decide +kernel),
    cube_div4 _ σ_n41_pow⟩

theorem N_n41_pos : ∀ k, 0 < N_n41 k := by decide
theorem orth_n41 : ∀ k l, zdot (w_n41 k) (w_n41 l) = if k = l then N_n41 k else 0 := by
  decide +kernel
theorem orthT_n41 : ∀ k l, zdot (w_n41 k) (zT σ_n41 (w_n41 l)) = 0 := by decide +kernel
theorem TT_n41 : ∀ k a b, zT σ_n41 (zT σ_n41 (w_n41 k)) (a, b) = -((4 : ℕ) : ℤ) * w_n41 k (a, b) := by
  decide +kernel

/-- **`n = 5`, cycle type `[4,1]`: the commutant is `U(6)`.** -/
theorem U_n41 (U : E (Fin 5) →ₗ[ℝ] E (Fin 5)) :
    ((∀ x, ‖U x‖ = ‖x‖) ∧ U * Tσ σ_n41 = Tσ σ_n41 * U ∧ ∀ x, Tσ σ_n41 x = 0 → U x = x) ↔
      ∃ W ∈ Matrix.unitaryGroup (Fin 6) ℂ, U = act (polarJ (skew_Tσ σ_n41)) (ef w_n41 N_n41) W :=
  (commutant_of_int σ_n41 (by norm_num) J_n41 w_n41 N_n41 N_n41_pos orth_n41 orthT_n41 TT_n41
    (by rw [finrank_n41])).2.2 U

end N41

/-! ### `n = 5`, cycle type `[5]`: dimension 20, two frequencies -/

section N5

open ToE.NativeComplex (IsCS cs two_frequencies aeval_eq_zero fc_eigen fc_symm)

/-- The five-cycle `0 → 1 → 2 → 3 → 4 → 0`. -/
def σ_n5 : Equiv.Perm (Fin 5) := ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩

theorem σ_n5_pow : σ_n5 ^ 10 = 1 := by decide

theorem fix2_n5 : fixCount (σ_n5 * σ_n5) = 0 := by decide

theorem fix4_n5 : fixCount (σ_n5 * σ_n5 * (σ_n5 * σ_n5)) = 0 := by decide

/-- **Range dimension 20.** -/
theorem finrank_n5 : finrank ℝ (LinearMap.range (Tσ σ_n5)) = 20 := by
  have := finrank_div10 σ_n5 σ_n5_pow
  rw [fix2_n5, fix4_n5] at this
  simp at this
  omega

/-- The two roots of `μ² + 5μ + 5`: `-4 sin²(2π/5)` and `-4 sin²(4π/5)`. -/
noncomputable def μ₁ : ℝ := (-5 + Real.sqrt 5) / 2
noncomputable def μ₂ : ℝ := (-5 - Real.sqrt 5) / 2

theorem sqrt5_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)

theorem μ₁_root : μ₁ ^ 2 + 5 * μ₁ + 5 = 0 := by unfold μ₁; nlinarith [sqrt5_sq]
theorem μ₂_root : μ₂ ^ 2 + 5 * μ₂ + 5 = 0 := by unfold μ₂; nlinarith [sqrt5_sq]

theorem sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)

theorem sqrt5_lt : Real.sqrt 5 < 5 := by nlinarith [sqrt5_sq, sqrt5_pos]

theorem μ₁_ne_zero : μ₁ ≠ 0 := by unfold μ₁; intro h; linarith [sqrt5_lt]
theorem μ₂_ne_zero : μ₂ ≠ 0 := by unfold μ₂; intro h; linarith [sqrt5_pos]
theorem μ₁_ne_μ₂ : μ₁ ≠ μ₂ := by unfold μ₁ μ₂; intro h; linarith [sqrt5_pos]

theorem quad_cases {μ : ℝ} (h : μ ^ 2 + 5 * μ + 5 = 0) : μ = μ₁ ∨ μ = μ₂ := by
  have : (μ - μ₁) * (μ - μ₂) = 0 := by unfold μ₁ μ₂; nlinarith [sqrt5_sq]
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

/-- The spectrum of `(τσ)²` lies in `{0, μ₁, μ₂}`. -/
theorem spec_n5 {μ : ℝ} (hμ : μ ∈ spec (skew_Tσ σ_n5)) : μ = 0 ∨ μ = μ₁ ∨ μ = μ₂ := by
  rcases spec_div10 σ_n5 σ_n5_pow hμ with h | h
  · exact Or.inl h
  · exact Or.inr (quad_cases h)

/-- The unit array at `(0, 0)`. -/
def δ00 : Fin 5 × Fin 5 → ℤ := fun p => if p = (0, 0) then 1 else 0

theorem z2_n5 : zT σ_n5 (zT σ_n5 δ00) (0, 0) = -2 := by decide +kernel
theorem z4_n5 : zT σ_n5 (zT σ_n5 (zT σ_n5 (zT σ_n5 δ00))) (0, 0) = 6 := by decide +kernel

/-- **Minimal polynomial `X⁵ + 5X³ + 5X` for `[5]`.** It annihilates `τσ`; dropping the factor `X`
leaves `(τσ)⁴ + 5(τσ)² + 5 ≠ 0` (value `1` at the unit array); dropping either quadratic factor
fails because both `μ₁` and `μ₂` are eigenvalues of `(τσ)²` (`two_freq_n5`). -/
theorem minpoly_facts_n5 :
    Tσ σ_n5 * Tσ σ_n5 * Tσ σ_n5 * Tσ σ_n5 * Tσ σ_n5 + (5 : ℝ) • (Tσ σ_n5 * Tσ σ_n5 * Tσ σ_n5) +
        (5 : ℝ) • Tσ σ_n5 = 0 ∧
      Tσ σ_n5 * Tσ σ_n5 * (Tσ σ_n5 * Tσ σ_n5) + (5 : ℝ) • (Tσ σ_n5 * Tσ σ_n5) + (5 : ℝ) • 1 ≠ 0 := by
  refine ⟨quintic_div10 _ σ_n5_pow, fun h => ?_⟩
  have e := congrArg (fun F => F (zE δ00) (0, 0)) h
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply, T_zE, PiLp.add_apply, PiLp.smul_apply, zE_apply, smul_eq_mul,
    LinearMap.zero_apply, PiLp.zero_apply, z2_n5, z4_n5] at e
  norm_num [δ00] at e

/-- No single nonzero eigenvalue: if the spectrum were inside `{0, ν}` for a root `ν`, then
`(τσ)⁴ x = ν (τσ)² x` at the unit array, which reads `6 = -2ν`, so `ν = -3`, not a root. -/
theorem not_single {ν : ℝ} (hν : ν ^ 2 + 5 * ν + 5 = 0) :
    ¬ ∀ μ ∈ spec (skew_Tσ σ_n5), μ = 0 ∨ μ = ν := by
  intro h
  have hz := aeval_eq_zero (skew_Tσ σ_n5) (p := X * (X - C ν)) fun μ hμ => by
    rcases h μ hμ with rfl | rfl <;> simp
  have e := congrArg (fun F => F (zE δ00) (0, 0)) hz
  simp only [map_mul, map_sub, aeval_X, aeval_C, Module.End.mul_apply, LinearMap.sub_apply,
    Module.algebraMap_end_apply, map_smul, T_zE, LinearMap.zero_apply, PiLp.sub_apply,
    PiLp.smul_apply, zE_apply, z2_n5, z4_n5, smul_eq_mul, PiLp.zero_apply] at e
  push_cast at e
  have : ν = -3 := by linarith
  rw [this] at hν; norm_num at hν

theorem μ₁_mem : μ₁ ∈ spec (skew_Tσ σ_n5) := by
  by_contra h1
  refine not_single μ₂_root fun μ hμ => ?_
  rcases spec_n5 hμ with h | h | h
  · exact Or.inl h
  · exact absurd (h ▸ hμ) h1
  · exact Or.inr h

theorem μ₂_mem : μ₂ ∈ spec (skew_Tσ σ_n5) := by
  by_contra h2
  refine not_single μ₁_root fun μ hμ => ?_
  rcases spec_n5 hμ with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (h ▸ hμ) h2

/-- **`[5]`: exactly two frequencies.** The nonzero spectrum of `(τσ)²` is exactly
`{μ₁, μ₂}` with `μ₁ ≠ μ₂` (frequencies `√(-μ₁) = 2 sin(2π/5)`, `√(-μ₂) = 2 sin(4π/5)`). -/
theorem two_freq_n5 :
    μ₁ ∈ spec (skew_Tσ σ_n5) ∧ μ₂ ∈ spec (skew_Tσ σ_n5) ∧ μ₁ ≠ μ₂ ∧ μ₁ ≠ 0 ∧ μ₂ ≠ 0 ∧
      ∀ μ ∈ spec (skew_Tσ σ_n5), μ ≠ 0 → μ = μ₁ ∨ μ = μ₂ :=
  ⟨μ₁_mem, μ₂_mem, μ₁_ne_μ₂, μ₁_ne_zero, μ₂_ne_zero, fun _ hμ h0 =>
    (spec_n5 hμ).resolve_left h0⟩

/-- **`[5]`: the native complex structure is not unique.** Flipping `J` on one frequency gives
another complex structure built from `τσ`, neither `J` nor `-J` (`two_frequencies`). -/
theorem nonunique_n5 :
    ∃ φ : ℝ → ℝ, IsCS (skew_Tσ σ_n5) φ ∧ cs (skew_Tσ σ_n5) φ ≠ polarJ (skew_Tσ σ_n5) ∧
      cs (skew_Tσ σ_n5) φ ≠ -polarJ (skew_Tσ σ_n5) :=
  two_frequencies _ μ₁_mem μ₂_mem μ₁_ne_zero μ₂_ne_zero μ₁_ne_μ₂

/-- The spectral projection of `(τσ)²` onto eigenvalue `μ`. -/
noncomputable def specProj (μ : ℝ) : E (Fin 5) →ₗ[ℝ] E (Fin 5) :=
  fc (skew_Tσ σ_n5) fun ν => if ν = μ then 1 else 0

theorem specProj_idem (μ : ℝ) : IsIdempotentElem (specProj μ) := by
  show specProj μ * specProj μ = specProj μ
  rw [specProj, ← fc_mul]
  exact fc_congr _ fun ν _ => by split_ifs <;> simp

/-- The range of the spectral projection is the `μ`-eigenspace of `(τσ)²`. -/
theorem range_specProj {μ : ℝ} (hμ : μ ∈ spec (skew_Tσ σ_n5)) (v : E (Fin 5)) :
    v ∈ LinearMap.range (specProj μ) ↔ (Tσ σ_n5 * Tσ σ_n5) v = μ • v := by
  constructor
  · rintro ⟨x, rfl⟩
    have e : (Tσ σ_n5 * Tσ σ_n5) * specProj μ = μ • specProj μ := by
      rw [specProj, ← fc_id, ← fc_mul, ← fc_smul]
      exact fc_congr _ fun ν _ => by split_ifs with h <;> simp [h]
    have := congrArg (fun F => F x) e
    simpa only [Module.End.mul_apply, LinearMap.smul_apply] using this
  · intro hv
    refine ⟨v, ?_⟩
    rw [specProj, fc_eigen _ _ hv hμ, ite_eq_left_iff.2 (fun h => absurd rfl h), one_smul]

/-- Trace of a spectral projection, for either root `μ` (other root `μ'`). -/
theorem trace_specProj {μ μ' : ℝ} (hμ : μ ^ 2 + 5 * μ + 5 = 0) (hμ' : μ' ^ 2 + 5 * μ' + 5 = 0)
    (hne : μ ≠ μ') :
    LinearMap.trace ℝ _ (specProj μ) = 10 := by
  have h0 : μ ≠ 0 := by rintro rfl; norm_num at hμ
  have hsum : μ + μ' = -5 := by
    have : (μ - μ') * (μ + μ' + 5) = 0 := by linear_combination hμ - hμ'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · linarith
  have hd : μ * (μ - μ') ≠ 0 := mul_ne_zero h0 (sub_ne_zero.2 hne)
  have hP : specProj μ = (μ * (μ - μ'))⁻¹ •
      (Tσ σ_n5 * Tσ σ_n5 * (Tσ σ_n5 * Tσ σ_n5) - μ' • (Tσ σ_n5 * Tσ σ_n5)) := by
    rw [specProj, ToE.NativeComplex.fc_eq_aeval (skew_Tσ σ_n5)
      (p := C (μ * (μ - μ'))⁻¹ * (X * X - C μ' * X))]
    · simp only [map_mul, map_sub, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
    · intro ν hν
      simp only [eval_mul, eval_sub, eval_C, eval_X]
      rcases spec_n5 hν with rfl | rfl | rfl
      · simp [Ne.symm h0]
      · rcases quad_cases hμ with rfl | rfl <;> rcases quad_cases hμ' with rfl | rfl
        all_goals first | exact absurd rfl hne | skip
        · field_simp; simp
        · simp [μ₁_ne_μ₂]
      · rcases quad_cases hμ with rfl | rfl <;> rcases quad_cases hμ' with rfl | rfl
        all_goals first | exact absurd rfl hne | skip
        · simp [μ₁_ne_μ₂.symm]
        · field_simp; simp
  rw [hP, map_smul, map_sub, map_smul, trace_four, trace_sq, fix2_n5, fix4_n5]
  simp only [Fintype.card_fin, smul_eq_mul]
  rw [inv_mul_eq_iff_eq_mul₀ hd]
  have hμ'e : μ' = -5 - μ := by linarith
  subst hμ'e
  push_cast
  linear_combination (-20 : ℝ) * hμ

/-- **`[5]`: each frequency eigenspace has real dimension 10 (complex dimension 5).** -/
theorem finrank_eig_n5 {μ : ℝ} (hμ : μ = μ₁ ∨ μ = μ₂) :
    finrank ℝ (LinearMap.range (specProj μ)) = 10 := by
  have h := (LinearMap.IsIdempotentElem.isProj_range _ (specProj_idem μ)).trace
  have ht : LinearMap.trace ℝ _ (specProj μ) = 10 := by
    rcases hμ with rfl | rfl
    · exact trace_specProj μ₁_root μ₂_root μ₁_ne_μ₂
    · exact trace_specProj μ₂_root μ₁_root μ₁_ne_μ₂.symm
  rw [ht] at h
  exact_mod_cast h.symm

end N5

end Cases

end ToE.CycleTable
