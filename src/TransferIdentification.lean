import Mathlib
import ReflectionOperator
import WOP850Transfer
import VacuumReader

/-!
# What the two P17 identifications need (G07, G06)

`VacuumReader` derives obligation (a) of P17 Step 8 conditional on two identifications: P17's
reflection transfer with WOP850's `T̂`, and P17's reflection-fixed reader with the vacuum
projection. They concern P17's own definitions, so no Lean proof can make them. This file proves
what each one depends on.

* `eq_of_form_single`, `eq_iff_forms`: two symmetric transfers with the same single-step
  reflection form (`⟪x, T x⟫` for every state) are equal, and then they agree on every
  reflection form. So the transfer identification is exactly an identification of reflection
  forms, and the single-step ones suffice.
* `site_form_blind`: the single-state form through a time slice is `⟪x, x⟫` for every transfer,
  so the transfer cannot be identified from that data.
* `fixed_iff_reader`: for any transfer with WOP850's typing (`q < 1`), a vector is fixed exactly
  when it equals its vacuum reading. The reader identification therefore follows from the typing
  alone, without the transfer identification.
* `family`, `family_typing`, `family_injective`: the typing does not fix the transfer. For every
  `μ ∈ [0, q]`, the vacuum projection plus `μ` times its complement has the typing with the same
  vacuum and gap, and different `μ` give different transfers whenever some nonzero state is
  orthogonal to the vacuum.

Classification for G07 (shared with G06): exact reduction. The reader identification is
conditional only on P17's transfer having WOP850's typing; the transfer identification is a
datum the typing does not supply, equivalent to equality of single-step reflection forms.
-/

namespace ToE.TransferIdentification

open ToE.ReflectionOperator ToE.WOP850Transfer ToE.VacuumReader
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The single-step reflection form determines a symmetric transfer.** -/
theorem eq_of_form_single {S T : E →ₗ[ℝ] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (h : ∀ x, form S 1 0 (fun _ => x) = form T 1 0 (fun _ => x)) : S = T := by
  have hD : (S - T).IsSymmetric := fun x y => by
    simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, hS x y, hT x y]
  have h0 : ∀ x, ⟪(S - T) x, x⟫ = 0 := fun x => by
    have hx := h x
    rw [form_single, form_single] at hx
    rw [LinearMap.sub_apply, inner_sub_left, real_inner_comm x (S x), real_inner_comm x (T x)] at *
    linarith
  exact sub_eq_zero.1 ((hD.inner_map_self_eq_zero).1 h0)

/-- **Equal transfers exactly when the single-step reflection forms agree**, and then every
reflection form agrees. -/
theorem eq_iff_forms {S T : E →ₗ[ℝ] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric) :
    S = T ↔ ∀ c N (v : Fin (N + 1) → E), form S c N v = form T c N v :=
  ⟨fun h _ _ _ => h ▸ rfl, fun h => eq_of_form_single hS hT fun _ => h 1 0 _⟩

/-- **A single state reflected through a time slice does not see the transfer.** -/
theorem site_form_blind (T : E →ₗ[ℝ] E) (x : E) : form T 0 0 (fun _ => x) = ⟪x, x⟫ := by
  simp [form]

/-- **For any transfer with WOP850's typing, the fixed vectors are exactly the vacuum
readings.** -/
theorem fixed_iff_reader {T : E →ₗ[ℝ] E} {Ω : E} {q : ℝ} (h : Typing T Ω q) (hq1 : q < 1)
    (z : E) : T z = z ↔ z = reader Ω z := by
  refine ⟨fixed_unique h hq1, fun hz => ?_⟩
  have := pow_reader h 1 z
  rw [pow_one] at this
  rw [hz]; exact this

/-- The vacuum projection as a linear map. -/
noncomputable def proj (Ω : E) : E →ₗ[ℝ] E where
  toFun := reader Ω
  map_add' x y := by simp only [reader, inner_add_right, add_div, add_smul]
  map_smul' c x := by
    simp only [reader, inner_smul_right, RingHom.id_apply, smul_smul, mul_div_assoc]

/-- The vacuum projection plus `μ` times its complement. -/
noncomputable def family (Ω : E) (μ : ℝ) : E →ₗ[ℝ] E :=
  proj Ω + μ • (LinearMap.id - proj Ω)

theorem inner_reader (Ω x y : E) : ⟪reader Ω x, y⟫ = ⟪Ω, x⟫ * ⟪Ω, y⟫ / ‖Ω‖ ^ 2 := by
  simp only [reader, inner_smul_left, RCLike.conj_to_real]
  ring

theorem family_apply (Ω : E) (μ : ℝ) (x : E) :
    family Ω μ x = reader Ω x + μ • (x - reader Ω x) := rfl

theorem inner_family (Ω : E) (μ : ℝ) (x y : E) :
    ⟪family Ω μ x, y⟫ = (1 - μ) * (⟪Ω, x⟫ * ⟪Ω, y⟫ / ‖Ω‖ ^ 2) + μ * ⟪x, y⟫ := by
  rw [family_apply, inner_add_left, inner_smul_left, inner_sub_left, inner_reader,
    RCLike.conj_to_real]
  ring

theorem reader_orth {Ω w : E} (hw : ⟪Ω, w⟫ = 0) : reader Ω w = 0 := by
  simp [reader, hw]

theorem reader_self {Ω : E} (hΩ : Ω ≠ 0) : reader Ω Ω = Ω := by
  have h : ‖Ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hΩ)
  simp [reader, div_self h]

/-- **Every member of the family has WOP850's typing**, with the same vacuum and gap. -/
theorem family_typing {Ω : E} (hΩ : Ω ≠ 0) {q μ : ℝ} (hμ0 : 0 ≤ μ) (hμq : μ ≤ q) :
    Typing (family Ω μ) Ω q where
  pos := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [inner_family, real_inner_comm (family Ω μ y) x, inner_family, real_inner_comm x y]
      ring
    · simp only [RCLike.re_to_real]
      rw [inner_family]
      have hn : 0 < ‖Ω‖ ^ 2 := by positivity
      have cs := real_inner_mul_inner_self_le Ω x
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at cs
      rw [real_inner_self_eq_norm_sq]
      have h1 : ⟪Ω, x⟫ * ⟪Ω, x⟫ / ‖Ω‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [div_le_iff₀ hn]; linarith
      have h2 : 0 ≤ ⟪Ω, x⟫ * ⟪Ω, x⟫ / ‖Ω‖ ^ 2 := div_nonneg (mul_self_nonneg _) hn.le
      nlinarith
  vac_ne := hΩ
  vac := by rw [family_apply, reader_self hΩ, sub_self, smul_zero, add_zero]
  gap w hw := by
    rw [family_apply, reader_orth hw, sub_zero, zero_add, norm_smul, Real.norm_of_nonneg hμ0]
    exact mul_le_mul_of_nonneg_right hμq (norm_nonneg w)

/-- **Different parameters give different transfers** when a nonzero state is orthogonal to the
vacuum. -/
theorem family_injective {Ω w : E} (hw : ⟪Ω, w⟫ = 0) (hw0 : w ≠ 0) {μ ν : ℝ}
    (h : family Ω μ = family Ω ν) : μ = ν := by
  have hx := congrArg (fun T : E →ₗ[ℝ] E => T w) h
  simp only [family_apply, reader_orth hw, sub_zero, zero_add] at hx
  exact smul_left_injective ℝ hw0 hx

end ToE.TransferIdentification
