import NativeComplex
import ChainClosure

/-!
# The native complex structure: in what sense it is canonical, and what fixes its sign (G05)

`NativeComplex` builds `J = T(-T²)^{-1/2}`, the polar part of a skew `T`, and shows that with two
frequencies other complex structures can be built from `T` (`two_frequencies`). This module
states exactly what singles out the polar part, and where its orientation comes from.

* `coeff_eq_gInv`, `polarJ_unique`: among the complex structures `T φ(T²)` built from `T`
  (`IsCS`), the polar part is the only one whose coefficient is positive on every nonzero
  frequency. Equivalently it is the one with `T = J|T|`, `|T| ≥ 0`: canonical given `T`, with no
  choice made per frequency. The others flip the sign of `J` on some frequencies.
* `fc_neg`, `polarJ_neg`: negating `T` negates its polar part.
* `Tσ_inv`, `polarJ_inv`: reversing the spine permutation reverses the coupling,
  `τ(σ⁻¹) = -τσ`, and replaces `J` by the conjugate structure `-J`.
* `relPerm_swap`, `polarJ_relPerm_swap`: when σ is the reference permutation between two
  registrations (`ChainClosure.complex_from_sigma_only`), reading them in the other order
  inverts σ and conjugates `J`. So the orientation of the native complex structure, `i` versus
  `-i`, is the order of the two replays it compares; nothing else in the construction fixes it.

Not shown here: that the order of the two replays is fixed natively (for example by the arrow
that S gives, `NativeLaws.arrow_unique`), and any identification of this `J` with the complex
structure of the matter carrier, which still enters by premise (P1, P4, L5).

Classification: derivation (canonicity and orientation of an existing construction).
-/

namespace ToE.NativeComplexOrientation

open ToE.NativeComplex
open scoped InnerProductSpace
open Polynomial Module

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {T : E →ₗ[ℝ] E}

/-- On a nonzero frequency, a positive complex-structure coefficient is the polar one. -/
theorem coeff_eq_gInv (hT : Skew T) {φ : ℝ → ℝ} (h : IsCS hT φ) {μ : ℝ} (hμ : μ ∈ spec hT)
    (h0 : μ ≠ 0) (hp : 0 < φ μ) : φ μ = gInv μ := by
  have hneg : μ < 0 := lt_of_le_of_ne (spec_nonpos hT hμ) h0
  have hg := isCS_gInv hT μ hμ h0
  have hf := h μ hμ h0
  have hgp : 0 < gInv μ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hsq : φ μ ^ 2 = gInv μ ^ 2 := by
    have : μ * (φ μ ^ 2 - gInv μ ^ 2) = 0 := by rw [mul_sub]; linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h0)
  nlinarith [sq_nonneg (φ μ - gInv μ), sq_nonneg (φ μ + gInv μ)]

/-- **Canonicity.** The polar part is the unique complex structure built from `T` whose
coefficient is positive on every nonzero frequency. -/
theorem polarJ_unique (hT : Skew T) {φ : ℝ → ℝ} (h : IsCS hT φ)
    (hpos : ∀ μ ∈ spec hT, μ ≠ 0 → 0 < φ μ) : cs hT φ = polarJ hT := by
  have key : fc hT (fun μ => ind μ * φ μ) = fc hT (fun μ => ind μ * gInv μ) := by
    refine fc_congr hT fun μ hμ => ?_
    by_cases h0 : μ = 0
    · simp [ind, h0]
    · rw [coeff_eq_gInv hT h hμ h0 (hpos μ hμ h0)]
  calc cs hT φ = (T * proj hT) * fc hT φ := by rw [cs, T_proj]
    _ = T * fc hT (fun μ => ind μ * φ μ) := by rw [mul_assoc, proj, ← fc_mul]
    _ = T * fc hT (fun μ => ind μ * gInv μ) := by rw [key]
    _ = (T * proj hT) * fc hT gInv := by rw [mul_assoc, proj, ← fc_mul]
    _ = polarJ hT := by rw [T_proj]; rfl

/-- Negating `T` leaves the functional calculus of `T²` unchanged. -/
theorem fc_neg (hT : Skew T) (hT' : Skew (-T)) (φ : ℝ → ℝ) : fc hT' φ = fc hT φ := by
  have hsq : (-T) * (-T) = T * T := neg_mul_neg T T
  rw [fc_eq_aeval hT' (p := Lagrange.interpolate (spec hT) id φ), hsq]
  · rfl
  · intro μ hμ
    obtain ⟨v, hv0, hv⟩ := exists_eigvec hT' hμ
    rw [hsq] at hv
    exact eval_interp hT φ (mem_spec hT hv0 hv)

/-- **Orientation.** Negating `T` negates its polar part. -/
theorem polarJ_neg (hT : Skew T) (hT' : Skew (-T)) : polarJ hT' = -polarJ hT := by
  rw [polarJ, polarJ, cs, cs, fc_neg hT hT', neg_mul]

end General

section Spine
variable {ι : Type} [Fintype ι]

/-- Reversing σ reverses the coupling: `τ(σ⁻¹) = -τσ`. -/
theorem Tσ_inv (σ : Equiv.Perm ι) : Tσ σ⁻¹ = -Tσ σ := by
  refine LinearMap.ext fun x => ?_
  ext p
  rw [Tσ_apply, LinearMap.neg_apply]
  change _ = -(Tσ σ x p)
  rw [Tσ_apply]
  obtain ⟨a, b⟩ := p
  simp [Equiv.Perm.inv_def, Equiv.prodCongr_apply]

variable [DecidableEq ι]

/-- **The native J of the reversed spine is the conjugate structure.** -/
theorem polarJ_inv (σ : Equiv.Perm ι) :
    polarJ (skew_Tσ σ⁻¹) = -polarJ (skew_Tσ σ) := by
  have h := polarJ_neg (skew_Tσ σ) (by rw [← Tσ_inv]; exact skew_Tσ σ⁻¹)
  have e : Tσ σ⁻¹ = -Tσ σ := Tσ_inv σ
  convert h using 2

end Spine

section Replays
open ToE.SpineInterface (relPerm relPerm_spec)

/-- Reading the two registrations in the other order inverts the reference permutation. -/
theorem relPerm_swap {Ω Λ : Type} (k₁ k₂ : Ω → Λ) (h₁ : Function.Injective k₁)
    (h₂ : Function.Injective k₂) (hr : Set.range k₁ = Set.range k₂) :
    relPerm k₂ k₁ h₂ h₁ hr.symm = (relPerm k₁ k₂ h₁ h₂ hr)⁻¹ := by
  refine Equiv.ext fun x => ?_
  apply h₁
  rw [relPerm_spec k₂ k₁ h₂ h₁ hr.symm x,
    ← relPerm_spec k₁ k₂ h₁ h₂ hr ((relPerm k₁ k₂ h₁ h₂ hr)⁻¹ x),
    ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- **The orientation of J is the order of the two replays.** Swapping the registrations
replaces the native complex structure by its conjugate. -/
theorem polarJ_relPerm_swap {Ω Λ : Type} [Fintype Ω] [DecidableEq Ω] (k₁ k₂ : Ω → Λ)
    (h₁ : Function.Injective k₁) (h₂ : Function.Injective k₂)
    (hr : Set.range k₁ = Set.range k₂) :
    polarJ (skew_Tσ (relPerm k₂ k₁ h₂ h₁ hr.symm)) =
      -polarJ (skew_Tσ (relPerm k₁ k₂ h₁ h₂ hr)) := by
  rw [relPerm_swap k₁ k₂ h₁ h₂ hr]
  exact polarJ_inv _

end Replays

end ToE.NativeComplexOrientation
