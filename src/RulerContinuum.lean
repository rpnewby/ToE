import Mathlib
import TimeRuler

/-!
# What a ruler can and cannot do for the WOP850 floor (G06, third unit)

`TimeRuler` showed that the native data fix no step length, so a dimensionful energy needs one
external datum. The admitted WOP850 result
(`toe:theorem:p1422-wop850-native-temporal-decay-rate-and-physical-ruler-obstruction-v1`) gives a
floor, not a value: every non-vacuum spectral value is at most 27/35, so `a * E ≥ log (35/27)` in
units of the native step `a`. It is a finite-regulator result; the continuum route is not produced.
This file asks exactly what a ruler adds, and whether a floor per native step survives a
continuum limit.

## Results

One datum, one spectral value: no test.
* `fit_any`: for `0 < λ < 1` and every target energy `E* > 0` there is a step `a > 0` with decay
  energy exactly `E*`. One measured energy can always be matched, so it tests nothing.
* `floor_satisfiable`: for every `E* > 0` some step `a > 0` satisfies the floor with `E*`. The
  floor alone constrains no energy until the step is fixed independently.

Where native content lives: ratios.
* `energy_ratio`: the ratio of two decay energies at one step is `log λ₁ / log λ₂`, whatever the
  step. Testable native content is a ratio of native quantities.
* `predict_second`: once one energy fixes the step, a second spectral value predicts its energy
  uniquely, as the first times the log ratio.

The floor and a continuum limit.
* `step_lower_bound`: a fixed physical gap `m > 0` that obeys the floor forces the step to be at
  least `c / m`.
* `floor_forces_divergence`: if steps `a k → 0` and `a k * E k ≥ c > 0` for every `k`, then
  `E k → ∞`.
* `no_finite_continuum_gap`: so no sequence of regulators with steps tending to zero can keep a
  floor per native step and have physical gaps converging to a finite value.
* `floor_dichotomy`: for a floor `c > 0` and a finite gap `m > 0` that it bounds at every
  regulator of a family, the steps of that family are bounded below by `c / m` and so cannot tend
  to zero.

Classification: exact. For WOP850 (`c = log (35/27)`): a ruler can turn the floor into a lower
bound on the gap at a given step (`E ≥ c / a`), or on the step for a given gap (`a ≥ c / m`),
never into a value; and a floor that holds
in native-step units at every refinement is incompatible with a finite continuum gap. A physical
gap export therefore needs one of: a physical, non-vanishing step (discreteness is physical), or a
floor that weakens along the refinement in native-step units (equivalently, is stated in fixed
physical units). No physical identification is made here.
-/

namespace ToE.RulerContinuum

open Real Filter Topology ToE.TimeRuler

/-! ## One datum, one spectral value -/

/-- **One energy can always be matched.** -/
theorem fit_any {lam Estar : ℝ} (hl : 0 < lam) (hl1 : lam < 1) (hE : 0 < Estar) :
    ∃ a : ℝ, 0 < a ∧ energy lam a = Estar := by
  have hlog : 0 < -log lam := neg_pos.2 (log_neg hl hl1)
  refine ⟨-log lam / Estar, div_pos hlog hE, ?_⟩
  rw [energy, div_div_cancel₀ hlog.ne']

/-- **The floor alone constrains no energy.** For every `E* > 0` some step satisfies it. -/
theorem floor_satisfiable {c Estar : ℝ} (hE : 0 < Estar) : ∃ a : ℝ, 0 < a ∧ c ≤ a * Estar := by
  refine ⟨max c 1 / Estar, div_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) hE, ?_⟩
  rw [div_mul_cancel₀ _ hE.ne']
  exact le_max_left _ _

/-! ## Ratios -/

/-- **The ratio of decay energies does not depend on the step.** -/
theorem energy_ratio {l1 l2 a : ℝ} (ha : 0 < a) :
    energy l1 a / energy l2 a = log l1 / log l2 := by
  rw [energy, energy, div_div_div_cancel_right₀ ha.ne', neg_div_neg_eq]

/-- **A second spectral value is predicted once one energy fixes the step.** -/
theorem predict_second {l1 l2 a : ℝ} (hl1 : 0 < l1) (hl1' : l1 < 1) (ha : 0 < a) :
    energy l2 a = energy l1 a * (log l2 / log l1) := by
  have h : log l1 ≠ 0 := (log_neg hl1 hl1').ne
  rw [energy, energy]
  field_simp

/-! ## The floor and a continuum limit -/

/-- **A fixed gap obeying the floor bounds the step below.** -/
theorem step_lower_bound {c a m : ℝ} (hm : 0 < m) (h : c ≤ a * m) : c / m ≤ a :=
  (div_le_iff₀ hm).2 h

/-- **A floor per native step forces divergence as the step goes to zero.** -/
theorem floor_forces_divergence {a E : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : ∀ k, 0 < a k)
    (hfloor : ∀ k, c ≤ a k * E k) (hlim : Tendsto a atTop (𝓝 0)) :
    Tendsto E atTop atTop := by
  have hlim' : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall ha⟩
  have hinv : Tendsto (fun k => c * (a k)⁻¹) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hlim').const_mul_atTop hc
  refine tendsto_atTop_mono (fun k => ?_) hinv
  have := (div_le_iff₀' (ha k)).2 (hfloor k)
  rwa [div_eq_mul_inv] at this

/-- **No finite continuum gap under a floor per native step.** -/
theorem no_finite_continuum_gap {a E : ℕ → ℝ} {c m : ℝ} (hc : 0 < c) (ha : ∀ k, 0 < a k)
    (hfloor : ∀ k, c ≤ a k * E k) (hlim : Tendsto a atTop (𝓝 0))
    (hE : Tendsto E atTop (𝓝 m)) : False :=
  not_tendsto_nhds_of_tendsto_atTop (floor_forces_divergence hc ha hfloor hlim) m hE

/-- **The dichotomy.** If a floor `c > 0` bounds a finite gap `m > 0` at every regulator of a
family, the steps are bounded below by `c / m`, so they cannot tend to zero. -/
theorem floor_dichotomy {a : ℕ → ℝ} {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hfloor : ∀ k, c ≤ a k * m) :
    (∀ k, c / m ≤ a k) ∧ ¬ Tendsto a atTop (𝓝 0) := by
  refine ⟨fun k => step_lower_bound hm (hfloor k), fun hlim => ?_⟩
  have hpos : 0 < c / m := div_pos hc hm
  have hev := hlim.eventually (gt_mem_nhds hpos)
  obtain ⟨k, hk⟩ := hev.exists
  exact absurd (step_lower_bound hm (hfloor k)) (not_le.2 hk)

/-- The WOP850 constant is positive. -/
theorem wop850_c_pos : 0 < log (35 / 27 : ℝ) := log_pos (by norm_num)

end ToE.RulerContinuum
