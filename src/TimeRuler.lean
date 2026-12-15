import Mathlib

/-!
# No native time ruler (G06, first unit)

The admitted WOP850 result (`toe:theorem:p1422-wop850-native-temporal-decay-rate-and-physical-
ruler-obstruction-v1`) gives a discrete native transfer `T` with a dimensionless decay-rate floor:
every non-vacuum spectral value `λ` satisfies `λ ≤ 27/35`, so `-log λ ≥ log (35/27)` per native
step. The admitted obstruction records that no physical proper-time ruler, Hamiltonian or mass
export is filed for that step. This file makes the ruler part exact.

## Results

* `Calibration`: a continuous-time extension of the native step, a semigroup `S` on `ℝ≥0` with
  `S a = T` at some step length `a > 0`.
* `Calibration.records`: every calibration reproduces the native record sequence,
  `S (n * a) = T ^ n`.
* `Calibration.rescale`, `step_arbitrary`: if one calibration exists, then for every `b > 0` there
  is a calibration with step `b`. **The native data determine no step length.**
* `records_agree`: any two calibrations give the same native records, so no function of the
  native records distinguishes them (`native_observable_blind`).
* `energy`, `exp_neg_step_energy`, `energy_unique`: for a spectral value `0 < λ ≤ 1` and step `a`,
  the decay energy `E = -log λ / a` is the unique `E` with `exp (-a E) = λ`.
* `energy_injective`: for `0 < λ < 1` distinct steps give distinct energies, so the energy scale is
  as undetermined as the step.
* `step_energy_invariant`, `wop850_floor`: only the dimensionless product `a * E = -log λ` is
  native, and the WOP850 bound `λ ≤ 27/35` gives `a * E ≥ log (35/27) > 0`.

Classification: certified non-identifiability (an impossibility result for native derivation of a
time, energy or mass unit from the native transfer alone). A physical unit can enter only as an
extra datum (a calibration), which the bridge must then supply and justify. This formalises the
scale part of WOP850 at the level of semigroups and spectral values. It does not construct a
Hamiltonian operator, a strongly continuous semigroup or a relativistic dispersion, and it says
nothing about what the extra datum is.
-/

namespace ToE.TimeRuler

open Real NNReal

/-! ## Calibrations of a discrete step -/

/-- A continuous-time extension of the native step `T`: a semigroup on `ℝ≥0` taking the value `T`
at the step length `a > 0`. -/
structure Calibration (M : Type*) [Monoid M] (T : M) where
  S : ℝ≥0 → M
  map_zero : S 0 = 1
  map_add : ∀ s t, S (s + t) = S s * S t
  step : ℝ≥0
  step_pos : 0 < step
  at_step : S step = T

namespace Calibration

variable {M : Type*} [Monoid M] {T : M}

/-- **Every calibration reproduces the native records.** -/
theorem records (c : Calibration M T) (n : ℕ) : c.S (n * c.step) = T ^ n := by
  induction n with
  | zero => simp [c.map_zero]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, c.map_add, ih, c.at_step, pow_succ]

/-- Rescaling time by `k > 0` gives another calibration of the same step, with step `step / k`. -/
noncomputable def rescale (c : Calibration M T) (k : ℝ≥0) (hk : 0 < k) : Calibration M T where
  S t := c.S (k * t)
  map_zero := by simp [c.map_zero]
  map_add s t := by rw [mul_add, c.map_add]
  step := c.step / k
  step_pos := div_pos c.step_pos hk
  at_step := by
    show c.S (k * (c.step / k)) = T
    rw [mul_div_cancel₀ _ hk.ne', c.at_step]

/-- **The native data determine no step length.** If `T` has one calibration, it has one with
every positive step. -/
theorem step_arbitrary (c : Calibration M T) (b : ℝ≥0) (hb : 0 < b) :
    ∃ c' : Calibration M T, c'.step = b := by
  refine ⟨c.rescale (c.step / b) (div_pos c.step_pos hb), ?_⟩
  show c.step / (c.step / b) = b
  rw [div_div_cancel₀ c.step_pos.ne']

end Calibration

/-- Any two calibrations of the same step give the same native records. -/
theorem records_agree {M : Type*} [Monoid M] {T : M} (c c' : Calibration M T) (n : ℕ) :
    c.S (n * c.step) = c'.S (n * c'.step) := by
  rw [c.records, c'.records]

/-- **No native observable distinguishes calibrations.** Any function of the native record
sequence takes the same value on every calibration. -/
theorem native_observable_blind {M β : Type*} [Monoid M] {T : M} (F : (ℕ → M) → β)
    (c c' : Calibration M T) :
    F (fun n => c.S (n * c.step)) = F (fun n => c'.S (n * c'.step)) :=
  congrArg F (funext (records_agree c c'))

/-! ## Spectral values: energy is fixed only up to the step -/

/-- The decay energy of a spectral value `λ` at step `a`. -/
noncomputable def energy (lam a : ℝ) : ℝ := -log lam / a

theorem exp_neg_step_energy {lam a : ℝ} (hl : 0 < lam) (ha : 0 < a) :
    exp (-(a * energy lam a)) = lam := by
  rw [energy, mul_div_cancel₀ _ ha.ne', neg_neg, exp_log hl]

/-- The decay energy is the unique solution of `exp (-a E) = λ`. -/
theorem energy_unique {lam a E : ℝ} (ha : 0 < a) (h : exp (-(a * E)) = lam) :
    E = energy lam a := by
  have h2 : -(a * E) = log lam := by rw [← h, log_exp]
  rw [energy]
  field_simp
  linarith

/-- Only the dimensionless product is fixed: `a * E = -log λ` for every step. -/
theorem step_energy_invariant {lam a : ℝ} (ha : 0 < a) : a * energy lam a = -log lam := by
  rw [energy, mul_div_cancel₀ _ ha.ne']

/-- **Distinct steps give distinct energies** for a non-vacuum value `0 < λ < 1`. -/
theorem energy_injective {lam : ℝ} (hl : 0 < lam) (hl1 : lam < 1) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (h : energy lam a = energy lam b) : a = b := by
  have hlog : 0 < -log lam := neg_pos.2 (log_neg hl hl1)
  rw [energy, energy, div_eq_div_iff ha.ne' hb.ne'] at h
  have := mul_left_cancel₀ hlog.ne' h
  linarith

/-- **The WOP850 floor in dimensionless form.** If `0 < λ ≤ 27/35` then `a * E ≥ log (35/27)`,
which is positive, for every step `a`. -/
theorem wop850_floor {lam a : ℝ} (hl : 0 < lam) (hle : lam ≤ 27 / 35) (ha : 0 < a) :
    log (35 / 27) ≤ a * energy lam a ∧ 0 < log (35 / 27) := by
  refine ⟨?_, log_pos (by norm_num)⟩
  rw [step_energy_invariant ha, ← log_inv]
  apply log_le_log (by norm_num)
  rw [show (35 / 27 : ℝ) = (27 / 35)⁻¹ by norm_num]
  exact inv_anti₀ hl hle

end ToE.TimeRuler
