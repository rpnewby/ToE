import Mathlib
import TimeRuler

/-!
# When a native step has a time generator (G06, second unit)

`TimeRuler` showed that a calibration of the native step, if one exists, can have any step
length. This file asks the other half of the WOP850 Hamiltonian question, one spectral value at a
time: does a continuous calibration exist, and is it unique once the step length is fixed?

A spectral value `λ` of the transfer acts on its mode by multiplication, so a calibration of that
mode is a `Calibration ℝ λ`: a semigroup `S : ℝ≥0 → ℝ` with `S 0 = 1`, `S (s + t) = S s * S t`
and `S a = λ` at the step `a > 0`.

## Results

* `no_calibration_of_neg`: a negative value has no calibration at all, continuous or not.
* `no_continuous_calibration_of_zero`: the value `0` (WOP850's complete one-step extinction) has
  no continuous calibration.
* `continuous_calibration_pos`: every value of a continuous calibration is positive.
* `exists_calibration`: a value `0 < λ` has the continuous calibration `t ↦ λ ^ (t / a)` for
  every step `a > 0`.
* `calibration_unique`: two continuous calibrations of the same value `0 < λ` with the same step
  are equal. So `S t = λ ^ (t / a)` is the only one (`calibration_eq_rpow`), and its generator
  `-log λ / a` (the decay energy of `TimeRuler.energy`) is forced.
* `diag_*`: the same holds for a diagonal transfer with finitely many modes, on `Fin k → ℝ`: a
  continuous calibration exists iff every eigenvalue is positive, and it is unique among diagonal
  calibrations (those acting mode by mode) given the step.

So for a transfer with finitely many modes, a continuous-time generator exists exactly when `0` is
not an eigenvalue; among diagonal calibrations it is then unique up to the step length, which
`TimeRuler` showed the native data do not fix. Classification: exact (existence, and uniqueness
among diagonal calibrations, per mode and for finite diagonal transfers). Uniqueness does not
extend to arbitrary operator calibrations: with a repeated eigenvalue a rotation inside the
eigenspace can be added (for `T = (1/2) I₂`, both `(1/2)^(t/a) I₂` and `(1/2)^(t/a) R(2πt/a)` are
continuous calibrations with step `a`, with different generators); requiring a self-adjoint
generator, or a calibration that preserves the modes, restores it. This does not extend as stated to infinitely many modes: there `0` can lie in the
spectrum without being an eigenvalue and without obstructing a strongly continuous calibration (on
ℓ², `T eₙ = exp (-n) eₙ` has the calibration `S t eₙ = exp (-n t) eₙ`); a zero eigenvalue still
obstructs the calibration of its own mode. Not shown: the operator statement for a general positive
self-adjoint transfer; whether `0` is an eigenvalue of the native transfer; any physical
identification of the generator.
-/

namespace ToE.TimeGenerator

open Real NNReal Filter Topology ToE.TimeRuler

/-! ## Semigroups on `ℝ≥0` with real values -/

section Semigroup

variable {g : ℝ≥0 → ℝ}

theorem half_add (t : ℝ≥0) : t / 2 + t / 2 = t := by
  apply NNReal.eq; push_cast; ring

theorem nsmul_map (g0 : g 0 = 1) (gadd : ∀ s t, g (s + t) = g s * g t) (t : ℝ≥0) :
    ∀ k : ℕ, g (k * t) = g t ^ k
  | 0 => by simp [g0]
  | k + 1 => by
    rw [Nat.cast_succ, add_mul, one_mul, gadd, nsmul_map g0 gadd t k, pow_succ]

theorem map_nonneg (gadd : ∀ s t, g (s + t) = g s * g t) (t : ℝ≥0) : 0 ≤ g t := by
  have h := gadd (t / 2) (t / 2)
  rw [half_add] at h
  rw [h]; exact mul_self_nonneg _

/-- A zero value of a continuous semigroup forces `g 0 = 0`. -/
theorem no_zero (hg : Continuous g) (g0 : g 0 = 1) (gadd : ∀ s t, g (s + t) = g s * g t)
    (t : ℝ≥0) (ht : g t = 0) : False := by
  have hz : ∀ n : ℕ, g ((1 / 2) ^ n * t) = 0 := by
    intro n
    induction n with
    | zero => simpa using ht
    | succ k ih =>
      have h := gadd ((1 / 2) ^ (k + 1) * t) ((1 / 2) ^ (k + 1) * t)
      have e : (1 / 2 : ℝ≥0) ^ (k + 1) * t + (1 / 2) ^ (k + 1) * t = (1 / 2) ^ k * t := by
        apply NNReal.eq; push_cast; ring
      rw [e, ih] at h
      exact mul_self_eq_zero.1 h.symm
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0) ^ n * t) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ≥0) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ≥0) < 1)).mul_const t
    simpa using this
  have h1 := (hg.tendsto 0).comp hlim
  rw [g0] at h1
  have h2 : Tendsto (fun n : ℕ => g ((1 / 2 : ℝ≥0) ^ n * t)) atTop (𝓝 0) := by
    simp only [hz]; exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique h1 h2)

theorem map_pos (hg : Continuous g) (g0 : g 0 = 1) (gadd : ∀ s t, g (s + t) = g s * g t)
    (t : ℝ≥0) : 0 < g t :=
  lt_of_le_of_ne (map_nonneg gadd t) (fun h => no_zero hg g0 gadd t h.symm)

/-- A continuous semigroup that equals `1` at some `a > 0` is identically `1`. -/
theorem eq_one (hg : Continuous g) (g0 : g 0 = 1) (gadd : ∀ s t, g (s + t) = g s * g t)
    {a : ℝ≥0} (ha : 0 < a) (h1 : g a = 1) (t : ℝ≥0) : g t = 1 := by
  have hroot : ∀ n : ℕ, 0 < n → g (a / n) = 1 := by
    intro n hn
    have hp : g (a / n) ^ n = 1 ^ n := by
      rw [← nsmul_map g0 gadd, one_pow, mul_div_cancel₀ _ (by exact_mod_cast hn.ne'), h1]
    exact (pow_left_inj₀ (map_nonneg gadd _) zero_le_one hn.ne').1 hp
  set G : ℝ → ℝ := fun x => g (Real.toNNReal (x * a)) with hG
  have hGc : Continuous G :=
    hg.comp (continuous_real_toNNReal.comp (continuous_id.mul continuous_const))
  have hGq : ∀ q : ℚ, G q = 1 := by
    intro q
    rcases le_or_gt q 0 with hq | hq
    · have : Real.toNNReal ((q : ℝ) * a) = 0 :=
        Real.toNNReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hq) a.2)
      simp [hG, this, g0]
    · have hnum : 0 ≤ q.num := Rat.num_nonneg.2 hq.le
      have e : Real.toNNReal ((q : ℝ) * a) = (q.num.toNat : ℝ≥0) * (a / q.den) := by
        apply NNReal.eq
        have hpos : (0 : ℝ) ≤ (q : ℝ) * a := mul_nonneg (Rat.cast_nonneg.2 hq.le) a.2
        rw [Real.coe_toNNReal _ hpos]
        have hn : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnum
        have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
        push_cast
        rw [hn, Rat.cast_def]
        field_simp
      simp only [hG, e]
      rw [nsmul_map g0 gadd, hroot _ q.den_pos, one_pow]
  have hall : G = fun _ => 1 :=
    Rat.denseRange_cast.equalizer hGc continuous_const (funext hGq)
  have e : Real.toNNReal ((t : ℝ) / a * a) = t := by
    rw [div_mul_cancel₀ _ (by exact_mod_cast ha.ne'), Real.toNNReal_coe]
  have := congrFun hall ((t : ℝ) / a)
  simp only [hG] at this
  rwa [e] at this

end Semigroup

/-! ## Calibrations of one spectral value -/

/-- **A negative spectral value has no calibration.** -/
theorem no_calibration_of_neg {lam : ℝ} (h : lam < 0) (c : Calibration ℝ lam) : False := by
  have := map_nonneg c.map_add c.step
  rw [c.at_step] at this
  linarith

/-- **The value `0` (complete one-step extinction) has no continuous calibration.** -/
theorem no_continuous_calibration_of_zero (c : Calibration ℝ 0) (hc : Continuous c.S) : False :=
  no_zero hc c.map_zero c.map_add c.step c.at_step

/-- Every value of a continuous calibration is positive. -/
theorem continuous_calibration_pos {lam : ℝ} (c : Calibration ℝ lam) (hc : Continuous c.S)
    (t : ℝ≥0) : 0 < c.S t :=
  map_pos hc c.map_zero c.map_add t

/-- The calibration `t ↦ λ ^ (t / a)`. -/
noncomputable def rpowCal {lam : ℝ} (hl : 0 < lam) (a : ℝ≥0) (ha : 0 < a) :
    Calibration ℝ lam where
  S t := lam ^ ((t : ℝ) / a)
  map_zero := by simp
  map_add s t := by rw [NNReal.coe_add, add_div, rpow_add hl]
  step := a
  step_pos := ha
  at_step := by rw [div_self (by exact_mod_cast ha.ne'), Real.rpow_one]

theorem rpowCal_continuous {lam : ℝ} (hl : 0 < lam) (a : ℝ≥0) (ha : 0 < a) :
    Continuous (rpowCal hl a ha).S :=
  (continuous_const_rpow hl.ne').comp (NNReal.continuous_coe.div_const _)

/-- **A positive spectral value has a continuous calibration at every step.** -/
theorem exists_calibration {lam : ℝ} (hl : 0 < lam) (a : ℝ≥0) (ha : 0 < a) :
    ∃ c : Calibration ℝ lam, Continuous c.S ∧ c.step = a :=
  ⟨rpowCal hl a ha, rpowCal_continuous hl a ha, rfl⟩

/-- **Uniqueness.** Two continuous calibrations of the same positive value with the same step are
equal. -/
theorem calibration_unique {lam : ℝ} (hl : 0 < lam) (c c' : Calibration ℝ lam)
    (hc : Continuous c.S) (hc' : Continuous c'.S) (hstep : c.step = c'.step) (t : ℝ≥0) :
    c.S t = c'.S t := by
  have pos' := continuous_calibration_pos c' hc'
  set R : ℝ≥0 → ℝ := fun t => c.S t / c'.S t with hR
  have hRc : Continuous R := hc.div hc' (fun t => (pos' t).ne')
  have R0 : R 0 = 1 := by simp [hR, c.map_zero, c'.map_zero]
  have Radd : ∀ s t, R (s + t) = R s * R t := by
    intro s t; simp only [hR, c.map_add, c'.map_add]; rw [mul_div_mul_comm]
  have R1 : R c.step = 1 := by
    simp only [hR]; rw [c.at_step, hstep, c'.at_step, div_self hl.ne']
  have := eq_one hRc R0 Radd c.step_pos R1 t
  simp only [hR] at this
  exact (div_eq_one_iff_eq (pos' t).ne').1 this

/-- The unique continuous calibration is `λ ^ (t / a)`. -/
theorem calibration_eq_rpow {lam : ℝ} (hl : 0 < lam) (c : Calibration ℝ lam)
    (hc : Continuous c.S) (t : ℝ≥0) : c.S t = lam ^ ((t : ℝ) / c.step) :=
  calibration_unique hl c (rpowCal hl c.step c.step_pos) hc
    (rpowCal_continuous hl _ _) rfl t

/-- Its generator is forced: `S t = exp (-(t * E))` with `E` the decay energy at the step. -/
theorem calibration_eq_exp {lam : ℝ} (hl : 0 < lam) (c : Calibration ℝ lam)
    (hc : Continuous c.S) (t : ℝ≥0) :
    c.S t = Real.exp (-((t : ℝ) * energy lam c.step)) := by
  rw [calibration_eq_rpow hl c hc, rpow_def_of_pos hl, energy]
  congr 1
  field_simp

/-! ## A diagonal transfer, mode by mode -/

section Diagonal

variable {k : ℕ} {lam : Fin k → ℝ}

/-- The calibration of one mode of a calibration of a diagonal transfer. -/
def mode (c : Calibration (Fin k → ℝ) lam) (i : Fin k) : Calibration ℝ (lam i) where
  S t := c.S t i
  map_zero := by simp [c.map_zero]
  map_add s t := by simp [c.map_add]
  step := c.step
  step_pos := c.step_pos
  at_step := by simp [c.at_step]

/-- **A diagonal transfer has a continuous calibration iff every spectral value is positive.** -/
theorem diag_exists_iff (a : ℝ≥0) (ha : 0 < a) :
    (∃ c : Calibration (Fin k → ℝ) lam, Continuous c.S) ↔ ∀ i, 0 < lam i := by
  constructor
  · rintro ⟨c, hc⟩ i
    have hci : Continuous (mode c i).S := (continuous_apply i).comp hc
    have := continuous_calibration_pos (mode c i) hci (mode c i).step
    rwa [(mode c i).at_step] at this
  · intro h
    refine ⟨{ S := fun t i => (rpowCal (h i) a ha).S t
              map_zero := by funext i; exact (rpowCal (h i) a ha).map_zero
              map_add := fun s t => by funext i; exact (rpowCal (h i) a ha).map_add s t
              step := a
              step_pos := ha
              at_step := by funext i; exact (rpowCal (h i) a ha).at_step }, ?_⟩
    exact continuous_pi fun i => rpowCal_continuous (h i) a ha

/-- **Uniqueness for a diagonal transfer** given the step. -/
theorem diag_unique (h : ∀ i, 0 < lam i) (c c' : Calibration (Fin k → ℝ) lam)
    (hc : Continuous c.S) (hc' : Continuous c'.S) (hstep : c.step = c'.step) :
    c.S = c'.S := by
  funext t i
  exact calibration_unique (h i) (mode c i) (mode c' i) ((continuous_apply i).comp hc)
    ((continuous_apply i).comp hc') hstep t

end Diagonal

end ToE.TimeGenerator
