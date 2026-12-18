import TimeGenerator

/-!
# The three WOP850 exports (NA-W1, protocol v2)

GRA #165 asks for an attempt at each of three exports for the WOP850 transfer `T̂`, on one
state family, with a no-go or an exact missing-interface packet for each export that fails.
The protocol is `docs/NA_W1_EXPORTS_PROTOCOL.md` in rpnewby/GRA (v2, committed before this
file). The state family is the WOP850-typed transfer (`WOP850Transfer.Typing T Ω (27/35)`).
The results below use only its record sequence (E1) and, for E2, its spectral values in an
eigenbasis.

## E1. Proper-time ruler

* `NativeStep T F a`: step `a` is read natively. Some calibration of `T` with step `a` has
  native records satisfying the predicate `F`.
* `nativeStep_move`: if a native predicate holds at one step, it holds at every positive step.
* `no_unique_native_step`: **no native predicate selects exactly one positive step.** O17's
  certificate needs exactly one positive solution, so it cannot be met from the records.
* `projective_section_zero`: O17's descent argument. A weight-one quantity that also descends to
  the scale quotient is zero.

Classification: no-go. The proper-time ruler is not derivable from the state family. The
missing datum is a scale-bearing input that is not a function of the native records.

## E2. Hamiltonian with a positivity domain (diagonal form)

For a transfer that is diagonal in an eigenbasis with spectral values `λ i`:
* `TimeGenerator.diag_exists_iff`: a continuous calibration exists iff every `λ i > 0`. A zero
  spectral value (one-step extinction) blocks the generator.
* `gen`, `gen_exp`: given one, `S t i = exp (-(t * H i))`, with `H i = -log (λ i) / a`.
* `gen_unique`: `H` is unique given the step.
* `gen_vacuum`, `gen_nonneg`, `gen_floor`: the positivity domain. `H = 0` on the vacuum,
  `H ≥ 0` on every mode with `λ ≤ 1`, and `H ≥ log (35/27) / a` on every mode with
  `0 < λ ≤ 27/35`.
* `gen_step_invariant`: only `a * H = -log λ` is fixed. `H` scales as `1 / a`, so it inherits
  E1's undetermined step.

Classification: conditional construction. Given a step `a` (E1) and injectivity of `T̂` (not
supplied: WOP850 allows spectral value 0), a unique positive generator exists with the WOP850
floor. Nothing here identifies any mode as a rest energy. That needs a translation action
commuting with `T̂` and a rest-frame sector, which the state family does not contain. The
general, infinite-dimensional statement needs the spectral theorem and is not attempted.

## E3. Unit map

* `natural_map_form`: a map `f` from the target unit `A` to the step that transforms with weight
  `w` under the rank-one unit gauge is `f A = f 1 * A ^ w`.
* `natural_map_exists`: for every constant `κ`, `A ↦ κ * A ^ w` is such a map.
* `natural_map_eq_iff`: two such maps agree iff they agree at `A = 1`.
* `energy_in_unit`: with `w = -1` and `a = κ / A`, the energy in units of `A` is
  `-log λ / κ`. Every prediction in units of `A_QCD` carries the free constant `κ`.

Classification: no-go. The gauge determines the map up to one constant `κ` and the weight
`w`. `κ` is not a function of the native records (E1), and `w` is the physical dimension of
`A_QCD`, which no admitted record files.

No physical identification is made here. Nothing in this file closes the WOP850 obstruction.
-/

namespace ToE.WOP850Exports

open Real NNReal ToE.TimeRuler ToE.TimeGenerator

/-! ## E1. Proper-time ruler -/

section E1

variable {M : Type*} [Monoid M] {T : M}

/-- Step `a` is read natively. Some calibration with step `a` has native records satisfying
`F`. -/
def NativeStep (T : M) (F : (ℕ → M) → Prop) (a : ℝ≥0) : Prop :=
  ∃ c : Calibration M T, c.step = a ∧ F (fun n : ℕ => c.S ((n : ℝ≥0) * c.step))

/-- **A native predicate that holds at one step holds at every positive step.** -/
theorem nativeStep_move {F : (ℕ → M) → Prop} {a : ℝ≥0} (h : NativeStep T F a) {b : ℝ≥0}
    (hb : 0 < b) : NativeStep T F b := by
  obtain ⟨c, -, hF⟩ := h
  obtain ⟨c', hc'⟩ := c.step_arbitrary b hb
  refine ⟨c', hc', ?_⟩
  have e : (fun n : ℕ => c'.S ((n : ℝ≥0) * c'.step)) = fun n : ℕ => c.S ((n : ℝ≥0) * c.step) :=
    funext fun n => (records_agree c c' n).symm
  rw [e]
  exact hF

/-- **No native predicate selects exactly one positive step.** -/
theorem no_unique_native_step (F : (ℕ → M) → Prop) :
    ¬ ∃! a : ℝ≥0, 0 < a ∧ NativeStep T F a := by
  rintro ⟨a, ⟨ha, h⟩, huniq⟩
  have h2a : (0 : ℝ≥0) < 2 * a := mul_pos two_pos ha
  have e : 2 * a = a := huniq (2 * a) ⟨h2a, nativeStep_move h h2a⟩
  have e' : ((2 * a : ℝ≥0) : ℝ) = (a : ℝ) := congrArg _ e
  push_cast at e'
  have ha' : (0 : ℝ) < a := ha
  linarith

/-- **O17's descent argument.** A quantity of weight one under rescaling that also descends to
the scale quotient (is invariant under rescaling) is zero. -/
theorem projective_section_zero {X : Type*} (act : ℝ → X → X) (U : X → ℝ)
    (descends : ∀ c : ℝ, 0 < c → ∀ x, U (act c x) = U x)
    (weight_one : ∀ c : ℝ, 0 < c → ∀ x, U (act c x) = c * U x) (x : X) : U x = 0 := by
  have h := descends 2 two_pos x
  rw [weight_one 2 two_pos x] at h
  linarith

end E1

/-! ## E2. Generator with a positivity domain (diagonal form) -/

section E2

variable {k : ℕ} {lam : Fin k → ℝ}

/-- The generator read off a calibration, mode by mode: `H i = -log (λ i) / a`. -/
noncomputable def gen (c : Calibration (Fin k → ℝ) lam) (i : Fin k) : ℝ :=
  energy (lam i) c.step

/-- **A continuous calibration is `exp (-t H)`.** -/
theorem gen_exp (h : ∀ i, 0 < lam i) (c : Calibration (Fin k → ℝ) lam) (hc : Continuous c.S)
    (t : ℝ≥0) (i : Fin k) : c.S t i = exp (-((t : ℝ) * gen c i)) :=
  calibration_eq_exp (h i) (mode c i) ((continuous_apply i).comp hc) t

/-- **The generator is unique given the step.** -/
theorem gen_unique (c c' : Calibration (Fin k → ℝ) lam) (hstep : c.step = c'.step) :
    gen c = gen c' := by
  funext i
  simp [gen, hstep]

/-- The vacuum mode (`λ = 1`) has generator `0`. -/
theorem gen_vacuum (c : Calibration (Fin k → ℝ) lam) {i : Fin k} (hi : lam i = 1) :
    gen c i = 0 := by
  simp [gen, energy, hi]

/-- **Positivity.** Every mode with `0 < λ ≤ 1` has `H ≥ 0`. -/
theorem gen_nonneg (c : Calibration (Fin k → ℝ) lam) {i : Fin k} (hl : 0 < lam i)
    (hle : lam i ≤ 1) : 0 ≤ gen c i :=
  div_nonneg (neg_nonneg.2 (log_nonpos hl.le hle)) c.step.2

/-- **The WOP850 floor on the generator.** Every mode with `0 < λ ≤ 27/35` has
`H ≥ log (35/27) / a`. -/
theorem gen_floor (c : Calibration (Fin k → ℝ) lam) {i : Fin k} (hl : 0 < lam i)
    (hle : lam i ≤ 27 / 35) : log (35 / 27) / (c.step : ℝ) ≤ gen c i := by
  have ha : (0 : ℝ) < c.step := c.step_pos
  rw [div_le_iff₀' ha]
  exact (wop850_floor hl hle ha).1

/-- **Only `a * H` is fixed.** It equals `-log λ` at every step. -/
theorem gen_step_invariant (c : Calibration (Fin k → ℝ) lam) (i : Fin k) :
    (c.step : ℝ) * gen c i = -log (lam i) :=
  step_energy_invariant c.step_pos

end E2

/-! ## E3. Unit map -/

section E3

/-- **A map of weight `w` under the rank-one unit gauge is `f A = f 1 * A ^ w`.** -/
theorem natural_map_form {w : ℝ} {f : ℝ → ℝ}
    (hf : ∀ l : ℝ, 0 < l → ∀ A : ℝ, 0 < A → f (l * A) = l ^ w * f A) {A : ℝ} (hA : 0 < A) :
    f A = f 1 * A ^ w := by
  have h := hf A hA 1 one_pos
  rw [mul_one] at h
  rw [h, mul_comm]

/-- **Every constant gives such a map.** -/
theorem natural_map_exists (w κ : ℝ) :
    ∀ l : ℝ, 0 < l → ∀ A : ℝ, 0 < A → κ * (l * A) ^ w = l ^ w * (κ * A ^ w) := by
  intro l hl A hA
  rw [mul_rpow hl.le hA.le]
  ring

/-- **Two such maps agree iff they agree at `A = 1`.** -/
theorem natural_map_eq_iff {w : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ l : ℝ, 0 < l → ∀ A : ℝ, 0 < A → f (l * A) = l ^ w * f A)
    (hg : ∀ l : ℝ, 0 < l → ∀ A : ℝ, 0 < A → g (l * A) = l ^ w * g A) :
    (∀ A : ℝ, 0 < A → f A = g A) ↔ f 1 = g 1 := by
  refine ⟨fun h => h 1 one_pos, fun h A hA => ?_⟩
  rw [natural_map_form hf hA, natural_map_form hg hA, h]

/-- **Energy in units of the target unit.** With step `a = κ / A`, `E / A = -log λ / κ`. -/
theorem energy_in_unit {lam κ A : ℝ} (hκ : 0 < κ) (hA : 0 < A) :
    energy lam (κ / A) / A = -log lam / κ := by
  rw [energy]
  field_simp

end E3

end ToE.WOP850Exports
