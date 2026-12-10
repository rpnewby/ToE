import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# Family count, coupling dimension, running and local tomography (C6, C8, C10, C11)

* `km_count`: an N × N unitary has N² real parameters; rephasing 2N quark fields removes
  2N − 1; N(N − 1)/2 are angles; the remainder is (N − 1)(N − 2)/2 phases (Kobayashi–Maskawa
  counting, stated as the parameter identity).
* `minimal_cp_family`: N = 3 is the least N with a physical CP phase.
* `asymptotic_freedom`: with two colour-triplet Dirac quarks per family and no other coloured
  matter, the one-loop QCD coefficient b₃ = 11 − 4N/3 is positive exactly for N ≤ 8.
* `coupling_dimensionless`: the mass dimension of a gauge coupling, (4 − D)/2, vanishes
  exactly at D = 4.
* `sm_running_refuted`: with the Standard Model one-loop coefficients (41/10, −19/6, −7), the
  unification test B = (b₂ − b₃)/(b₁ − b₂) is 115/218 ≈ 0.53, against the empirical ≈ 0.72; 5/7 is the minimal supersymmetric value.
* `local_tomography_selects_complex`: real, complex and quaternionic state spaces of dimension
  d have d(d+1)/2, d², d(2d − 1) parameters; only the complex count is multiplicative,
  K(mn) = K(m)K(n), which is the parameter form of local tomography. This selects complex
  among the three Hermitian-matrix theories only; classical probability, K(d) = d, also passes.
The physics behind each formula (rephasing, the β-function coefficient, the field-theory
dimension count, the Standard Model β-coefficients, the state-space dimensions) is standard and
stated, not formalised.
-/

namespace ToE.FamilyCount

theorem km_count (N : ℚ) :
    N ^ 2 - (2 * N - 1) - N * (N - 1) / 2 = (N - 1) * (N - 2) / 2 := by ring

def cpPhases (N : ℕ) : ℕ := (N - 1) * (N - 2) / 2

theorem minimal_cp_family : cpPhases 1 = 0 ∧ cpPhases 2 = 0 ∧ cpPhases 3 = 1 ∧
    ∀ N, 1 ≤ cpPhases N → 3 ≤ N := by
  refine ⟨by decide, by decide, by decide, fun N h => ?_⟩
  by_contra hN
  interval_cases N <;> simp [cpPhases] at h

theorem asymptotic_freedom (N : ℕ) : (0 : ℚ) < 11 - 4 * N / 3 ↔ N ≤ 8 := by
  constructor
  · intro h
    by_contra hN
    have : (9 : ℚ) ≤ N := by exact_mod_cast (by omega : 9 ≤ N)
    linarith
  · intro h
    have : (N : ℚ) ≤ 8 := by exact_mod_cast h
    linarith

theorem coupling_dimensionless (D : ℚ) : (4 - D) / 2 = 0 ↔ D = 4 := by
  constructor <;> intro h <;> linarith

theorem sm_running_refuted :
    ((-19/6 : ℚ) - (-7)) / ((41/10 : ℚ) - (-19/6)) = 115 / 218 ∧ (115 / 218 : ℚ) ≠ 5 / 7 := by
  norm_num

def kReal (d : ℕ) : ℕ := d * (d + 1) / 2
def kComplex (d : ℕ) : ℕ := d * d
def kQuat (d : ℕ) : ℕ := d * (2 * d - 1)

theorem local_tomography_selects_complex :
    (∀ m n, kComplex (m * n) = kComplex m * kComplex n) ∧
    kReal (2 * 2) ≠ kReal 2 * kReal 2 ∧ kQuat (2 * 2) ≠ kQuat 2 * kQuat 2 := by
  refine ⟨fun m n => by simp [kComplex]; ring, by decide, by decide⟩

end ToE.FamilyCount
