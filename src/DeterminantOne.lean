import FamilyCharges
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Anomaly freedom forces determinant one (premise of C1, Lie-algebra level)

A U(1) acting on F = ℂ⁵ by diagonal charges y = (y₀, …, y₄) acts on Λ²F with charges yᵢ + yⱼ
and on F* with −yᵢ. By `FamilyCharges.cubic_identity` its cubic anomaly on Λ²F ⊕ F* is
3 (Σ yᵢ²)(Σ yᵢ), and its gravitational anomaly is 3 Σ yᵢ.

* `u1_anomaly_free_iff`: a non-zero rational charge vector (equivalently a closed U(1), up to
  scale) is free of the U(1)³ anomaly on
  Λ²F ⊕ F* exactly when it is traceless. Traceless generators are those of determinant-one
  transformations, so anomaly freedom of the matter content forces the determinant-one
  condition on every U(1) (the overall phase of U(5), with anomaly 75 in units of its charge,
  is excluded).
* `block_u1_direction`: for a U(1) respecting the 3 + 2 split, y = (α, α, α, β, β), anomaly
  freedom holds exactly when 3α + 2β = 0, which `det_compat_primitive` turns into ±(−2, 3).
* `overall_phase_anomalous`: the overall phase y = (1, 1, 1, 1, 1) has cubic anomaly 75.
* `overall_phase_mixed_anomalous`: its mixed U(1)·SU(5)² anomaly is T(10)·2 + T(5̄)·(−1) = 5/2,
  with the cited Dynkin indices T(5̄) = ½, T(10) = 3/2. Unlike the cubic and gravitational
  anomalies, added singlets cannot cancel it, so this is the robust exclusion.
Every U(1) inside U(5) is conjugate into the diagonal torus and tr X³ is conjugation-invariant,
so restricting to diagonal charges loses nothing; that step is cited, not formalised.
Input: matter is exactly Λ²F ⊕ F* with F* the plain dual (premise C2): no det-twisted
representation and, for the cubic statement, no extra charged singlets. This settles the determinant-one premise at the level of
Lie algebras; the global Z₆ form additionally uses that matter is built from F.
-/

namespace ToE.DeterminantOne

open ToE.FamilyCharges

def cubicU1 (y0 y1 y2 y3 y4 : ℚ) : ℚ :=
  pairSum (fun x => x ^ 3) y0 y1 y2 y3 y4 + ((-y0) ^ 3 + (-y1) ^ 3 + (-y2) ^ 3 + (-y3) ^ 3 +
    (-y4) ^ 3)

theorem cubicU1_eq (y0 y1 y2 y3 y4 : ℚ) :
    cubicU1 y0 y1 y2 y3 y4 =
      3 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) * (y0 + y1 + y2 + y3 + y4) := by
  have := cubic_identity y0 y1 y2 y3 y4
  unfold cubicU1
  linear_combination this

theorem u1_anomaly_free_iff (y0 y1 y2 y3 y4 : ℚ)
    (hne : ¬ (y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧ y4 = 0)) :
    cubicU1 y0 y1 y2 y3 y4 = 0 ↔ y0 + y1 + y2 + y3 + y4 = 0 := by
  rw [cubicU1_eq]
  have hpos : 0 < y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 := by
    by_contra h
    push_neg at h
    apply hne
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg y0, sq_nonneg y1, sq_nonneg y2,
      sq_nonneg y3, sq_nonneg y4]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · nlinarith
    · exact h
  · intro h; rw [h, mul_zero]

theorem block_u1_direction (α β : ℚ) (hne : ¬ (α = 0 ∧ β = 0)) :
    cubicU1 α α α β β = 0 ↔ 3 * α + 2 * β = 0 := by
  rw [u1_anomaly_free_iff α α α β β (fun ⟨h0, _, _, h3, _⟩ => hne ⟨h0, h3⟩)]
  constructor <;> intro h <;> linarith

theorem overall_phase_anomalous : cubicU1 1 1 1 1 1 = 75 := by
  rw [cubicU1_eq]; norm_num

/-- The same statement over ℝ, so that it applies to the (possibly irrational) eigenvalues of
an arbitrary Hermitian generator. -/
theorem u1_anomaly_free_iff_real (y0 y1 y2 y3 y4 : ℝ)
    (hne : ¬ (y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0 ∧ y4 = 0)) :
    pairSum (fun x => x ^ 3) y0 y1 y2 y3 y4 + ((-y0) ^ 3 + (-y1) ^ 3 + (-y2) ^ 3 + (-y3) ^ 3 +
      (-y4) ^ 3) = 0 ↔ y0 + y1 + y2 + y3 + y4 = 0 := by
  have hc := cubic_identity y0 y1 y2 y3 y4
  have e : pairSum (fun x => x ^ 3) y0 y1 y2 y3 y4 + ((-y0) ^ 3 + (-y1) ^ 3 + (-y2) ^ 3 +
      (-y3) ^ 3 + (-y4) ^ 3) =
      3 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) * (y0 + y1 + y2 + y3 + y4) := by
    linear_combination hc
  rw [e]
  have hpos : 0 < y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 := by
    by_contra h
    push_neg at h
    apply hne
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg y0, sq_nonneg y1, sq_nonneg y2,
      sq_nonneg y3, sq_nonneg y4]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · nlinarith
    · exact h
  · intro h; rw [h, mul_zero]

theorem overall_phase_mixed_anomalous : (3/2 : ℚ) * 2 + (1/2) * (-1) = 5/2 := by norm_num

/-- A diagonal phase transformation with traceless charges has determinant one. -/
theorem det_diag_phase (θ : ℝ) (y0 y1 y2 y3 y4 : ℝ) (h : y0 + y1 + y2 + y3 + y4 = 0) :
    Complex.exp (θ * y0 * Complex.I) * Complex.exp (θ * y1 * Complex.I) *
      Complex.exp (θ * y2 * Complex.I) * Complex.exp (θ * y3 * Complex.I) *
      Complex.exp (θ * y4 * Complex.I) = 1 := by
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  have : (θ : ℂ) * y0 * Complex.I + θ * y1 * Complex.I + θ * y2 * Complex.I +
      θ * y3 * Complex.I + θ * y4 * Complex.I = θ * ((y0 + y1 + y2 + y3 + y4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, h]; simp

end ToE.DeterminantOne
