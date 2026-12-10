import AnomalyForcesFive
import Mathlib.Tactic.LinearCombination

/-!
# Matter from exterior powers: chirality, anomaly freedom and minimality select Λ²F ⊕ F*

Matter is taken to be built from the exterior powers ΛᵏF of the carrier (the subsets of roles,
T-B), with multiplicities. For SU(N) a diagonal traceless generator y has weights on ΛᵏF the
sums of y over k-subsets. The conjugate of ΛᵏF is Λᴺ⁻ᵏF (cited), so a content is self-conjugate,
i.e. vector-like and not chiral, exactly when nₖ = n_{N−k} for all k.

* `su5_coefficients`: on ℂ⁵, for traceless y, the cube sums over Λ¹, Λ², Λ³, Λ⁴ are
  (1, 1, −1, −1) · Σ yᵢ³.
* `su5_minimal_chiral`: among contents n₁Λ¹ ⊕ n₂Λ² ⊕ n₃Λ³ ⊕ n₄Λ⁴ that are anomaly-free
  (n₁ + n₂ = n₃ + n₄) and chiral (not n₁ = n₄ ∧ n₂ = n₃), the dimension is at least 15, with
  equality exactly for Λ²F ⊕ Λ⁴F (= Λ²F ⊕ F*) and its conjugate Λ¹F ⊕ Λ³F.
* N = 3 and N = 4: `su3_lambda2` gives the coefficients (1, −1) for (Λ¹, Λ²) of SU(3), and
  `su4_lambda2`, `su4_lambda3` give (1, 0, −1) for (Λ¹, Λ², Λ³) of SU(4). So anomaly freedom
  forces n₁ = n₂ (N = 3) or n₁ = n₃ (N = 4); since Λ²ℂ³ ≅ (ℂ³)* and Λ²ℂ⁴ is real, every
  anomaly-free content is then self-conjugate and no chiral matter exists. That last step uses
  the cited conjugation rules and is not formalised.
Encoding: anomaly freedom of a content is entered as n₁ + n₂ = n₃ + n₄. That uses
`su5_cubic_witness` (a traceless y with Σ y³ ≠ 0) and the cited fact that the SU(5) d-symbol is
determined by Σ y³ on the Cartan.
Inputs: matter is built from exterior powers of F; chirality; minimality. For N ≥ 6 the
least chiral anomaly-free content is larger (27 at N = 6); `ExteriorBound.exterior_bound`
proves it is at least 16.
-/

namespace ToE.ExteriorMatter

section SU5
variable (y0 y1 y2 y3 y4 : ℚ) (h : y0 + y1 + y2 + y3 + y4 = 0)
include h

theorem su5_lambda3 :
    (y0+y1+y2)^3 + (y0+y1+y3)^3 + (y0+y1+y4)^3 + (y0+y2+y3)^3 + (y0+y2+y4)^3 +
    (y0+y3+y4)^3 + (y1+y2+y3)^3 + (y1+y2+y4)^3 + (y1+y3+y4)^3 + (y2+y3+y4)^3 =
      -(y0^3 + y1^3 + y2^3 + y3^3 + y4^3) := by
  linear_combination (7*y0^2 + 2*y0*y1 + 2*y0*y2 + 2*y0*y3 + 2*y0*y4 + 7*y1^2 + 2*y1*y2 +
    2*y1*y3 + 2*y1*y4 + 7*y2^2 + 2*y2*y3 + 2*y2*y4 + 7*y3^2 + 2*y3*y4 + 7*y4^2) * h

theorem su5_lambda4 :
    (y1+y2+y3+y4)^3 + (y0+y2+y3+y4)^3 + (y0+y1+y3+y4)^3 + (y0+y1+y2+y4)^3 +
    (y0+y1+y2+y3)^3 = -(y0^3 + y1^3 + y2^3 + y3^3 + y4^3) := by
  linear_combination (5*y0^2 + 4*y0*y1 + 4*y0*y2 + 4*y0*y3 + 4*y0*y4 + 5*y1^2 + 4*y1*y2 +
    4*y1*y3 + 4*y1*y4 + 5*y2^2 + 4*y2*y3 + 4*y2*y4 + 5*y3^2 + 4*y3*y4 + 5*y4^2) * h

theorem su5_lambda2 :
    (y0+y1)^3 + (y0+y2)^3 + (y0+y3)^3 + (y0+y4)^3 + (y1+y2)^3 + (y1+y3)^3 + (y1+y4)^3 +
    (y2+y3)^3 + (y2+y4)^3 + (y3+y4)^3 = y0^3 + y1^3 + y2^3 + y3^3 + y4^3 := by
  linear_combination (3*y0^2 + 3*y1^2 + 3*y2^2 + 3*y3^2 + 3*y4^2) * h

end SU5

theorem su5_cubic_witness :
    (2:ℚ) + (-1) + (-1) + 0 + 0 = 0 ∧ (2:ℚ)^3 + (-1)^3 + (-1)^3 + 0^3 + 0^3 ≠ 0 := by norm_num

/-- Anomaly-free, chiral exterior contents of SU(5) have dimension at least 15, with equality
only for Λ² ⊕ Λ⁴ and Λ¹ ⊕ Λ³. -/
theorem su5_minimal_chiral (n1 n2 n3 n4 : ℕ) (hA : n1 + n2 = n3 + n4)
    (hc : ¬ (n1 = n4 ∧ n2 = n3)) :
    15 ≤ 5 * n1 + 10 * n2 + 10 * n3 + 5 * n4 ∧
    (5 * n1 + 10 * n2 + 10 * n3 + 5 * n4 = 15 ↔
      (n1 = 0 ∧ n2 = 1 ∧ n3 = 0 ∧ n4 = 1) ∨ (n1 = 1 ∧ n2 = 0 ∧ n3 = 1 ∧ n4 = 0)) := by
  omega

/-- SU(3): Λ² (weights −yₖ) has coefficient −1. -/
theorem su3_lambda2 (y0 y1 y2 : ℚ) (h : y0 + y1 + y2 = 0) :
    (y0+y1)^3 + (y0+y2)^3 + (y1+y2)^3 = -(y0^3 + y1^3 + y2^3) := by
  have e0 : y0 + y1 = -y2 := by linarith
  have e1 : y0 + y2 = -y1 := by linarith
  have e2 : y1 + y2 = -y0 := by linarith
  rw [e0, e1, e2]; ring

/-- SU(4): Λ² has coefficient 0. -/
theorem su4_lambda2 (y0 y1 y2 y3 : ℚ) (h : y0 + y1 + y2 + y3 = 0) :
    (y0+y1)^3 + (y0+y2)^3 + (y0+y3)^3 + (y1+y2)^3 + (y1+y3)^3 + (y2+y3)^3 = 0 := by
  have := ToE.AnomalyForcesFive.lam2_identity 4 ![y0, y1, y2, y3]
  simp [ToE.AnomalyForcesFive.lam2Cube, Fin.sum_univ_succ] at this
  linear_combination this + (3 * (y0^2 + y1^2 + y2^2 + y3^2)) * h

theorem su4_lambda3 (y0 y1 y2 y3 : ℚ) (h : y0 + y1 + y2 + y3 = 0) :
    (y1+y2+y3)^3 + (y0+y2+y3)^3 + (y0+y1+y3)^3 + (y0+y1+y2)^3 = -(y0^3 + y1^3 + y2^3 + y3^3) := by
  have e0 : y1 + y2 + y3 = -y0 := by linarith
  have e1 : y0 + y2 + y3 = -y1 := by linarith
  have e2 : y0 + y1 + y3 = -y2 := by linarith
  have e3 : y0 + y1 + y2 = -y3 := by linarith
  rw [e0, e1, e2, e3]; ring

end ToE.ExteriorMatter
