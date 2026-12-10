import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# One family on Λ²F ⊕ F*: charges, anomalies, 3/8 and the Higgs charge (C2 to C5)

F = ℂ⁵ with a diagonal U(1) charge y = (y₀, …, y₄). The charges of Λ²F are the ten sums
yᵢ + yⱼ (i < j); those of F* are −yᵢ.

* `cubic_anomaly_free`, `linear_anomaly_free`: for every traceless y, the U(1)³ and
  gravitational anomaly sums over Λ²F ⊕ F* vanish. The identity behind it:
  Σ_{i<j} (yᵢ + yⱼ)³ − Σ yᵢ³ = 3 (Σ yᵢ²)(Σ yᵢ).
* `split_charges`: with y = (−2, −2, −2, 3, 3) the fifteen states carry exactly the charges
  −4 (×3), 1 (×6), 6 (×1), 2 (×3), −3 (×2): the one-family inventory (ū, Q, ē, d̄, L).
* `weak_angle_three_eighths`: with T₃ = diag(0,0,0,½,−½) and Y = diag(−⅓,−⅓,−⅓,½,½),
  Q = T₃ + Y, the single unweighted trace gives tr T₃² / tr Q² = 3/8 on F.
* `higgs_charge_forced`: with the family charges fixed, the three renormalisable Yukawa
  couplings Q ū h, Q d̄ h̄, L ē h̄ are neutral exactly when h = 3, the charge of the support block.
-/

namespace ToE.FamilyCharges

/-- Sum over the ten unordered pairs of a function of yᵢ + yⱼ. -/
def pairSum {R : Type*} [CommRing R] (f : R → R) (y0 y1 y2 y3 y4 : R) : R :=
  f (y0 + y1) + f (y0 + y2) + f (y0 + y3) + f (y0 + y4) + f (y1 + y2) +
  f (y1 + y3) + f (y1 + y4) + f (y2 + y3) + f (y2 + y4) + f (y3 + y4)

theorem cubic_identity {R : Type*} [CommRing R] (y0 y1 y2 y3 y4 : R) :
    pairSum (fun x => x ^ 3) y0 y1 y2 y3 y4 - (y0 ^ 3 + y1 ^ 3 + y2 ^ 3 + y3 ^ 3 + y4 ^ 3) =
      3 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) * (y0 + y1 + y2 + y3 + y4) := by
  unfold pairSum; ring

/-- U(1)³ anomaly of Λ²F ⊕ F* vanishes for every traceless charge. -/
theorem cubic_anomaly_free {R : Type*} [CommRing R] (y0 y1 y2 y3 y4 : R)
    (h : y0 + y1 + y2 + y3 + y4 = 0) :
    pairSum (fun x => x ^ 3) y0 y1 y2 y3 y4 + ((-y0) ^ 3 + (-y1) ^ 3 + (-y2) ^ 3 + (-y3) ^ 3 +
      (-y4) ^ 3) = 0 := by
  have := cubic_identity y0 y1 y2 y3 y4
  rw [h, mul_zero] at this
  linear_combination this

/-- Gravitational (linear) anomaly of Λ²F ⊕ F* vanishes for every traceless charge. -/
theorem linear_anomaly_free {R : Type*} [CommRing R] (y0 y1 y2 y3 y4 : R)
    (h : y0 + y1 + y2 + y3 + y4 = 0) :
    pairSum id y0 y1 y2 y3 y4 + (-y0 + -y1 + -y2 + -y3 + -y4) = 0 := by
  unfold pairSum; simp only [id]; linear_combination 3 * h

/-- The 3 + 2 split with charges (−2, 3) gives exactly the one-family inventory. -/
theorem split_charges :
    let y : List ℤ := [-2, -2, -2, 3, 3]
    let lam2 : List ℤ := [y[0]! + y[1]!, y[0]! + y[2]!, y[1]! + y[2]!,
      y[0]! + y[3]!, y[0]! + y[4]!, y[1]! + y[3]!, y[1]! + y[4]!, y[2]! + y[3]!, y[2]! + y[4]!,
      y[3]! + y[4]!]
    let dual : List ℤ := y.map (fun c => -c)
    lam2 = [-4, -4, -4, 1, 1, 1, 1, 1, 1, 6] ∧ dual = [2, 2, 2, -3, -3] := by
  decide

/-- Weak angle from the single unweighted trace over F. -/
theorem weak_angle_three_eighths :
    let t3 : List ℚ := [0, 0, 0, 1/2, -1/2]
    let yy : List ℚ := [-1/3, -1/3, -1/3, 1/2, 1/2]
    let q : List ℚ := List.zipWith (· + ·) t3 yy
    (t3.map (· ^ 2)).sum / (q.map (· ^ 2)).sum = 3 / 8 := by
  norm_num

/-- With Q = 1, ū = −4, d̄ = 2, L = −3, ē = 6, the Yukawa couplings Q ū h, Q d̄ h̄ and L ē h̄
are neutral exactly when h = 3. -/
theorem higgs_charge_forced (h : ℤ) :
    (1 + -4 + h = 0 ∧ 1 + 2 - h = 0 ∧ -3 + 6 - h = 0) ↔ h = 3 := by
  omega

end ToE.FamilyCharges
