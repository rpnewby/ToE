import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimal chiral anomaly-free matter in the Λ² / F* family (premise C2)

Matter of SU(N), N ≥ 3, made of `a` copies of Λ²F and `b` copies of F*.
Cubic anomaly coefficients: A(Λ²) = N − 4 (`AnomalyForcesFive.lam2_identity`), A(F*) = −1.
Anomaly freedom: a(N − 4) = b. Twice the dimension: a·N(N − 1) + 2bN.
Chirality excludes N = 4, where Λ²ℂ⁴ is a real representation and the anomaly-free content
a·Λ² is vector-like. (For N = 3, Λ²ℂ³ ≅ F* and anomaly freedom has no solution with a ≥ 1.)

`minimal_family`: with a ≥ 1, the smallest anomaly-free chiral content has dimension 15, reached
only at N = 5, a = b = 1: one Λ²F and one F*. So the single-copy premise of `dim_forced` follows
from minimality within this family. Inputs, stated: matter is built from Λ²F and F*; minimality
(the same principle the programme uses for the family count); chirality.
-/

namespace ToE.MatterContent

theorem anomaly_free_forces (N a b : ℕ) (hN : 3 ≤ N) (ha : 1 ≤ a)
    (hA : (a : ℤ) * ((N : ℤ) - 4) - b = 0) : 4 ≤ N ∧ (b : ℤ) = a * ((N : ℤ) - 4) := by
  refine ⟨?_, by linarith⟩
  by_contra h
  have hN3 : N = 3 := by omega
  subst hN3
  have : (b : ℤ) = -(a : ℤ) := by push_cast at hA; linarith
  have hb : (0 : ℤ) ≤ b := by positivity
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  linarith

/-- Twice the dimension of a·Λ²F ⊕ b·F*. -/
def twiceDim (N a b : ℕ) : ℤ := (a : ℤ) * N * ((N : ℤ) - 1) + 2 * b * N

theorem minimal_family (N a b : ℕ) (hN : 3 ≤ N) (hN4 : N ≠ 4) (ha : 1 ≤ a)
    (hA : (a : ℤ) * ((N : ℤ) - 4) - b = 0) :
    30 ≤ twiceDim N a b ∧ (twiceDim N a b = 30 ↔ N = 5 ∧ a = 1 ∧ b = 1) := by
  obtain ⟨h4, hb⟩ := anomaly_free_forces N a b hN ha hA
  have h5 : 5 ≤ N := by omega
  have hN5 : (5 : ℤ) ≤ N := by exact_mod_cast h5
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
  -- 2D = a·N(N−1) + 2a(N−4)N = a·N(3N − 9) = 3aN(N − 3)
  have hD : twiceDim N a b = 3 * (a : ℤ) * N * ((N : ℤ) - 3) := by
    unfold twiceDim; rw [hb]; ring
  rw [hD]
  have key : (30 : ℤ) ≤ 3 * (a : ℤ) * N * ((N : ℤ) - 3) := by nlinarith
  refine ⟨key, ⟨fun h => ?_, fun ⟨e1, e2, e3⟩ => by subst e1; subst e2; norm_num⟩⟩
  have hN' : (N : ℤ) = 5 := by
    by_contra hne
    have : (6 : ℤ) ≤ N := by omega
    nlinarith
  have ha' : (a : ℤ) = 1 := by
    rw [hN'] at h; linarith
  have hb' : (b : ℤ) = 1 := by rw [hb, ha', hN']; norm_num
  exact ⟨by exact_mod_cast hN', by exact_mod_cast ha', by exact_mod_cast hb'⟩

end ToE.MatterContent
