import Mathlib.Algebra.Group.Basic

/-! Exchange sign lemma (8 Dec 2026). If two involutions commute up to a central element c,
then c * c = 1. Over a field this leaves c = 1 (commuting) or c = -1 (anticommuting). -/
namespace GM.CanonLinkage

theorem exchange_sign {G : Type*} [Group G] (X Y c : G)
    (hX : X * X = 1) (hc : ∀ g : G, c * g = g * c)
    (h : X * Y = c * (Y * X)) : c * c = 1 := by
  have h2 : Y * X = c * (X * Y) := by
    calc Y * X = (X * X) * Y * X := by rw [hX, one_mul]
      _ = X * (X * Y) * X := by simp only [mul_assoc]
      _ = X * (c * (Y * X)) * X := by rw [h]
      _ = (X * c) * (Y * X) * X := by simp only [mul_assoc]
      _ = (c * X) * (Y * X) * X := by rw [hc X]
      _ = c * (X * Y * (X * X)) := by simp only [mul_assoc]
      _ = c * (X * Y) := by rw [hX, mul_one]
  have h3 : c * c * (X * Y) = 1 * (X * Y) := by
    rw [one_mul, mul_assoc, ← h2, ← h]
  exact mul_right_cancel h3

end GM.CanonLinkage
