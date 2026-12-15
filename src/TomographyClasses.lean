import Mathlib

/-!
# Which parameter counts are locally tomographic (G08, premise P4)

`FamilyCount.local_tomography_selects_complex` checks the real, complex and quaternionic counts
`d(d+1)/2`, `d²`, `d(2d − 1)` and notes that classical probability, `d`, also passes. This file
classifies every quadratic count. A theory whose systems of dimension `d` carry
`K d = a d² + b d + c` real parameters is locally tomographic in the parameter sense when
`K (m n) = K m * K n` for all `m, n ≥ 1`.

* `multiplicative_iff`: the multiplicative quadratic counts are exactly `0`, `1`, `d` and `d²`.
* `real_not_multiplicative`, `quaternionic_not_multiplicative`: the real and quaternionic counts
  are not among them; `complex_multiplicative` and `classical_multiplicative`: the complex and
  classical counts are.

Classification for P4: exact classification and an impossibility result. Among theories with a
quadratic parameter count, local tomography leaves exactly classical probability and complex
quantum theory (besides the degenerate constant counts). It cannot by itself select complex
quantum theory; a further non-classical premise (for example continuous reversible dynamics
between pure states) is needed, and local tomography itself stays a principle. The state-space
dimensions and the reading of local tomography as multiplicativity of counts are cited, not
formalised.
-/

namespace ToE.TomographyClasses

/-- A quadratic parameter count. -/
def K (a b c : ℚ) (d : ℕ) : ℚ := a * d ^ 2 + b * d + c

/-- Local tomography in parameter form: the count is multiplicative on composite systems. -/
def Multiplicative (a b c : ℚ) : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → K a b c (m * n) = K a b c m * K a b c n

/-- **The multiplicative quadratic counts are exactly `0`, `1`, `d` and `d²`.** -/
theorem multiplicative_iff (a b c : ℚ) :
    Multiplicative a b c ↔
      (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) ∨
        (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0) := by
  constructor
  · intro h
    have h11 := h 1 1 le_rfl le_rfl
    have h12 := h 1 2 le_rfl (by norm_num)
    have h13 := h 1 3 le_rfl (by norm_num)
    have h22 := h 2 2 (by norm_num) (by norm_num)
    have h23 := h 2 3 (by norm_num) (by norm_num)
    simp only [K] at h11 h12 h13 h22 h23
    push_cast at h11 h12 h13 h22 h23
    have hs : a + b + c = 0 ∨ a + b + c = 1 := by
      have : (a + b + c) * (a + b + c - 1) = 0 := by linear_combination -h11
      rcases mul_eq_zero.1 this with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    rcases hs with hs | hs
    · have hx : 4 * a + 2 * b + c = 0 := by
        have : (4 * a + 2 * b + c) * (1 - (a + b + c)) = 0 := by linear_combination h12
        rw [hs, sub_zero, mul_one] at this
        exact this
      have hy : 9 * a + 3 * b + c = 0 := by
        have : (9 * a + 3 * b + c) * (1 - (a + b + c)) = 0 := by linear_combination h13
        rw [hs, sub_zero, mul_one] at this
        exact this
      left
      refine ⟨by linarith, by linarith, by linarith⟩
    · have hc : c = 1 - a - b := by linarith
      subst hc
      set x := 3 * a + b + 1 with hx
      have E1 : (1 + 15 * a + 3 * b) - x ^ 2 = 0 := by
        rw [hx]; linear_combination h22
      have E2 : (1 + 35 * a + 5 * b) - x * (8 * a + 2 * b + 1) = 0 := by
        rw [hx]; linear_combination h23
      have cubic : (x - 1) * (x - 2) * (x - 4) = 0 := by
        rw [hx] at E1 E2 ⊢
        linear_combination (-(3 * a + b + 1) + 10) * E1 - 3 * E2
      have hy : 3 * (8 * a + 2 * b + 1) = x ^ 2 + 3 * x - 1 := by
        rw [hx] at E1 ⊢; linear_combination E1
      rcases mul_eq_zero.1 cubic with h12' | h4
      · rcases mul_eq_zero.1 h12' with h1 | h2
        · have hx1 : x = 1 := by linarith
          rw [hx1] at hy
          right; left
          refine ⟨by linarith, by linarith, by linarith⟩
        · have hx2 : x = 2 := by linarith
          rw [hx2] at hy
          right; right; left
          refine ⟨by linarith, by linarith, by linarith⟩
      · have hx4 : x = 4 := by linarith
        rw [hx4] at hy
        right; right; right
        refine ⟨by linarith, by linarith, by linarith⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) m n _ _ <;>
      simp only [K] <;> push_cast <;> ring

/-- **The complex count `d²` is multiplicative.** -/
theorem complex_multiplicative : Multiplicative 1 0 0 :=
  (multiplicative_iff 1 0 0).2 (by norm_num)

/-- **The classical count `d` is multiplicative.** -/
theorem classical_multiplicative : Multiplicative 0 1 0 :=
  (multiplicative_iff 0 1 0).2 (by norm_num)

/-- **The real count `d(d+1)/2` is not multiplicative.** -/
theorem real_not_multiplicative : ¬ Multiplicative (1 / 2) (1 / 2) 0 := by
  rw [multiplicative_iff]; norm_num

/-- **The quaternionic count `d(2d − 1)` is not multiplicative.** -/
theorem quaternionic_not_multiplicative : ¬ Multiplicative 2 (-1) 0 := by
  rw [multiplicative_iff]; norm_num

end ToE.TomographyClasses
