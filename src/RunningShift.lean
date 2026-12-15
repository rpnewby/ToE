import Mathlib

/-!
# Which extra content restores one-loop unification (G08, premise P8)

`FamilyCount.sm_running_refuted` shows that the Standard Model one-loop coefficients
`(b₁, b₂, b₃) = (41/10, −19/6, −7)` give `B = (b₂ − b₃)/(b₁ − b₂) = 115/218`, not the value `5/7`
needed for one-loop unification, and `mssm_B_value` that the minimal supersymmetric coefficients
give `5/7`. This file says exactly which shifts `δ = (δ₁, δ₂, δ₃)` of the coefficients, from extra
light content, restore it.

* `shift_restores_iff`: when the shifted `b₁ ≠ b₂`, `B(b_SM + δ) = 5/7` iff
  `5δ₁ − 12δ₂ + 7δ₃ = −19/2`; `zero_denominator`: when they are equal, `B` is not `5/7`, even
  where the linear condition holds (δ = (29/10, 61/6, 14)).
* `B_shift_invariant`: an equal shift of all three coefficients leaves `B` unchanged.
* `complete_multiplets_never_restore`: so content that shifts all three equally (complete SU(5)
  multiplets, including further copies of the native family Λ²F ⊕ F*) never restores `5/7`.
* `mssm_shift_restores`: the minimal supersymmetric shift `(5/2, 25/6, 4)` satisfies the condition.
* `higgs_doublets_never_restore`: `n` extra Higgs doublets, each shifting by `(1/10, 1/6, 0)`,
  never restore it, since that would need `n = 19/3`.

Classification for P8: exact characterisation and impossibility results. Restoring one-loop
unification needs content whose shift satisfies one linear condition, with b₁ ≠ b₂ after the
shift; content in complete
SU(5) multiplets, and the native family content in particular, cannot supply it, nor can extra
Higgs doublets alone. The content is not identified (the register records P8 as
CERTIFIED_NON_IDENTIFIABLE); this sharpens what any candidate must do. The β-coefficients, the
equal shift from complete multiplets and the Higgs-doublet shift are cited, not formalised.
-/

namespace ToE.RunningShift

/-- The one-loop unification ratio. -/
noncomputable def B (b₁ b₂ b₃ : ℚ) : ℚ := (b₂ - b₃) / (b₁ - b₂)

/-- The ratio after shifting the Standard Model coefficients by `δ`. -/
noncomputable def smB (δ₁ δ₂ δ₃ : ℚ) : ℚ := B (41 / 10 + δ₁) (-19 / 6 + δ₂) (-7 + δ₃)

/-- **The restoring condition.** -/
theorem shift_restores_iff (δ₁ δ₂ δ₃ : ℚ) (hd : (41 / 10 + δ₁) - (-19 / 6 + δ₂) ≠ 0) :
    smB δ₁ δ₂ δ₃ = 5 / 7 ↔ 5 * δ₁ - 12 * δ₂ + 7 * δ₃ = -19 / 2 := by
  unfold smB B
  rw [div_eq_iff hd]
  constructor <;> intro h <;> linarith

/-- With a zero denominator the ratio is not `5/7`. -/
theorem zero_denominator (δ₁ δ₂ δ₃ : ℚ) (hd : (41 / 10 + δ₁) - (-19 / 6 + δ₂) = 0) :
    smB δ₁ δ₂ δ₃ ≠ 5 / 7 := by
  unfold smB B
  rw [hd, div_zero]
  norm_num

/-- **An equal shift of all three coefficients leaves `B` unchanged.** -/
theorem B_shift_invariant (b₁ b₂ b₃ k : ℚ) : B (b₁ + k) (b₂ + k) (b₃ + k) = B b₁ b₂ b₃ := by
  unfold B
  congr 1 <;> ring

/-- **Complete multiplets never restore unification.** -/
theorem complete_multiplets_never_restore (k : ℚ) : smB k k k ≠ 5 / 7 := by
  unfold smB
  rw [B_shift_invariant]
  unfold B
  norm_num

/-- **The minimal supersymmetric shift restores it.** -/
theorem mssm_shift_restores : smB (5 / 2) (25 / 6) 4 = 5 / 7 := by
  rw [shift_restores_iff _ _ _ (by norm_num)]
  norm_num

/-- **Extra Higgs doublets alone never restore it.** -/
theorem higgs_doublets_never_restore (n : ℕ) : smB (n / 10) (n / 6) 0 ≠ 5 / 7 := by
  intro h
  by_cases hd : (41 / 10 + (n : ℚ) / 10) - (-19 / 6 + (n : ℚ) / 6) = 0
  · exact zero_denominator _ _ _ hd h
  · have h1 := (shift_restores_iff _ _ _ hd).1 h
    have h2 : (3 : ℚ) * n = 19 := by linarith
    have h3 : 3 * n = 19 := by exact_mod_cast h2
    omega

end ToE.RunningShift
