import Mathlib

/-!
# The cross-mode sign is not fixed by the mode algebra (G08, premise P5)

`FermiMode` builds one CAR mode from two Majorana involutions (`car`) and shows that two modes
built from four mutually anticommuting involutions anticommute (`two_modes_anticommute`). The
book cites the spin-statistics theorem for the physical cross-mode sign −1 (P5). This file shows
that the single-mode algebra does not fix that sign.

On the four states `|n₁ n₂⟩` (index `2 n₁ + n₂`), with the transpose as adjoint:

* `a₁` lowers the first occupation; `a₂c` lowers the second; `a₂a = P₁ a₂c`, where `P₁` is the
  parity `(−1)^{n₁}` of the first mode (the Jordan–Wigner, or Klein, factor).
* `mode_car`: each of `a₁`, `a₂c`, `a₂a` is a CAR mode: `a² = 0` and `a aᵀ + aᵀ a = 1`.
* `commuting_pair`: `a₁` commutes with `a₂c` and with its adjoint.
* `anticommuting_pair`: `a₁` anticommutes with `a₂a` and with its adjoint.
* `klein`: `a₂a = P₁ a₂c` with `P₁` a symmetric involution.
* `not_both`: no pair of nonzero product can both commute and anticommute.

Classification for P5: impossibility result. The cross-mode sign is not a consequence of the
single-mode algebra; on finitely many modes both signs are realised on the same space, and they
are related by the parity factor `P₁`, so at this level the sign is a choice of construction.
The sign −1 needs an input beyond the mode algebra: at present the cited spin-statistics theorem.
`PairExchange` does not supply it: its ψ is a one-body transition amplitude, whose antisymmetry
is τ's skewness (norm conservation), true for bosons and fermions alike. Not shown: infinitely
many modes; any native locality or rotation structure that would fix the sign.
-/

namespace ToE.CrossModeSign

open Matrix

/-- Lowers the first occupation: `|1 n₂⟩ ↦ |0 n₂⟩`. -/
def a₁ : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Lowers the second occupation, commuting with the first mode. -/
def a₂c : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]

/-- Lowers the second occupation with the parity sign of the first mode. -/
def a₂a : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0]

/-- The parity of the first mode, `(−1)^{n₁}`. -/
def P₁ : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- A CAR mode: nilpotent of order two, with `a aᵀ + aᵀ a = 1`. -/
def IsMode (a : Matrix (Fin 4) (Fin 4) ℤ) : Prop := a * a = 0 ∧ a * aᵀ + aᵀ * a = 1

/-- **Each operator is a CAR mode.** -/
theorem mode_car : IsMode a₁ ∧ IsMode a₂c ∧ IsMode a₂a := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide

/-- **The commuting pair.** -/
theorem commuting_pair : a₁ * a₂c = a₂c * a₁ ∧ a₁ * a₂cᵀ = a₂cᵀ * a₁ := by
  constructor <;> decide

/-- **The anticommuting pair.** -/
theorem anticommuting_pair : a₁ * a₂a = -(a₂a * a₁) ∧ a₁ * a₂aᵀ = -(a₂aᵀ * a₁) := by
  constructor <;> decide

/-- **The Klein factor relates them.** -/
theorem klein : a₂a = P₁ * a₂c ∧ P₁ * P₁ = 1 ∧ P₁ᵀ = P₁ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Both pairs have nonzero products, so neither relation is vacuous. -/
theorem products_ne_zero : a₁ * a₂c ≠ 0 ∧ a₁ * a₂a ≠ 0 := by
  constructor <;> decide

/-- **No pair with nonzero product both commutes and anticommutes.** -/
theorem not_both {a b : Matrix (Fin 4) (Fin 4) ℤ} (hab : a * b ≠ 0) :
    ¬ (a * b = b * a ∧ a * b = -(b * a)) := by
  rintro ⟨h1, h2⟩
  apply hab
  have h3 : a * b + a * b = 0 := by
    calc a * b + a * b = b * a + -(b * a) := by nth_rewrite 1 [h1]; nth_rewrite 1 [h2]; rfl
      _ = 0 := add_neg_cancel _
  ext i j
  have := congrFun (congrFun h3 i) j
  rw [Matrix.add_apply, Matrix.zero_apply] at this
  rw [Matrix.zero_apply]
  omega

end ToE.CrossModeSign
