import Mathlib

/-!
# Where a charge-3 scalar can sit (G08, premise C5)

`FamilyCharges.higgs_charge_forced` shows that, with the family charges fixed, the Yukawa
couplings Q ū h, Q d̄ h̄, L ē h̄ are neutral exactly when the scalar has charge h = 3. C5 says the
scalar sits in the support block. This file asks where charge 3 occurs among the representations
built from F = ℂ⁵ with the split charge y = (−2, −2, −2, 3, 3).

A basis state of ΛᵏF is a k-element subset S of the five indices, with charge Σ_{i∈S} yᵢ.

* `exterior_charge_three`: across all exterior powers Λ⁰F … Λ⁵F, the states of charge 3 are
  exactly the two support-block states of F (S = {3} or {4}).
* `exterior_charge_neg_three`: the states of charge −3 are exactly the two support-block states
  of Λ⁴F ≅ F* (the conjugate scalar).
* `symmetric_no_charge_three`: no state of the symmetric square S²F has charge ±3.
* `adjoint_no_charge_three`: no state of F ⊗ F* (the adjoint and singlet) has charge ±3.
* `support_charge`: the charge-3 states of F are exactly the support indices.

Classification for C5: conditional derivation. If the scalar lies in an exterior power of F (or
its conjugate), in S²F or in F ⊗ F*, and its Yukawa couplings are neutral, then it sits in the
support block of F (or of F*). C5 narrows to two inputs: the Yukawa coupling pattern (already
premise C5's content in `higgs_charge_forced`) and the restriction to these representations.
Not shown: higher tensor representations; that a scalar exists; its potential and vacuum.
-/

namespace ToE.ScalarPlacement

/-- The split charge on the five indices. -/
def y (i : Fin 5) : ℤ := if (i : ℕ) < 3 then -2 else 3

/-- Charge of the basis state of ΛᵏF labelled by the subset `S`. -/
def charge (S : Finset (Fin 5)) : ℤ := ∑ i ∈ S, y i

/-- **Charge 3 occurs in the exterior powers exactly in the support block of F.** -/
theorem exterior_charge_three (S : Finset (Fin 5)) : charge S = 3 ↔ S = {3} ∨ S = {4} := by
  revert S; decide

/-- **Charge −3 occurs exactly in the support block of Λ⁴F ≅ F*.** -/
theorem exterior_charge_neg_three (S : Finset (Fin 5)) :
    charge S = -3 ↔ S = {0, 1, 2, 3} ∨ S = {0, 1, 2, 4} := by
  revert S; decide

/-- **No state of S²F has charge ±3.** -/
theorem symmetric_no_charge_three (i j : Fin 5) : y i + y j ≠ 3 ∧ y i + y j ≠ -3 := by
  revert i j; decide

/-- **No state of F ⊗ F* has charge ±3.** -/
theorem adjoint_no_charge_three (i j : Fin 5) : y i - y j ≠ 3 ∧ y i - y j ≠ -3 := by
  revert i j; decide

/-- The charge-3 states of F are the support indices. -/
theorem support_charge (i : Fin 5) : y i = 3 ↔ 3 ≤ (i : ℕ) := by
  revert i; decide

end ToE.ScalarPlacement
