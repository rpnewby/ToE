import SixConditions
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

/-!
# The independence failure matrix

The six independence countermodels form a test bank: countermodel s breaks condition s and
keeps the other five (`independence_O` … `independence_S`).

* `failure_pattern`: condition r fails, in its eventual form, on countermodel s exactly when
  r = s. The 6 × 6 failure matrix is the identity.

This repackages the six independence theorems; it adds no new mathematics. It does not supply
the role register of premise P1. Reading the failure patterns as orthonormal vectors needs an
imposed embedding into ℝ⁶ or ℂ⁶; any n independent predicates give an n × n identity the same
way; setting S aside to reach five is a choice made here, not proved; and a size-five set is
maximal only in the span it defines. P1 still needs a complex Hilbert space of physically fixed
dimension, a map from roles to pure states, the Born inner product, and a proof that five is
the maximum (blind review, 10 Dec 2026).
-/

namespace ToE.SixConditions

/-- The six conditions in their weakest (eventual) form, indexed O, R, A, C, F, S. -/
def cond : Fin 6 → System → Prop
  | 0 => fun s => CondO s
  | 1 => fun s => Eventually (RAt s)
  | 2 => fun s => Eventually (AAt s)
  | 3 => fun s => Eventually (CAt s)
  | 4 => fun s => Eventually (FAt s)
  | 5 => fun s => Eventually (SAt s)

/-- The test bank. -/
def bank : Fin 6 → System
  | 0 => mO | 1 => mR | 2 => mA | 3 => mC | 4 => mF | 5 => mS

theorem always_eventually {p : Nat → Prop} (h : Always p) : Eventually p := ⟨0, fun t _ => h t⟩

theorem fails_diag : ∀ r : Fin 6, ¬ cond r (bank r) := by
  intro r
  fin_cases r
  · exact independence_O.1
  · exact independence_R.2.1
  · exact independence_A.2.2.1
  · exact independence_C.2.2.2.1
  · exact independence_F.2.2.2.2.1
  · exact independence_S.2.2.2.2.2.1

theorem holds_off : ∀ r s : Fin 6, r ≠ s → cond r (bank s) := by
  obtain ⟨_, oR, oA, oC, oF, oS, _⟩ := independence_O
  obtain ⟨rO, _, rA, rC, rF, rS, _⟩ := independence_R
  obtain ⟨aO, aR, _, aC, aF, aS, _⟩ := independence_A
  obtain ⟨cO, cR, cA, _, cF, cS, _⟩ := independence_C
  obtain ⟨fO, fR, fA, fC, _, _, fS, _⟩ := independence_F
  obtain ⟨sO, sR, sA, sC, sF, _, _⟩ := independence_S
  intro r s h
  fin_cases r <;> fin_cases s <;> simp only [cond, bank] <;>
    first
    | (exact absurd rfl h)
    | assumption
    | exact always_eventually ‹_›

theorem failure_pattern (r s : Fin 6) : ¬ cond r (bank s) ↔ r = s := by
  constructor
  · intro hf
    by_contra hne
    exact hf (holds_off r s hne)
  · rintro rfl
    exact fails_diag r

end ToE.SixConditions
