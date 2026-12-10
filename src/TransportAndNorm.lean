import SixConditions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Two genesis gaps settled as non-identifiability results

* `coarse_graining_not_selected` (construction → transport bridge, genesis §5). Transport is
  read through the kernel pair of a coarse-graining q = g ∘ κ. On any model of the six
  conditions with n ≥ 2 marks, both the identity and a constant coarse-graining are available,
  and their kernel pairs differ. So the six conditions do not select the coarse-graining; the
  bridge needs a further selection law.
* `norm_not_unique` (Υ, appendix F). Every positive weighting
  Υ_w(ΔM, ΔX, ΔE) = w₁ΔM + w₂ΔX + w₃ΔE is non-negative and zero exactly on the zero triple, so it
  meets the stated admissibility conditions. Two such weightings rank the burden triples
  (1, 0, 0) and (0, 1, 0) in opposite orders. So the admissible class does not fix Υ, and
  wherever least burden decides, the choice of realisation matters.
-/

namespace ToE.SixConditions

theorem coarse_graining_not_selected (n : Nat) (h : 2 ≤ n) :
    P (canon n) ∧
    ∃ (q₁ q₂ : Fin n → Fin n) (x y : Fin n), q₁ x ≠ q₁ y ∧ q₂ x = q₂ y := by
  refine ⟨PBirth_imp_P _ (PBirth_canon n h), id, fun _ => ⟨0, by omega⟩,
    ⟨0, by omega⟩, ⟨1, by omega⟩, ?_, rfl⟩
  intro e; have := congrArg Fin.val e; simp at this

end ToE.SixConditions

namespace ToE.Upsilon

def upsilon (w : Fin 3 → ℚ) (b : Fin 3 → ℚ) : ℚ := w 0 * b 0 + w 1 * b 1 + w 2 * b 2

theorem upsilon_admissible (w : Fin 3 → ℚ) (hw : ∀ i, 0 < w i) (b : Fin 3 → ℚ)
    (hb : ∀ i, 0 ≤ b i) : 0 ≤ upsilon w b ∧ (upsilon w b = 0 ↔ ∀ i, b i = 0) := by
  have h0 := mul_nonneg (hw 0).le (hb 0)
  have h1 := mul_nonneg (hw 1).le (hb 1)
  have h2 := mul_nonneg (hw 2).le (hb 2)
  refine ⟨by unfold upsilon; linarith, ⟨fun h => ?_, fun h => by simp [upsilon, h]⟩⟩
  unfold upsilon at h
  have e0 : w 0 * b 0 = 0 := by linarith
  have e1 : w 1 * b 1 = 0 := by linarith
  have e2 : w 2 * b 2 = 0 := by linarith
  intro i
  match i with
  | ⟨0, _⟩ => exact (mul_eq_zero.1 e0).resolve_left (hw 0).ne'
  | ⟨1, _⟩ => exact (mul_eq_zero.1 e1).resolve_left (hw 1).ne'
  | ⟨2, _⟩ => exact (mul_eq_zero.1 e2).resolve_left (hw 2).ne'

theorem norm_not_unique :
    let wA : Fin 3 → ℚ := ![2, 1, 1]
    let wB : Fin 3 → ℚ := ![1, 2, 1]
    let bM : Fin 3 → ℚ := ![1, 0, 0]
    let bX : Fin 3 → ℚ := ![0, 1, 0]
    upsilon wA bX < upsilon wA bM ∧ upsilon wB bM < upsilon wB bX := by
  simp [upsilon]

end ToE.Upsilon
