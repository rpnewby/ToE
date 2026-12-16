import Mathlib

/-!
# A role register and its dimension (G08, premise P1)

P1 asks for the five roles as perfectly distinguishable pure states, with five maximal. With
the Born rule, the probability of reading a pure state `u` as `v` is `‖⟪u, v⟫‖²`, so two pure
states are perfectly distinguishable exactly when they are orthogonal. A register of `n` roles
in a complex inner-product space `E` is then an orthonormal family indexed by `Fin n`.

* `distinguishable_iff_orthogonal`: the Born overlap `‖⟪u, v⟫‖²` vanishes iff `⟪u, v⟫ = 0`.
* `register_card_le`: in finite dimension, a register has at most `finrank E` roles.
* `register_exists_iff`: a register of `n` roles exists iff `n ≤ finrank E`.
* `five_maximal_iff`: a register of five roles exists and no register of six does iff
  `finrank E = 5`.
* `five_maximal_C5`: on `ℂ⁵` (`EuclideanSpace ℂ (Fin 5)`), five roles form a maximal register.

Classification for P1: conditional derivation and exact characterisation. "Five perfectly
distinguishable pure states, five maximal" holds exactly in complex dimension five, and then
five is maximal in the whole space, not only in the span of the five states. With
`AnomalyForcesFive.dim_forced` (blocks {3, 2}, so F = ℂ⁵), the anomaly-forced carrier space is
exactly the space in which the five roles form a maximal register. P1 narrows to two inputs: the
Born rule (taken here as the reading probability, not derived), and the physical map from the
five roles to an orthonormal family of F, which a register asserts and this file does not supply.
Not shown: why the carrier space is complex; infinite dimension; mixed states.
-/

namespace ToE.RoleHilbert

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Perfect distinguishability is orthogonality.** -/
theorem distinguishable_iff_orthogonal (u v : E) :
    ‖(inner ℂ u v : ℂ)‖ ^ 2 = 0 ↔ (inner ℂ u v : ℂ) = 0 := by
  rw [sq_eq_zero_iff, norm_eq_zero]

/-- A register of `n` roles: `n` pairwise perfectly distinguishable pure states. -/
def Register (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (n : ℕ) : Prop :=
  ∃ v : Fin n → E, Orthonormal ℂ v

/-- **A register has at most `finrank E` roles.** -/
theorem register_card_le [FiniteDimensional ℂ E] {n : ℕ} (h : Register E n) :
    n ≤ finrank ℂ E := by
  obtain ⟨v, hv⟩ := h
  simpa using hv.linearIndependent.fintype_card_le_finrank

/-- **A register of `n` roles exists iff `n ≤ finrank E`.** -/
theorem register_exists_iff [FiniteDimensional ℂ E] (n : ℕ) :
    Register E n ↔ n ≤ finrank ℂ E := by
  refine ⟨register_card_le, fun hn => ?_⟩
  let b := stdOrthonormalBasis ℂ E
  refine ⟨fun i => b (Fin.castLE hn i), ?_⟩
  exact b.orthonormal.comp _ (Fin.castLE_injective hn)

/-- **Five is maximal exactly in dimension five.** -/
theorem five_maximal_iff [FiniteDimensional ℂ E] :
    (Register E 5 ∧ ¬ Register E 6) ↔ finrank ℂ E = 5 := by
  rw [register_exists_iff, register_exists_iff]
  omega

/-- **On ℂ⁵ the five roles form a maximal register.** -/
theorem five_maximal_C5 :
    Register (EuclideanSpace ℂ (Fin 5)) 5 ∧ ¬ Register (EuclideanSpace ℂ (Fin 5)) 6 := by
  rw [five_maximal_iff, finrank_euclideanSpace, Fintype.card_fin]

end ToE.RoleHilbert
