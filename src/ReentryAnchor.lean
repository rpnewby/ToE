import Mathlib
import NativeSigma
import LeastDisturbance

/-!
# NA-H1 candidate C1: re-entry does not need a retained point

Protocol: rpnewby/GRA `docs/NA_H1_PROTOCOL.md` (PR #179), Part B, candidate C1 ("the re-entry law
needs a possibility unchanged by settlement to anchor the replay"), targets P3 (one retained point)
and P4 (four possibilities).

Re-entry (`ReentryDerived`) is the inverse of the settled registration: it is built from the
settled record alone. The native σ compares the first complete registration with the settled one,
so a law about re-entry cannot see whether σ fixes anything.

* `settled_identity`: in the reference model `refSys π` for any permutation π, the registration at
  every replay from 1 on is the identity, whatever π is; so the re-entry map (its inverse) is the
  identity for every π.
* `three_cycle_no_fixed_point`: on three possibilities there is a three-cycle with no fixed point.
* `reentry_without_anchor`: there is a model of the six (`P`) whose native σ is a three-cycle with
  no fixed point and whose settled registration, hence its re-entry, is the identity. So re-entry
  exists with no possibility left unchanged by settlement.

Reading. C1 fails for the settled inverse: inverting the settled registration needs no
possibility left unchanged by settlement.

Independent review (19 Dec, Codex, review.json sha256 cfa4dbf4, SURVIVES WITH CORRECTION): the
theorems survive and refute necessity for the settled inverse. As an unconditional no-go for OPS-2
or for any replay anchor it FAILS: `ReentryDerived.reentry_exists` assumes persistence at every
replay, which `refSys c3` violates at replay 0, and under global persistence and single-valuedness
the first complete registration already equals the settled one, so σ = 1 and P1 fails. A
cross-time anchor `ρ (k x) = x` is exactly `σ x = x`; imposing that some anchor exists is a
postulate, and even with P1 and P2 a three-cycle on five possibilities has two anchors, so
existence does not give P4; uniqueness of the anchor is P3 itself. So C1 relocates P3 to "the
replay has exactly one anchor" and derives nothing.

Classification: no-go for the settled inverse; relocation for a cross-time anchor (C1).
-/

namespace ToE.ReentryAnchor

open ToE.SixConditions ToE.NativeSigma ToE.ConditionNeighbourhood ToE.NativeComplex

/-- The settled registration of `refSys π` is the identity for every π. -/
theorem settled_identity {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) (ht : 1 ≤ t) (x l : Fin n) :
    (refSys π).reg x l t ↔ l = x := by
  have := (refSys_first π).1 t ht x l
  simpa using this

/-- A three-cycle on three possibilities with no fixed point. -/
def c3 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

theorem three_cycle_no_fixed_point : c3.IsThreeCycle ∧ fixCount c3 = 0 := by
  refine ⟨?_, by decide⟩
  rw [← ToE.LeastDisturbance.support_three_iff]
  decide

/-- **C1 no-go.** A model of the six whose native σ is a fixed-point-free three-cycle and whose
settled registration (and so its re-entry) is the identity. -/
theorem reentry_without_anchor :
    P (refSys c3) ∧ nativeSigma (refSys_first c3).2 Function.injective_id = c3 ∧
      c3.IsThreeCycle ∧ fixCount c3 = 0 ∧
      ∀ t, 1 ≤ t → ∀ x l : Fin 3, ((refSys c3).reg x l t ↔ l = x) := by
  obtain ⟨hP, hσ⟩ := nativeSigma_any (by norm_num) c3
  exact ⟨hP, hσ, three_cycle_no_fixed_point.1, three_cycle_no_fixed_point.2,
    fun t ht x l => settled_identity c3 t ht x l⟩

end ToE.ReentryAnchor
