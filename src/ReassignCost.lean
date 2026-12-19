import Mathlib
import EditBurden

/-!
# NA-H2 E4: reassignment cost does not select Υ (OPS-1)

Protocol: rpnewby/GRA `docs/NA_H2_PROTOCOL.md` (merged as PR #181 before this test). Candidate E4:
Υ counts reassignments (moving one possibility's mark costs one), additions and deletions, with a
reassignment cheaper than a deletion plus an addition.

On three possibilities and three marks, `reassignCost r` is the least cost of turning the record `r`
into a permutation graph, where one move pairs a surplus mark of a possibility with a missing one of
the same possibility (cost 1), and every other surplus or missing pair costs 1 to delete or add.

**Results.**
* `cost_r1`, `cost_r2`: two records `r1`, `r2` with the same burden counts (no missing possibility,
  one doubled possibility, two ordered collisions; `burden_r1`, `burden_r2`) have reassignment costs
  2 and 1.
* `not_function_of_burden`: so no function of the burden counts (missing, doubled, collisions)
  equals the reassignment cost; in particular no weighting of the burden family realises it.
* `cost_graph`: permutation graphs cost nothing. (That the cost vanishes only on them is checked
  exhaustively by the script, not in Lean.)

Exhaustive check (`evidence/na-h2/e4_reassign_check.py`, all 512 records, weightings (reassign, add,
delete) = (1,1,1), (1,2,2), (1.5,1,1)): the cost is never a function of the burden triple (eight, nine
and nine of the eighteen burden classes split, including (0,1,2), witnessed here in Lean), and it
vanishes exactly on permutation graphs.

Reading (independent review 19 Dec, Codex, review.json sha256 134adeeb, SURVIVES WITH CORRECTION):
minimum repair to a permutation graph with unit moves, additions and deletions is a modelling choice.
No exact representation by the burden counts exists on the full record domain (the same witnesses
exclude real weights: with prices R < A + D, `r2` costs D and `r1` costs D + R). E4 does not fix the
addition and deletion prices and gives no rule for deriving burden weights indirectly, so other
readings of "selects Υ" are not excluded here. Classification: no-go for exact burden representation;
OPS-1 stays open.
-/

namespace ToE.ReassignCost

open ToE.EditBurden (Rec graph missing doubled collisions)

/-- Surplus pairs of possibility `a`, and pairs of `a` missing from the graph of `σ`. -/
def surplus (r : Rec) (σ : Equiv.Perm (Fin 3)) (a : Fin 3) : ℕ :=
  ((r \ graph σ).filter fun p => p.1 = a).card
def lacking (r : Rec) (σ : Equiv.Perm (Fin 3)) (a : Fin 3) : ℕ :=
  ((graph σ \ r).filter fun p => p.1 = a).card

/-- Cost to reach the graph of `σ`: each reassignment pairs a surplus and a lacking pair of one
possibility and costs one; the rest are deletions and additions. -/
def costTo (r : Rec) (σ : Equiv.Perm (Fin 3)) : ℕ :=
  (r \ graph σ).card + (graph σ \ r).card - ∑ a, min (surplus r σ a) (lacking r σ a)

/-- **Reassignment cost**: least cost to reach some permutation graph. -/
def reassignCost (r : Rec) : ℕ :=
  (Finset.univ.image fun σ : Equiv.Perm (Fin 3) => costTo r σ).min'
    (Finset.univ_nonempty.image _)

/-- Possibility 0 has marks 1 and 2; possibilities 1 and 2 share mark 0. -/
def r1 : Rec := {(0, 1), (0, 2), (1, 0), (2, 0)}
/-- Possibility 0 has marks 0 and 2; possibility 1 has mark 1; possibility 2 shares mark 0. -/
def r2 : Rec := {(0, 0), (0, 2), (1, 1), (2, 0)}

theorem burden_r1 : missing r1 = 0 ∧ doubled r1 = 1 ∧ collisions r1 = 2 := by decide
theorem burden_r2 : missing r2 = 0 ∧ doubled r2 = 1 ∧ collisions r2 = 2 := by decide
theorem cost_r1 : reassignCost r1 = 2 := by decide
theorem cost_r2 : reassignCost r2 = 1 := by decide

/-- **No function of the burden counts equals the reassignment cost.** -/
theorem not_function_of_burden :
    ¬ ∃ f : ℕ → ℕ → ℕ → ℕ, ∀ r : Rec, reassignCost r = f (missing r) (doubled r) (collisions r) := by
  rintro ⟨f, hf⟩
  have h1 := hf r1
  have h2 := hf r2
  rw [cost_r1, burden_r1.1, burden_r1.2.1, burden_r1.2.2] at h1
  rw [cost_r2, burden_r2.1, burden_r2.2.1, burden_r2.2.2] at h2
  omega

/-- Permutation graphs cost nothing. -/
theorem cost_graph : ∀ σ : Equiv.Perm (Fin 3), reassignCost (graph σ) = 0 := by decide

end ToE.ReassignCost
