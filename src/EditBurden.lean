import Mathlib

/-!
# NA-H1 candidate C5: least edits as the realised norm Υ (OPS-1)

Protocol: rpnewby/GRA `docs/NA_H1_PROTOCOL.md` (PR #179), Part B, candidate C5 ("least burden of the
norm selector over the burden family"), target OPS-1. `UpsilonNorm.norm_not_unique` shows the stated
admissibility conditions do not fix the weights of a linear Υ over the burden triple
(|Δ_M|, |Δ_X|, |Δ_E|). The economy principle that characterises the six measures cost by registered
pairs. Its natural reading for Υ: the least number of pair edits (additions and deletions) that
turn the record into the graph of an injective κ.

Model: three possibilities and three marks; a record is a set of pairs; the targets are the graphs
of the six permutations.

* `editDist`: the least size of the symmetric difference between a record and an injective graph.
* `rShare2`, `rShare3`: two records with no missing or doubled possibilities (Δ_M = Δ_E = 0), in
  which two possibilities, respectively three, share one mark. Their ordered collision counts are
  2 and 6 (`collisions_rShare2`, `collisions_rShare3`), and their edit distances are 2 and 4
  (`edit_rShare2`, `edit_rShare3`).
* `no_linear_weight`: no weight `w` on the collision count gives the edit distance on both
  (`2w = 2` and `6w = 4` are incompatible).

Reading. Least edits is a null-separating cost on registration records that comes from the same
pair-counting economy as the six, and no fixed linear weighting of the collision count equals it.

Independent review (19 Dec, Codex, review.json sha256 406e381a, SURVIVES WITH CORRECTION; all 512
records enumerated): the four values, the linear no-go and the zero set survive (for n
possibilities and at least n marks the cost is `|r| + n − 2ν`, ν a maximum matching). Three earlier
readings FAIL and are withdrawn: (1) agreement with the unit sum exactly when at most two
possibilities share a mark is false in general (with Δ_M empty and enough marks the difference is
`Σ (k − 1)(k − 2)` over marks with `k` users, but doubled rows break it, as `({0,1,2}, {}, {})`
shows); (2) least edits is not a function of the residual triple at all (`({0,1}, {}, {})` and
`({0,1,2}, {}, {})` have the same residual sets and cost 3 and 4), so it is not a non-linear
realisation of the burden family but a cost on records; (3) under persistence from birth with
eventual C and R both costs equal |Δ_E| alone. C5 does not select an Υ: equal unit cost for
additions and deletions is itself a premise, and in the weakly admissible class no least member
exists. OPS-1 stays open.

Classification: no-go (least edits is not linear in, nor a function of, the burden counts); OPS-1 open.
-/

namespace ToE.EditBurden

abbrev Rec := Finset (Fin 3 × Fin 3)

/-- The graph of a permutation. -/
def graph (σ : Equiv.Perm (Fin 3)) : Rec := Finset.univ.image fun x => (x, σ x)

/-- Least number of pair edits to reach some injective graph. -/
def editDist (r : Rec) : ℕ :=
  (Finset.univ.image fun σ : Equiv.Perm (Fin 3) => (symmDiff r (graph σ)).card).min'
    (Finset.univ_nonempty.image _)

/-- Ordered pairs of different possibilities sharing a mark. -/
def collisions (r : Rec) : ℕ :=
  (Finset.univ.filter fun p : Fin 3 × Fin 3 =>
    p.1 ≠ p.2 ∧ ∃ l, (p.1, l) ∈ r ∧ (p.2, l) ∈ r).card

/-- Possibilities with no mark, and with two marks. -/
def missing (r : Rec) : ℕ := (Finset.univ.filter fun x : Fin 3 => ∀ l, (x, l) ∉ r).card
def doubled (r : Rec) : ℕ :=
  (Finset.univ.filter fun x : Fin 3 => ∃ l m, (x, l) ∈ r ∧ (x, m) ∈ r ∧ l ≠ m).card

/-- Possibilities 0 and 1 share mark 0; possibility 2 has mark 2. -/
def rShare2 : Rec := {(0, 0), (1, 0), (2, 2)}
/-- All three possibilities share mark 0. -/
def rShare3 : Rec := {(0, 0), (1, 0), (2, 0)}

theorem burden_rShare2 : missing rShare2 = 0 ∧ doubled rShare2 = 0 := by decide
theorem burden_rShare3 : missing rShare3 = 0 ∧ doubled rShare3 = 0 := by decide
theorem collisions_rShare2 : collisions rShare2 = 2 := by decide
theorem collisions_rShare3 : collisions rShare3 = 6 := by decide
theorem edit_rShare2 : editDist rShare2 = 2 := by decide
theorem edit_rShare3 : editDist rShare3 = 4 := by decide

/-- **No linear weight on the collision count gives the least-edit cost.** -/
theorem no_linear_weight (w : ℚ) :
    ¬ (w * collisions rShare2 = editDist rShare2 ∧ w * collisions rShare3 = editDist rShare3) := by
  rw [collisions_rShare2, collisions_rShare3, edit_rShare2, edit_rShare3]
  rintro ⟨h1, h2⟩
  push_cast at h1 h2
  linarith

/-- Least edits is null-separating on this model: zero exactly on injective graphs. -/
theorem edit_zero_iff (r : Rec) : editDist r = 0 ↔ ∃ σ, r = graph σ := by
  constructor
  · intro h
    unfold editDist at h
    have hm := Finset.min'_mem
      (Finset.univ.image fun σ : Equiv.Perm (Fin 3) => (symmDiff r (graph σ)).card)
      (Finset.univ_nonempty.image _)
    rw [h] at hm
    obtain ⟨σ, -, hσ⟩ := Finset.mem_image.1 hm
    exact ⟨σ, symmDiff_eq_bot.1 (Finset.card_eq_zero.1 hσ)⟩
  · rintro ⟨σ, rfl⟩
    apply Nat.eq_zero_of_le_zero
    apply Finset.min'_le
    exact Finset.mem_image.2 ⟨σ, Finset.mem_univ _, by simp⟩

end ToE.EditBurden
