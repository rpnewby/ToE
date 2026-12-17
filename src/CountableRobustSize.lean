import FiniteRobustSize
import NatTranslations
import RobustCriterion

/-!
# Least robust size for finitely generated dynamics (G11)

G11 asks for the least size of a robust presentation of a dynamics: a robust family whose words
reach exactly the same transformations. Scope set by the owner on 17 December 2026: finitely
generated monoids on a countable state space. The results below hold on every state space.

* `countable_reach`, `countable_robust_presentation`: a family with countably many operations,
  finitely many in particular, reaches countably many transformations. Taking each once gives a
  robust family with the same reach. So the least robust size is at most countable.
* `two_three_presentation`, `two_three_no_finite`, `countable_sharp`: the bound is attained. On ℕ,
  every presentation of the translations by 2 and 3 consists of translations whose amounts
  generate the same additive monoid, so every robust one contains every prime and is infinite
  (`NatTranslations.no_finite_robust`). Two generators, countable state space, least robust size
  exactly countable.
* `finite_robust_of_finite_reach`: when the reach is finite, there is a finite robust presentation
  with one operation per reached transformation, on any state space (extending
  `FiniteRobustSize`).
* `succ_reach_infinite`, `finite_reach_not_necessary`: finite reach is not necessary. The successor
  on ℕ reaches infinitely many transformations and is robust as a single operation.
* `finite_robust_iff`: a finite robust presentation exists exactly when some finite generating
  family is orbit-connected (`RobustCriterion.robust_iff_connected`).

Classification for G11 in this scope: exact bound (countable), attained with two generators,
with a sufficient condition for finiteness and a counterexample to its necessity. The criterion
for finiteness is orbit-connectedness of some finite generating family. No test decides that
from the monoid alone in general; that is the remaining question.
-/

namespace ToE.CountableRobustSize

open ToE.Composition ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion
  ToE.FiniteRobustSize ToE.NatTranslations Function

universe u v

variable {ι X : Type*}

/-- **Countably many operations reach countably many transformations.** -/
theorem countable_reach [Countable ι] (F : ι → X → X) : Countable (Set.range (run F)) :=
  (Set.countable_range _).to_subtype

/-- **Every countably generated dynamics has a countable robust presentation.** -/
theorem countable_robust_presentation {Y : Type v} [Countable ι] (F : ι → Y → Y) :
    ∃ (κ : Type v) (G : κ → Y → Y), Countable κ ∧
      Set.range (run G) = Set.range (run F) ∧ Robust.{u} G :=
  ⟨_, reachFam F, countable_reach F, reach_reachFam F, reachFam_robust F⟩

/-- **Finite reach gives a finite robust presentation, on any state space.** -/
theorem finite_robust_of_finite_reach {Y : Type v} (F : ι → Y → Y)
    (h : Finite (Set.range (run F))) :
    ∃ (κ : Type v) (G : κ → Y → Y), Finite κ ∧ Nat.card κ = Nat.card (Set.range (run F)) ∧
      Set.range (run G) = Set.range (run F) ∧ Robust.{u} G :=
  ⟨_, reachFam F, h, rfl, reach_reachFam F, reachFam_robust F⟩

/-- **A finite robust presentation exists exactly when a finite orbit-connected one does.** -/
theorem finite_robust_iff {Y : Type v} (F : ι → Y → Y) :
    (∃ (κ : Type v) (G : κ → Y → Y), Finite κ ∧ Set.range (run G) = Set.range (run F) ∧
      Robust.{u} G) ↔
    (∃ (κ : Type v) (G : κ → Y → Y), Finite κ ∧ Set.range (run G) = Set.range (run F) ∧
      OrbitConnected G) := by
  constructor
  · rintro ⟨κ, G, h1, h2, h3⟩
    exact ⟨κ, G, h1, h2, robust_iff_connected.1 h3⟩
  · rintro ⟨κ, G, h1, h2, h3⟩
    exact ⟨κ, G, h1, h2, robust_iff_connected.2 h3⟩

/-! ## The successor: infinite reach, robust as one operation -/

/-- The successor on ℕ as a one-operation family. -/
def succFam : Unit → ℕ → ℕ := fun _ => Nat.succ

theorem run_succFam (n z : ℕ) : run succFam (List.replicate n ()) z = z + n := by
  rw [run_replicate]
  exact Nat.succ_iterate z n

/-- **The successor reaches infinitely many transformations.** -/
theorem succ_reach_infinite : (Set.range (run succFam)).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n => run succFam (List.replicate n ()))
    (fun n m h => ?_) (fun n => ⟨_, rfl⟩)
  have := congrFun h 0
  simp only [run_succFam, zero_add] at this
  exact this

/-- **Finite reach is not necessary for a finite robust presentation.** -/
theorem finite_reach_not_necessary :
    (Set.range (run succFam)).Infinite ∧ Robust.{u} succFam :=
  ⟨succ_reach_infinite, robust_of_single Nat.succ⟩

/-! ## The translations by 2 and 3: no finite robust presentation of any shape -/

/-- The translations of ℕ by 2 and 3. -/
def twoThree : Fin 2 → ℕ → ℕ := trN ![2, 3]

theorem range_two_three : Set.range (![2, 3] : Fin 2 → ℕ) = {2, 3} := by
  ext n
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h) <;> [left; right] <;> exact h.symm
  · rintro (h | h) <;> [left; right] <;> exact h.symm

/-- **Every presentation of the translations by 2 and 3 is a family of translations whose
amounts generate the same additive monoid.** -/
theorem two_three_presentation {κ : Type*} (G : κ → ℕ → ℕ)
    (hG : Set.range (run G) = Set.range (run twoThree)) :
    ∃ s : κ → ℕ, G = trN s ∧
      AddSubmonoid.closure (Set.range s) = AddSubmonoid.closure ({2, 3} : Set ℕ) := by
  have hmem : ∀ i, ∃ w : List (Fin 2), run twoThree w = G i := fun i => by
    have : G i ∈ Set.range (run G) := ⟨[i], rfl⟩
    rw [hG] at this
    exact this
  choose w hw using hmem
  let s : κ → ℕ := fun i => ((w i).map ![2, 3]).sum
  have hGs : G = trN s := by
    funext i z
    rw [← hw i]
    exact run_trN _ _ _
  refine ⟨s, hGs, ?_⟩
  rw [← range_two_three]
  ext g
  rw [← reach_iff, ← reach_iff]
  constructor
  · rintro ⟨v, rfl⟩
    have : run G v ∈ Set.range (run twoThree) := hG ▸ ⟨v, rfl⟩
    obtain ⟨v', hv'⟩ := this
    refine ⟨v', ?_⟩
    have h0 := congrFun hv' 0
    rw [hGs, twoThree, run_trN, run_trN] at h0
    simpa using h0
  · rintro ⟨v, rfl⟩
    have : run twoThree v ∈ Set.range (run G) := hG.symm ▸ ⟨v, rfl⟩
    obtain ⟨v', hv'⟩ := this
    refine ⟨v', ?_⟩
    have h0 := congrFun hv' 0
    rw [hGs, twoThree, run_trN, run_trN] at h0
    simpa using h0

/-- **No finite family presents the translations by 2 and 3 robustly.** -/
theorem two_three_no_finite {κ : Type*} (G : κ → ℕ → ℕ)
    (hG : Set.range (run G) = Set.range (run twoThree)) (hR : Robust.{u} G) : Infinite κ := by
  obtain ⟨s, rfl, hs⟩ := two_three_presentation G hG
  refine Infinite.of_not_fintype fun _ => ?_
  exact (no_finite_robust s hs hR).2 (Set.finite_range s)

/-- **The countable bound is attained with two generators on a countable state space.** -/
theorem countable_sharp :
    (∃ (κ : Type) (G : κ → ℕ → ℕ), Countable κ ∧
      Set.range (run G) = Set.range (run twoThree) ∧ Robust.{u} G) ∧
    ∀ (κ : Type) (G : κ → ℕ → ℕ), Set.range (run G) = Set.range (run twoThree) →
      Robust.{u} G → Infinite κ :=
  ⟨countable_robust_presentation twoThree, fun _ G hG hR => two_three_no_finite G hG hR⟩

end ToE.CountableRobustSize
