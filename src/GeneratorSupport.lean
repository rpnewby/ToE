import Mathlib
import SixConditions

/-!
# Ω₀ and A₀: the ToE generator texts against the formal conditions

`GeneratorCorrespondence.lean` proves the texts of R₀, C₀, F₀ and S₀. This file does Ω₀ and A₀.
Each text is written as its own predicate, without the formal letters, and compared with O
(two possibilities) and A (finitely many marks in use).

ToE A₀, "creates directed difference and nontrivial admissible action":
* `directed_difference_iff_O`: an asymmetric relation on the possibilities (some a relates to
  some b but not back) exists exactly when there are two different possibilities.
* `nontrivial_action_iff_O`: a nontrivial invertible action on the possibilities (a permutation
  other than the identity) exists exactly when there are two different possibilities.
So the ToE text of A₀ is the condition O, not the condition A.

ToE Ω₀, "makes a continuing substrate or persistence domain available":
* `substrate_of_O`: O gives a nonempty substrate, and the formal setting keeps one fixed domain of
  possibilities across every replay, so the substrate continues.
* `substrate_not_imp_O`: a nonempty substrate does not give O (one possibility).
So the ToE text of Ω₀ is strictly weaker than O.

GM A₀, "admissibility grain":
* `grain_iff_A`: a finite stock of admissible marks bounding every registration at a replay is
  the condition A, by definition unfolded.

Consequence. Under the ToE texts, O is carried by A₀ and Ω₀ adds only a nonempty continuing
domain, which the formal setting builds in; finiteness A has no ToE generator text and is supplied
only by the GM text of A₀. Under the GM texts, A₀ is A. No formal theorem changes: every result is
about the predicates. What changes is which generator name a predicate carries.
-/

namespace ToE.GeneratorSupport

open ToE.SixConditions

variable (s : System)

/-- ToE A₀, first clause: a directed (asymmetric) difference between possibilities. -/
def DirectedDifference : Prop := ∃ r : s.Ω → s.Ω → Prop, ∃ a b, r a b ∧ ¬ r b a

/-- ToE A₀, second clause: a nontrivial invertible action on the possibilities. -/
def NontrivialAction : Prop := ∃ f : Equiv.Perm s.Ω, f ≠ 1

/-- ToE Ω₀: a substrate is available (the domain of possibilities is inhabited). -/
def Substrate : Prop := Nonempty s.Ω

/-- GM A₀: a finite grain of admissible marks bounds every registration at the replay. -/
def Grain (t : Nat) : Prop := ∃ L : List s.Λ, ∀ (x : s.Ω) (l : s.Λ), s.reg x l t → l ∈ L

theorem directed_difference_iff_O : DirectedDifference s ↔ CondO s := by
  constructor
  · rintro ⟨r, a, b, hab, hba⟩
    refine ⟨a, b, fun h => ?_⟩
    subst h
    exact hba hab
  · rintro ⟨a, b, hab⟩
    classical
    refine ⟨fun x y => x = a ∧ y = b, a, b, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨h1, _⟩
    exact hab h1.symm

theorem nontrivial_action_iff_O : NontrivialAction s ↔ CondO s := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    by_contra h
    apply hf
    ext x
    by_contra hx
    exact h ⟨f x, x, hx⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨Equiv.swap a b, fun h => hab ?_⟩
    have := congrArg (fun g : Equiv.Perm s.Ω => g a) h
    simpa [Equiv.swap_apply_left] using this.symm

theorem substrate_of_O (h : CondO s) : Substrate s := by
  obtain ⟨a, _, _⟩ := h
  exact ⟨a⟩

/-- One possibility, one mark, always registered. -/
def single : System where
  Ω := Unit
  Λ := Unit
  reg _ _ _ := True

theorem substrate_not_imp_O : Substrate single ∧ ¬ CondO single :=
  ⟨⟨()⟩, fun ⟨a, b, h⟩ => h rfl⟩

theorem grain_iff_A (t : Nat) : Grain s t ↔ AAt s t := Iff.rfl

end ToE.GeneratorSupport
