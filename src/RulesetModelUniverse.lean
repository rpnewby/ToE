import MultiplicityClasses
import CMultiplicityClasses

/-!
# Rulesets, models and universes (G03)

G03 asks for a formal definition of the distinction the book draws in words between rulesets,
models and universes ("rulesets are not outcomes"). This module defines the three and counts the
universes of every ruleset classified so far.

* A *ruleset* is a property of systems (`Ruleset`); a set of the six conditions gives one
  (`ofConds`), and so do the multiplicity alternatives `PRk k` and `PCk k`.
* A *model* of a ruleset is a system that satisfies it (`Model`).
* A *universe* of a ruleset is a class of its models under identical eventual behaviour
  (`EvEquiv`; `Universe`).
* `restrict`, `restrict_injective`: strengthening a ruleset keeps its universes apart. Each
  universe of the stronger ruleset is a universe of the weaker, and different ones stay different:
  adding rules can remove universes, never merge them.
* `universes_by_card`: when models are eventually equivalent exactly when they have equally many
  possibilities, the universes are counted by the attained numbers.
* `six_universes`: the universes of the six (the full ruleset, `full_eq_P`) correspond to the
  numbers `n ≥ 2`.
* `PRk_universes`: the universes of `PRk k` correspond to the multiples of `k` that are at least 2.
* `PCk_universes`, `PCk_zero_empty`: for `k > 0` the universes of `PCk k` correspond to the
  numbers `n ≥ 2`; `PCk 0` has none.

Classification for G03: formal definition with exact characterisations, assembled from
`six_eventual_classes`, `PRk_eventual_classes` and `PCk_eventual_classes`.
-/

namespace ToE.RulesetModelUniverse

open ToE.SixConditions ToE.ConditionLattice ToE.ConditionMultiplicity

/-- A ruleset: a property of systems. -/
abbrev Ruleset : Type 1 := System → Prop

/-- The ruleset given by a set of the six conditions. -/
def ofConds (T : Finset Cond) : Ruleset := SatSet T

/-- A model of a ruleset. -/
def Model (R : Ruleset) : Type 1 := {s : System // R s}

/-- Models are identified when their eventual behaviour is identical. -/
instance evSetoid (R : Ruleset) : Setoid (Model R) where
  r a b := EvEquiv a.1 b.1
  iseqv := ⟨fun a => evEquiv_equivalence.refl a.1, fun h => evEquiv_equivalence.symm h,
    fun h h' => evEquiv_equivalence.trans h h'⟩

/-- A universe of a ruleset: a class of its models under identical eventual behaviour. -/
def Universe (R : Ruleset) : Type 1 := Quotient (evSetoid R)

/-- The universe of a model. -/
def Model.universe {R : Ruleset} (m : Model R) : Universe R := Quotient.mk _ m

/-- **Two models share a universe exactly when their eventual behaviour is identical.** -/
theorem universe_eq_iff {R : Ruleset} (a b : Model R) :
    a.universe = b.universe ↔ EvEquiv a.1 b.1 := Quotient.eq

/-- Each universe of a stronger ruleset is a universe of a weaker one. -/
def restrict {R R' : Ruleset} (h : ∀ s, R' s → R s) : Universe R' → Universe R :=
  Quotient.map (fun m => ⟨m.1, h _ m.2⟩) fun _ _ hab => hab

/-- **Strengthening a ruleset never merges universes.** -/
theorem restrict_injective {R R' : Ruleset} (h : ∀ s, R' s → R s) :
    Function.Injective (restrict h) := by
  intro u v huv
  induction u using Quotient.inductionOn with | h a => ?_
  induction v using Quotient.inductionOn with | h b => ?_
  have e : (Quotient.mk _ (⟨a.1, h _ a.2⟩ : Model R) : Universe R) =
      Quotient.mk _ (⟨b.1, h _ b.2⟩ : Model R) := huv
  have hab : EvEquiv a.1 b.1 := Quotient.exact e
  exact Quotient.sound hab

/-- **More conditions, a stronger ruleset.** -/
theorem ofConds_mono {T T' : Finset Cond} (hT : T ⊆ T') (s : System) (h : ofConds T' s) :
    ofConds T s := fun c hc => h c (hT hc)

/-- **Universes counted by the number of possibilities.** -/
theorem universes_by_card {R : Ruleset} {A : Set ℕ}
    (hiff : ∀ s s', R s → R s' → (EvEquiv s s' ↔ Nat.card s.Ω = Nat.card s'.Ω))
    (hin : ∀ s, R s → Nat.card s.Ω ∈ A) (hall : ∀ n ∈ A, ∃ s, R s ∧ Nat.card s.Ω = n) :
    Nonempty (Universe R ≃ A) := by
  let f : Universe R → A := Quotient.lift (fun m : Model R => ⟨Nat.card m.1.Ω, hin _ m.2⟩)
    fun a b hab => Subtype.ext ((hiff a.1 b.1 a.2 b.2).1 hab)
  refine ⟨Equiv.ofBijective f ⟨fun u v huv => ?_, fun n => ?_⟩⟩
  · induction u using Quotient.inductionOn with | h a => ?_
    induction v using Quotient.inductionOn with | h b => ?_
    exact Quotient.sound ((hiff a.1 b.1 a.2 b.2).2 (congrArg Subtype.val huv))
  · obtain ⟨s, hs, hn⟩ := hall n n.2
    exact ⟨Quotient.mk _ ⟨s, hs⟩, Subtype.ext hn⟩

/-- **The full ruleset is the six.** -/
theorem full_eq_P : ofConds Finset.univ = P := funext fun s => propext (satSet_univ_iff_P s)

/-- **The universes of the six: one for each `n ≥ 2`.** -/
theorem six_universes : Nonempty (Universe P ≃ {n : ℕ | 2 ≤ n}) := by
  obtain ⟨h1, h2, h3⟩ := six_eventual_classes
  exact universes_by_card h1 h2 h3

/-- **The universes of `PRk k`: one for each multiple of `k` that is at least 2.** -/
theorem PRk_universes (k : ℕ) :
    Nonempty (Universe (PRk k) ≃ {n : ℕ | 2 ≤ n ∧ k ∣ n}) := by
  obtain ⟨h1, h2, h3⟩ := MultiplicityClasses.PRk_eventual_classes k
  exact universes_by_card h1 h2 fun n hn => h3 n hn.1 hn.2

/-- **The universes of `PCk k` for `k > 0`: one for each `n ≥ 2`.** -/
theorem PCk_universes {k : ℕ} (hk : 0 < k) :
    Nonempty (Universe (PCk k) ≃ {n : ℕ | 2 ≤ n}) := by
  obtain ⟨-, h1, h2, h3⟩ := CMultiplicityClasses.PCk_eventual_classes k
  exact universes_by_card h1 h2 fun n hn => h3 n hn hk

/-- **`PCk 0` has no universe.** -/
theorem PCk_zero_empty : IsEmpty (Universe (PCk 0)) := by
  refine ⟨fun u => ?_⟩
  induction u using Quotient.inductionOn with | h m => ?_
  exact absurd ((CMultiplicityClasses.PCk_eventual_classes 0).1 m.1 m.2) (lt_irrefl 0)

end ToE.RulesetModelUniverse
