import BoundedMarks

/-!
# A graded alternative to O, and every interval of sizes as a ruleset (G03, GCPU-02)

GCPU-02 asks for further alternatives to the six. `ConditionMultiplicity` replaced C and R by
multiplicity versions, and `BoundedMarks` replaced A by "at most `k` marks". This module grades
O. O says there are two distinct possibilities; `CondOk k` says there are `k` pairwise distinct
possibilities.

* `condOk_O`: for `k ≥ 2`, `k` distinct possibilities give two.
* `condOk_iff_card`: on a finite set of possibilities, `CondOk k` holds exactly when there are at
  least `k`.
* `POk_iff`: the six with O replaced by `CondOk k` (`k ≥ 2`) are exactly the six with at least
  `k` possibilities.
* `POk_universes`: its universes correspond to the numbers `n ≥ k`, infinitely many.
* `interval_universes`: with A also bounded by `k'` (`BoundedMarks.PAk`), the universes
  correspond to the numbers `n` with `k ≤ n ≤ k'`. Every interval of sizes, and so every single
  size, is the universe set of a ruleset obtained by grading O and A.

Classification for G03: exact characterisation. Grading O raises the lower end of the sizes the
six permit, as bounding A lowers the upper end. The six's universes, one per size `n ≥ 2`, can be
cut to any interval by these two alternatives.
-/

namespace ToE.AtLeastPossibilities

open ToE.SixConditions ToE.ConditionLattice ToE.RulesetModelUniverse ToE.BoundedMarks

/-- At least `k` pairwise distinct possibilities. -/
def CondOk (k : ℕ) (s : System) : Prop := ∃ f : Fin k → s.Ω, Function.Injective f

/-- The six with O replaced by `CondOk k`. -/
def POk (k : ℕ) (s : System) : Prop :=
  CondOk k s ∧ Eventually (RAt s) ∧ Eventually (AAt s) ∧ Eventually (CAt s) ∧
    Eventually (FAt s) ∧ Eventually (SAt s)

/-- **`k ≥ 2` distinct possibilities give two.** -/
theorem condOk_O {k : ℕ} (hk : 2 ≤ k) {s : System} (h : CondOk k s) : CondO s := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f ⟨0, by omega⟩, f ⟨1, by omega⟩, fun he => ?_⟩
  have := congrArg Fin.val (hf he)
  simp at this

/-- **On finitely many possibilities, `CondOk k` is "at least `k`".** -/
theorem condOk_iff_card (k : ℕ) (s : System) [Finite s.Ω] : CondOk k s ↔ k ≤ Nat.card s.Ω := by
  constructor
  · rintro ⟨f, hf⟩
    simpa using Nat.card_le_card_of_injective f hf
  · intro hk
    have := Fintype.ofFinite s.Ω
    rw [Nat.card_eq_fintype_card] at hk
    exact ⟨fun i => (Fintype.equivFin s.Ω).symm (Fin.castLE hk i), fun i j h =>
      Fin.castLE_injective hk ((Fintype.equivFin s.Ω).symm.injective h)⟩

theorem finite_of_P {s : System} (hP : P s) : Finite s.Ω :=
  Nat.finite_of_card_ne_zero (by have := six_eventual_classes.2.1 s hP; omega)

/-- **The graded alternative is the six with at least `k` possibilities.** -/
theorem POk_iff {k : ℕ} (hk : 2 ≤ k) (s : System) : POk k s ↔ P s ∧ k ≤ Nat.card s.Ω := by
  constructor
  · rintro ⟨hO, hR, hA, hC, hF, hS⟩
    have hP : P s := ⟨condOk_O hk hO, hR, hA, hC, hF, hS⟩
    have := finite_of_P hP
    exact ⟨hP, (condOk_iff_card k s).1 hO⟩
  · rintro ⟨hP, hc⟩
    have := finite_of_P hP
    obtain ⟨-, hR, hA, hC, hF, hS⟩ := hP
    exact ⟨(condOk_iff_card k s).2 hc, hR, hA, hC, hF, hS⟩

/-- **Its universes: one for each `n ≥ k`.** -/
theorem POk_universes {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (Universe (POk k) ≃ {n : ℕ | k ≤ n}) := by
  obtain ⟨h1, -, h3⟩ := six_eventual_classes
  refine universes_by_card
    (fun s s' h h' => h1 s s' ((POk_iff hk s).1 h).1 ((POk_iff hk s').1 h').1)
    (fun s h => ((POk_iff hk s).1 h).2) fun n hn => ?_
  obtain ⟨s, hs, hc⟩ := h3 n (le_trans hk hn)
  exact ⟨s, (POk_iff hk s).2 ⟨hs, hc ▸ hn⟩, hc⟩

/-- **The universes of the graded alternative are infinitely many.** -/
theorem POk_universes_infinite {k : ℕ} (hk : 2 ≤ k) : Infinite (Universe (POk k)) := by
  obtain ⟨e⟩ := POk_universes hk
  have : Infinite {n : ℕ | k ≤ n} :=
    Set.infinite_coe_iff.2 (Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ =>
      absurd (hb (show k + b + 1 ∈ {n : ℕ | k ≤ n} by simp only [Set.mem_ofPred_eq]; omega))
        (by omega))
  exact Infinite.of_injective e.symm e.symm.injective

/-- O graded by `k` and A bounded by `k'`. -/
def POAk (k k' : ℕ) (s : System) : Prop := POk k s ∧ PAk k' s

theorem POAk_iff {k : ℕ} (hk : 2 ≤ k) (k' : ℕ) (s : System) :
    POAk k k' s ↔ P s ∧ k ≤ Nat.card s.Ω ∧ Nat.card s.Ω ≤ k' := by
  rw [POAk, POk_iff hk, PAk_iff]
  exact ⟨fun ⟨⟨hP, h1⟩, _, h2⟩ => ⟨hP, h1, h2⟩, fun ⟨hP, h1, h2⟩ => ⟨⟨hP, h1⟩, hP, h2⟩⟩

/-- **Every interval of sizes is the universe set of a ruleset.** -/
theorem interval_universes {k : ℕ} (hk : 2 ≤ k) (k' : ℕ) :
    Nonempty (Universe (POAk k k') ≃ {n : ℕ | k ≤ n ∧ n ≤ k'}) := by
  obtain ⟨h1, -, h3⟩ := six_eventual_classes
  refine universes_by_card
    (fun s s' h h' => h1 s s' ((POAk_iff hk k' s).1 h).1 ((POAk_iff hk k' s').1 h').1)
    (fun s h => ((POAk_iff hk k' s).1 h).2) fun n hn => ?_
  obtain ⟨s, hs, hc⟩ := h3 n (le_trans hk hn.1)
  exact ⟨s, (POAk_iff hk k' s).2 ⟨hs, hc ▸ hn.1, hc ▸ hn.2⟩, hc⟩

/-- **In particular each single size `n ≥ 2` is the one universe of a ruleset.** -/
theorem single_universe {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (Universe (POAk n n) ≃ {m : ℕ | n ≤ m ∧ m ≤ n}) :=
  interval_universes hn n

end ToE.AtLeastPossibilities
