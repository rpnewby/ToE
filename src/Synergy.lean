import Mathlib
import ConditionLattice

/-!
# Emergence from the six conditions, and what onset relations can add (NA-G1)

Protocol: rpnewby/GRA `docs/NA_G1_PROTOCOL.md`, committed before this file.

A property `Φ` *emerges from* a set `T` of the six when every system satisfying `T` has `Φ` and,
for every proper subset of `T`, some system satisfies the subset but not `Φ`. A property forced
by no set, the full six included, is *contingent*.

* `forces_mono`: forcing is inherited by larger sets, so the forcing sets of `Φ` form an up-set,
  determined by its minimal elements (the synergy map).
* `emerges_static`, `forces_static_iff`: stasis emerges from {S, C, F} and only from sets
  containing it; `emerges_finite`, `forces_finite_iff`: finiteness emerges from {R, A, F}.
* `emerges_Q`: the retained finite count emerges from all six together and no fewer.
* `count_contingent`: for every `n`, "exactly `n` possibilities" is contingent: no set of the
  six, the full six included, forces it.

Relationships (protocol L1 to L3) constrain when conditions begin to hold. Eventual behaviour
ignores any finite beginning, so:

* `invariant_transfer`: if every system with the six is eventually equivalent to one with the six
  that also satisfies a relation `ρ`, then any property invariant under eventual equivalence that
  the six with `ρ` force, the six alone already force.
* `tail`, `evEquiv_tail`, `tail_simultaneous`: every system with the six is eventually equivalent
  to its tail, in which all six hold from replay 0.
* `onset_adds_nothing`: so an onset relation satisfied by "all six from replay 0" (common onset,
  synchronised onset, any non-strict order) forces no eventual property beyond the six.

* `count_contingent_finite`: the same with finiteness included, so "exactly `n` possibilities"
  means a finite set of size `n` (for `n = 0`, `Nat.card` alone would also hold on infinite sets).

Reading (prose, corrected after independent review, 19 December 2026). The six interact:
stasis, finiteness and the one-to-one final record are joint properties of subsets and of no
single condition. A relation that admits a representative in every class of systems with the six
cannot add a consequence invariant under eventual equivalence; such relations can only select
histories within a class. Common onset, synchronised onset allowing replay 0, and (by the
reviewer's construction, not formalised) every feasible pure strict order of onsets are of this
kind. Mixed constraints that force positive onsets are not: positive synchronised onset of R and
F forces at least three possibilities. Even so, constraints on onset times alone cannot fix the
count (adjoining a possibility with its own fresh mark at every replay preserves them). Whether
any onset relation fixes the settling permutation's cycle type stays open; that the permutation
is a quantity of the transient history is not established here.
-/

namespace ToE.Synergy

open ToE.SixConditions ToE.ConditionLattice ToE.Development

/-- `T` forces `Φ`. -/
def Forces (T : Finset Cond) (Φ : System → Prop) : Prop := ∀ s, SatSet T s → Φ s

/-- `Φ` emerges from `T`: forced by `T` and by no proper subset. -/
def Emerges (T : Finset Cond) (Φ : System → Prop) : Prop :=
  Forces T Φ ∧ ∀ T', T' ⊂ T → ¬ Forces T' Φ

/-- `Φ` is contingent: forced by no set of the six. -/
def Contingent (Φ : System → Prop) : Prop := ∀ T, ¬ Forces T Φ

theorem forces_mono {T T' : Finset Cond} {Φ : System → Prop} (h : Forces T Φ) (hT : T ⊆ T') :
    Forces T' Φ := fun s hs => h s fun c hc => hs c (hT hc)

theorem forces_static_iff (T : Finset Cond) :
    Forces T EventuallyStatic ↔ ({Cond.S, Cond.C, Cond.F} : Finset Cond) ⊆ T := by
  rw [Forces, static_iff]
  constructor
  · rintro ⟨hS, hC, hF⟩ c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨h (by simp), h (by simp), h (by simp)⟩

theorem emerges_static : Emerges {Cond.S, Cond.C, Cond.F} EventuallyStatic := by
  refine ⟨(forces_static_iff _).2 le_rfl, fun T' hT' hf => ?_⟩
  exact (Finset.ssubset_iff_subset_ne.1 hT').2
    (le_antisymm (Finset.ssubset_iff_subset_ne.1 hT').1 ((forces_static_iff T').1 hf))

theorem forces_finite_iff (T : Finset Cond) :
    Forces T (fun s => Finite s.Ω) ↔ ({Cond.R, Cond.A, Cond.F} : Finset Cond) ⊆ T := by
  rw [Forces, finite_iff]
  constructor
  · rintro ⟨hR, hA, hF⟩ c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨h (by simp), h (by simp), h (by simp)⟩

theorem emerges_finite : Emerges {Cond.R, Cond.A, Cond.F} (fun s => Finite s.Ω) := by
  refine ⟨(forces_finite_iff _).2 le_rfl, fun T' hT' hf => ?_⟩
  exact (Finset.ssubset_iff_subset_ne.1 hT').2
    (le_antisymm (Finset.ssubset_iff_subset_ne.1 hT').1 ((forces_finite_iff T').1 hf))

theorem emerges_Q : Emerges Finset.univ Q := by
  refine ⟨fun s hs => P_imp_Q s ((satSet_univ_iff_P s).1 hs), fun T' hT' hf => ?_⟩
  obtain ⟨s, hs, hQ⟩ := Q_fails_below_univ (Finset.ssubset_iff_subset_ne.1 hT').2
  exact hQ (hf s hs)

/-- **The count of possibilities is contingent.** -/
theorem count_contingent (n : ℕ) : Contingent fun s => Nat.card s.Ω = n := by
  intro T hT
  have h2 := hT (canon (n + 2)) fun c _ => canon_all (n + 2) (by omega) c
  have h3 := hT (canon (n + 3)) fun c _ => canon_all (n + 3) (by omega) c
  simp at h2 h3 <;> omega

/-- **The count of possibilities, read as a finite size, is contingent.** -/
theorem count_contingent_finite (n : ℕ) :
    Contingent fun s => Finite s.Ω ∧ Nat.card s.Ω = n := by
  intro T hT
  have h2 := (hT (canon (n + 2)) fun c _ => canon_all (n + 2) (by omega) c).2
  simp at h2

/-! ## Onset relations -/

/-- **Transfer.** Relations realisable in every eventual class add no eventual consequence. -/
theorem invariant_transfer (ρ Φ : System → Prop)
    (hΦ : ∀ s s', EvEquiv s s' → Φ s' → Φ s)
    (hρ : ∀ s, P s → ∃ s', EvEquiv s s' ∧ P s' ∧ ρ s')
    (h : ∀ s, P s → ρ s → Φ s) : ∀ s, P s → Φ s := by
  intro s hs
  obtain ⟨s', he, hs', hr⟩ := hρ s hs
  exact hΦ s s' he (h s' hs' hr)

/-- The tail of a system from replay `N`. -/
def tail (s : System) (N : ℕ) : System where
  Ω := s.Ω
  Λ := s.Λ
  reg x l t := s.reg x l (N + t)

/-- The marks used from replay `N` on agree in a system and its tail from `N`. -/
def tailUsed (s : System) (N : ℕ) : usedFrom s N ≃ usedFrom (tail s N) 0 where
  toFun l := ⟨l.1, by
    obtain ⟨x, t, ht, hr⟩ := l.2
    exact ⟨x, t - N, Nat.zero_le _, by show s.reg x l.1 (N + (t - N)); rwa [Nat.add_sub_cancel' ht]⟩⟩
  invFun l := ⟨l.1, by
    obtain ⟨x, t, -, hr⟩ := l.2
    exact ⟨x, N + t, Nat.le_add_right N t, hr⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem evEquiv_tail (s : System) (N : ℕ) : EvEquiv s (tail s N) :=
  ⟨N, 0, ⟨Equiv.refl _, tailUsed s N, fun x l t => by
    show s.reg x l.1 (N + t) ↔ s.reg x l.1 (N + (0 + t))
    rw [Nat.zero_add]⟩⟩

/-- All six hold at every replay of the tail from a Q-witness. -/
def AllFromZero (s : System) : Prop :=
  CondO s ∧ ∀ t, RAt s t ∧ AAt s t ∧ CAt s t ∧ FAt s t ∧ SAt s t

theorem tail_simultaneous (s : System) (hP : P s) :
    ∃ N, P (tail s N) ∧ AllFromZero (tail s N) := by
  obtain ⟨N, κ, hg, hinj, ⟨L, hL⟩, -⟩ := P_imp_Q s hP
  have hk : ∀ t x l, (tail s N).reg x l t ↔ l = κ x := fun t x l =>
    hg (N + t) (Nat.le_add_right N t) x l
  have hall : AllFromZero (tail s N) := by
    refine ⟨hP.1, fun t => ⟨fun x y l hx hy => ?_, ⟨L, fun x l h => ?_⟩, fun x l m hl hm => ?_,
      fun x => ⟨κ x, (hk t x _).2 rfl⟩, fun x l h => (hk (t + 1) x l).2 ((hk t x l).1 h)⟩⟩
    · exact hinj x y (((hk t x l).1 hx).symm.trans ((hk t y l).1 hy))
    · rw [(hk t x l).1 h]; exact hL x
    · rw [(hk t x l).1 hl, (hk t x m).1 hm]
  refine ⟨N, ⟨hP.1, ⟨0, fun t _ => (hall.2 t).1⟩, ⟨0, fun t _ => (hall.2 t).2.1⟩,
    ⟨0, fun t _ => (hall.2 t).2.2.1⟩, ⟨0, fun t _ => (hall.2 t).2.2.2.1⟩,
    ⟨0, fun t _ => (hall.2 t).2.2.2.2⟩⟩, hall⟩

/-- **Onset relations satisfied by "all six from replay 0" force no eventual property beyond the
six.** -/
theorem onset_adds_nothing (ρ Φ : System → Prop) (hρ : ∀ s, AllFromZero s → ρ s)
    (hΦ : ∀ s s', EvEquiv s s' → Φ s' → Φ s) (h : ∀ s, P s → ρ s → Φ s) :
    ∀ s, P s → Φ s :=
  invariant_transfer ρ Φ hΦ (fun s hs => by
    obtain ⟨N, hP, hall⟩ := tail_simultaneous s hs
    exact ⟨tail s N, evEquiv_tail s N, hP, hρ _ hall⟩) h

end ToE.Synergy
