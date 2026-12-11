import Mathlib
import SixConditions

/-!
# Native roots of the new laws: the arrow and exclusion from the six conditions

The laws L0 to L18 in `NewLaws*.lean` are postulates. This file derives, from the six
conditions alone, the native root of two of them.

**The arrow (root of L10 and L18).** Persistence S is one-directional: a mark carried at t is
carried at t + 1, never the converse. So
* the record only grows (`record_monotone`);
* persistence in both directions freezes the record (`two_way_frozen`);
* wherever the record gains a mark, the time-reversed record violates persistence
  (`growth_breaks_reversal`), so on any window containing a gain exactly one direction of the
  replay order satisfies S (`arrow_unique`);
* the six conditions from birth admit a record that gains (`dawn_birth`, `dawn_gains`), so the
  arrow is not vacuous;
* persistence protects separation, single-valuedness and finiteness: if they hold from some
  replay on they held from birth (`persistence_protects`); completion F alone can arrive later
  (`F_not_hereditary`).
This links A0's replay order to a time direction; it does not give geometry, signature or the
spacetime orientation of L10 and L18, which remain stated.

**Exclusion (root of the exclusion half of L2).** At a replay:
* R holds exactly when no mark is carried by two possibilities (`R_iff_exclusion`);
* C holds exactly when no possibility carries two marks (`C_iff_single`);
* with C and F, the occupied marks number exactly the possibilities (`total_occupancy`).
So under R, C and F every mark is a two-state mode, empty or occupied once: the occupation
pattern of fermionic (or hard-core) modes. Which exchange sign the modes carry, fermionic −1 or
hard-core bosonic +1, is not fixed by A0; that half of L2 remains stated.
-/

namespace ToE.NativeLaws

open ToE.SixConditions

variable (s : System)

/-! ## The arrow -/

/-- Persistence read backwards: a mark carried at t + 1 was carried at t. -/
def SBackAt (t : Nat) : Prop := ∀ (x : s.Ω) (l : s.Λ), s.reg x l (t + 1) → s.reg x l t

theorem record_monotone (hS : Always (SAt s)) :
    ∀ k t (x : s.Ω) (l : s.Λ), s.reg x l t → s.reg x l (t + k) := by
  intro k
  induction k with
  | zero => intro t x l h; exact h
  | succ k ih => intro t x l h; exact hS (t + k) x l (ih t x l h)

theorem two_way_frozen (hS : Always (SAt s)) (hB : Always (SBackAt s)) :
    ∀ t (x : s.Ω) (l : s.Λ), s.reg x l t ↔ s.reg x l 0 := by
  intro t
  induction t with
  | zero => intro x l; exact Iff.rfl
  | succ t ih =>
    intro x l
    exact ⟨fun h => (ih x l).1 (hB t x l h), fun h => hS t x l ((ih x l).2 h)⟩

/-- The record on the window [0, T], read in reverse replay order. -/
def rev (T : Nat) : System where
  Ω := s.Ω
  Λ := s.Λ
  reg x l t := s.reg x l (T - t)

theorem growth_breaks_reversal (T t0 : Nat) (ht : t0 + 1 ≤ T) (x : s.Ω) (l : s.Λ)
    (hgain : ¬ s.reg x l t0 ∧ s.reg x l (t0 + 1)) :
    ¬ ∀ t, t < T → SAt (rev s T) t := by
  intro h
  have h2 := h (T - (t0 + 1)) (by omega) x l
  have h3 : s.reg x l (T - (T - (t0 + 1))) → s.reg x l (T - (T - (t0 + 1) + 1)) := h2
  have e1 : T - (T - (t0 + 1)) = t0 + 1 := by omega
  have e2 : T - (T - (t0 + 1) + 1) = t0 := by omega
  rw [e1, e2] at h3
  exact hgain.1 (h3 hgain.2)

/-- **The arrow.** With persistence, on any window containing a gain, the forward replay order
satisfies S and the reversed one does not. -/
theorem arrow_unique (hS : Always (SAt s)) (T t0 : Nat) (ht : t0 + 1 ≤ T) (x : s.Ω) (l : s.Λ)
    (hgain : ¬ s.reg x l t0 ∧ s.reg x l (t0 + 1)) :
    (∀ t, t < T → SAt s t) ∧ ¬ ∀ t, t < T → SAt (rev s T) t :=
  ⟨fun t _ => hS t, growth_breaks_reversal s T t0 ht x l hgain⟩

/-- A record that is empty at replay 0 and registers each possibility from replay 1 on. -/
abbrev dawn : System where
  Ω := Bool
  Λ := Bool
  reg x l t := 1 ≤ t ∧ l = x

theorem dawn_birth : PBirth dawn := by
  refine ⟨⟨true, false, by decide⟩, ?_, ?_, ?_, ⟨1, ?_⟩, ?_⟩
  · intro t a b l ha hb; exact ha.2.symm.trans hb.2
  · intro t; exact ⟨[true, false], fun x l _ => by cases l <;> simp⟩
  · intro t a l m hl hm; exact hl.2.trans hm.2.symm
  · intro x; exact ⟨x, le_refl 1, rfl⟩
  · intro t x l h; exact ⟨by have := h.1; omega, h.2⟩

theorem dawn_gains : ¬ dawn.reg true true 0 ∧ dawn.reg true true 1 :=
  ⟨fun h => by have := h.1; omega, ⟨le_refl 1, rfl⟩⟩

theorem dawn_arrow : ¬ ∀ t, t < 1 → SAt (rev dawn 1) t :=
  growth_breaks_reversal dawn 1 0 (le_refl 1) true true dawn_gains


/-! ## What persistence protects

Under persistence the record only grows, so a merge, a double mark or a mark in use, once
present, stays. Hence separation, single-valuedness and finiteness can only be kept, never
acquired: if they hold from some replay on, they held from birth. Completion F is the one
snapshot condition that can arrive later (`dawn`). -/

theorem R_hereditary (hS : Always (SAt s)) (t k : Nat) (h : RAt s (t + k)) : RAt s t :=
  fun x y l hx hy => h x y l (record_monotone s hS k t x l hx) (record_monotone s hS k t y l hy)

theorem C_hereditary (hS : Always (SAt s)) (t k : Nat) (h : CAt s (t + k)) : CAt s t :=
  fun x l m hl hm => h x l m (record_monotone s hS k t x l hl) (record_monotone s hS k t x m hm)

theorem A_hereditary (hS : Always (SAt s)) (t k : Nat) (h : AAt s (t + k)) : AAt s t := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun x l hx => hL x l (record_monotone s hS k t x l hx)⟩

/-- With persistence from birth, eventual separation, single-valuedness and finiteness are
separation, single-valuedness and finiteness from birth. -/
theorem persistence_protects (hS : Always (SAt s)) :
    (Eventually (RAt s) → Always (RAt s)) ∧ (Eventually (CAt s) → Always (CAt s)) ∧
      (Eventually (AAt s) → Always (AAt s)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨N, hN⟩ t
    exact R_hereditary s hS t N (hN (t + N) (Nat.le_add_left N t))
  · rintro ⟨N, hN⟩ t
    exact C_hereditary s hS t N (hN (t + N) (Nat.le_add_left N t))
  · rintro ⟨N, hN⟩ t
    exact A_hereditary s hS t N (hN (t + N) (Nat.le_add_left N t))

/-- Completion is not protected: `dawn` is complete from replay 1 but not at replay 0. -/
theorem F_not_hereditary : FAt dawn 1 ∧ ¬ FAt dawn 0 :=
  ⟨fun x => ⟨x, le_refl 1, rfl⟩, fun h => by
    obtain ⟨l, hl⟩ := h true
    exact absurd hl.1 (by decide)⟩

/-! ## Exclusion -/

open Classical in
/-- How many possibilities carry mark `l` at replay `t`. -/
noncomputable def occ [Fintype s.Ω] (l : s.Λ) (t : Nat) : Nat :=
  (Finset.univ.filter (fun x => s.reg x l t)).card

open Classical in
/-- How many marks possibility `x` carries at replay `t`. -/
noncomputable def marks [Fintype s.Λ] (x : s.Ω) (t : Nat) : Nat :=
  (Finset.univ.filter (fun l => s.reg x l t)).card

theorem R_iff_exclusion [Fintype s.Ω] (t : Nat) : RAt s t ↔ ∀ l, occ s l t ≤ 1 := by
  classical
  simp only [occ, Finset.card_le_one, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h l a ha b hb; exact h a b l ha hb
  · intro h a b l ha hb; exact h l a ha b hb

theorem C_iff_single [Fintype s.Λ] (t : Nat) : CAt s t ↔ ∀ x, marks s x t ≤ 1 := by
  classical
  simp only [marks, Finset.card_le_one, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h x l hl m hm; exact h x l m hl hm
  · intro h x l m hl hm; exact h x l hl m hm

theorem total_occupancy [Fintype s.Ω] [Fintype s.Λ] (t : Nat) (hC : CAt s t) (hF : FAt s t) :
    ∑ l, occ s l t = Fintype.card s.Ω := by
  classical
  have h1 : ∀ l, occ s l t = ∑ x, if s.reg x l t then 1 else 0 := by
    intro l
    simp only [occ, Finset.sum_boole, Nat.cast_id]
  have h2 : ∀ x, (∑ l, if s.reg x l t then 1 else 0) = 1 := by
    intro x
    obtain ⟨l0, hl0⟩ := hF x
    rw [Finset.sum_eq_single l0]
    · simp [hl0]
    · intro b _ hb
      rw [if_neg]
      intro hr
      exact hb (hC x b l0 hr hl0)
    · intro h; exact absurd (Finset.mem_univ l0) h
  rw [Finset.sum_congr rfl (fun l _ => h1 l), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun x _ => h2 x)]
  simp

/-- **Exclusion.** Under R, C and F at a replay, every mark is occupied at most once and the
occupied marks number exactly the possibilities. -/
theorem exclusion [Fintype s.Ω] [Fintype s.Λ] (t : Nat) (hR : RAt s t) (hC : CAt s t)
    (hF : FAt s t) :
    (∀ l, occ s l t ≤ 1) ∧ ∑ l, occ s l t = Fintype.card s.Ω :=
  ⟨(R_iff_exclusion s t).1 hR, total_occupancy s t hC hF⟩

end ToE.NativeLaws

#print axioms ToE.NativeLaws.two_way_frozen
#print axioms ToE.NativeLaws.arrow_unique
#print axioms ToE.NativeLaws.dawn_birth
#print axioms ToE.NativeLaws.dawn_arrow
#print axioms ToE.NativeLaws.persistence_protects
#print axioms ToE.NativeLaws.F_not_hereditary
#print axioms ToE.NativeLaws.R_iff_exclusion
#print axioms ToE.NativeLaws.C_iff_single
#print axioms ToE.NativeLaws.total_occupancy
#print axioms ToE.NativeLaws.exclusion
