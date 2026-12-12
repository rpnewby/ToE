import SixConditions

/-!
# Closure is absorbing, from the six conditions (RTP_C0_CLOSURE)

The owner ruling of 7 December 2026 typed C₀ as the closure event. This file replaces the ruling by
a theorem on the registration relation of `SixConditions.lean`.

* `complete_absorbing`: with persistence S and single-valuedness C at every replay, once the record
  is complete (F at replay N) it never changes again: for every t ≥ N and every x, l,
  `reg x l t ↔ reg x l N`. Completion is a closure event, and the closed state is absorbing.
* `absorbing_needs_C`: without C a complete record can keep changing (S always, F at 0, C fails).
* `absorbing_needs_S`: without S a complete record can keep changing (C and F always, S fails).

Reading. The closure event is the onset of F (the one condition that can arrive late,
`F_not_hereditary`), and the condition that makes it absorbing is C, given S. So "C₀ closes the
history" is a theorem: C is exactly what stops a complete record from changing. It also settles the
no-change reading of the P17 law (REC_C07): after closure there is no further move, so K₀ is
absorbing, without citing the Canon typing of ω-realisation.
-/

namespace ToE.Closure

open ToE.SixConditions

variable (s : System)

theorem persist_from (hS : Always (SAt s)) {N : Nat} :
    ∀ k x l, s.reg x l N → s.reg x l (N + k) := by
  intro k
  induction k with
  | zero => intro x l h; simpa using h
  | succ k ih => intro x l h; exact hS (N + k) x l (ih x l h)

theorem complete_absorbing (hS : Always (SAt s)) (hC : Always (CAt s)) {N : Nat} (hF : FAt s N) :
    ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ s.reg x l N := by
  intro t ht x l
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  constructor
  · intro h
    obtain ⟨m, hm⟩ := hF x
    have hmt := persist_from s hS k x m hm
    have : l = m := hC (N + k) x l m h hmt
    subst this; exact hm
  · intro h; exact persist_from s hS k x l h

/-- Marks accumulate: `reg () l t ↔ l ≤ t`. -/
abbrev accumulating : System := ⟨Unit, Nat, fun _ l t => l ≤ t⟩

theorem absorbing_needs_C :
    Always (SAt accumulating) ∧ FAt accumulating 0 ∧ ¬ CAt accumulating 1 ∧
      ¬ (accumulating.reg () 1 1 ↔ accumulating.reg () 1 0) := by
  refine ⟨fun t _ l h => Nat.le_succ_of_le h, fun _ => ⟨0, Nat.le_refl 0⟩, ?_, ?_⟩
  · intro h
    have := h () 0 1 (Nat.zero_le 1) (Nat.le_refl 1)
    exact absurd this (by decide)
  · intro h
    have := h.1 (Nat.le_refl 1)
    exact absurd this (by decide)

/-- The mark moves each replay: `reg () l t ↔ l = t`. -/
abbrev moving : System := ⟨Unit, Nat, fun _ l t => l = t⟩

theorem absorbing_needs_S :
    Always (CAt moving) ∧ Always (FAt moving) ∧ ¬ SAt moving 0 ∧
      ¬ (moving.reg () 1 1 ↔ moving.reg () 1 0) := by
  refine ⟨fun t _ l m hl hm => hl.trans hm.symm, fun t _ => ⟨t, rfl⟩, ?_, ?_⟩
  · intro h
    have := h () 0 rfl
    exact absurd this (by decide)
  · intro h
    have := h.1 rfl
    exact absurd this (by decide)

end ToE.Closure
