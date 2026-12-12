import Mathlib
import SixConditions

/-!
# The replay state reaches a fixed point

The chain names its stages G → Δ₀ → κ → … → R_ω → re-entry but had no single object for one
replay. Here the replay state at step `t` is the set of registrations held then,
`state s t = {(x, l) | s.reg x l t}`.

* `state_monotone`: persistence (S at every step) makes the state grow monotonically.
* `replay_state_stabilises`: with finitely many possibilities and marks, the state stops
  changing after some replay `N`: it is a fixed point of the replay.
* `replay_fixed_point`: the stable state is carried to itself by every later replay.

This is return at the level of states. It is proved, not assumed. It does not give the
narrower re-entry `ρ : Λ → Ω` of `TauReentry` (marks becoming possibilities again), which
stays an explicit hypothesis there. It settles the GM first-run question for R_ω in the finite
branch, as the stable state with period one, whenever Ω and Λ are finite.

* `finite_of_small_change`: finiteness A follows from the small change Δ₀ (finitely many new
  registrations per replay) and completion F, so A need not be a premise.
* `completion_fixed_point`: with persistence and single-valued registration, the completed
  state is the fixed point, with no finiteness assumption at all.
-/

namespace ToE.ReplayFixed

open ToE.SixConditions

/-- The replay state: the registrations held at replay `t`. -/
def state (s : System) (t : Nat) : Set (s.Ω × s.Λ) := {p | s.reg p.1 p.2 t}

theorem state_monotone (s : System) (hS : Always (SAt s)) : Monotone (state s) :=
  monotone_nat_of_le_succ (fun t p hp => hS t _ _ hp)

/-- Persistence plus finite possibilities and marks: the replay state stabilises. -/
theorem replay_state_stabilises (s : System) [Finite s.Ω] [Finite s.Λ]
    (hS : Always (SAt s)) : ∃ N, ∀ n, N ≤ n → state s n = state s N := by
  obtain ⟨N, hN⟩ := (wellFoundedGT_iff_monotone_chain_condition.mp inferInstance)
    ⟨_, state_monotone s hS⟩
  exact ⟨N, fun n hn => (hN n hn).symm⟩

/-- The stable state is a fixed point: each later replay maps it to itself. -/
theorem replay_fixed_point (s : System) [Finite s.Ω] [Finite s.Λ]
    (hS : Always (SAt s)) : ∃ N, ∀ n, N ≤ n → state s (n + 1) = state s n := by
  obtain ⟨N, hN⟩ := replay_state_stabilises s hS
  exact ⟨N, fun n hn => (hN (n + 1) (Nat.le_succ_of_le hn)).trans (hN n hn).symm⟩

/-- Finiteness A from the small change Δ₀ and completion F: if the first state and every
replay's new registrations are finite, and every possibility is registered at some replay `N`,
then there are finitely many possibilities. -/
theorem finite_of_small_change (s : System) (h0 : (state s 0).Finite)
    (hstep : ∀ t, (state s (t + 1) \ state s t).Finite) (N : Nat) (hF : FAt s N) :
    Finite s.Ω := by
  have hfin : ∀ t, (state s t).Finite := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      refine ((hstep t).union ih).subset (fun p hp => ?_)
      by_cases h : s.reg p.1 p.2 t
      · exact Or.inr h
      · exact Or.inl ⟨hp, h⟩
  choose l hl using hF
  have := (hfin N).to_subtype
  exact Finite.of_injective (fun x => (⟨(x, l x), hl x⟩ : state s N))
    (fun a b h => congrArg (fun q => q.1.1) h)

/-- Completion is the fixed point: with persistence and single-valued registration, once every
possibility is registered (F at `N`) the state never changes again. No finiteness is needed. -/
theorem completion_fixed_point (s : System) (hS : Always (SAt s)) (hC : Always (CAt s))
    (N : Nat) (hF : FAt s N) : ∀ n, N ≤ n → state s n = state s N := by
  intro n hn
  apply le_antisymm
  · intro p hp
    obtain ⟨l, hl⟩ := hF p.1
    have hl' : s.reg p.1 l n := state_monotone s hS hn (show (p.1, l) ∈ state s N from hl)
    have he : p.2 = l := hC n p.1 p.2 l hp hl'
    show s.reg p.1 p.2 N
    rw [he]; exact hl
  · exact state_monotone s hS hn

end ToE.ReplayFixed
