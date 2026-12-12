import Mathlib
import SixConditions
import Closure

/-!
# The generator texts and the six formal conditions

Three sources describe the six generators: the EKOS ToE records, the GM meanings (owner note,
20 Oct 2026) and the formal conditions of `SixConditions.lean`. Their letters disagree (GM calls
continuation F₀ and fixed-point selection S₀; the formal file calls persistence S and completion
F). This file states each generator text as its own predicate, written without the formal letters,
and proves which formal condition it is. So the correspondence is proved, not ruled.

* `continuation_iff_persistence`: "ordered lawful continuation" (GM F₀; ToE S₀ "fixation"): what
  is registered stays registered at every later replay. Equivalent to persistence at every replay.
* `terminal_form_of_completion`: "terminal realised form / unique fixed-point selection"
  (ToE F₀, GM S₀, ToE S₀ "retains one survivor"): with persistence and single-valuedness, completion
  at a replay yields a total registration that is a fixed point of the replay step from then on.
* `completion_of_terminal_form`: conversely, a total fixed point is completion at a replay.
* `terminal_form_unique`: the fixed point is unique: two fixed points agree.
* `recoverable_iff_separation`: "replay and recoverability" (ToE R₀): given a functional total
  registration at a replay, possibilities can be recovered from their marks exactly when
  registration separates.
* `single_valued_compose`: "containment and composability" (ToE C₀): single-valued registrations
  compose to single-valued registrations; a relation that is not single-valued need not.

Consequence. Every theorem of the formal files is about the six predicates, not their letters.
Both the GM and the ToE letterings name the same predicates, so no theorem changes. Only the
names in `RoleSplit.role_split` change: under the GM letters the cross-replay condition is F₀
(continuation) and the selector role is carried by completion, named S₀.

Not covered here (see PREMISES): the ToE Ω₀ text gives a continuing domain, not two
possibilities, and the ToE A₀ text ("directed difference") is a consequence of persistence
(`NativeLaws.arrow_unique`), not the finite grain. The GM texts for Ω₀ and A₀ match O and A.
-/

namespace ToE.GeneratorCorrespondence

open ToE.SixConditions

variable (s : System)

/-- Ordered continuation, stated without the formal letters. -/
def Continuation : Prop := ∀ (x : s.Ω) (l : s.Λ) (t t2 : Nat), t ≤ t2 → s.reg x l t → s.reg x l t2

theorem continuation_iff_persistence : Continuation s ↔ Always (SAt s) := by
  constructor
  · intro h t x l hx; exact h x l t (t + 1) (Nat.le_succ t) hx
  · intro h x l t t2 htt hx
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le htt
    rw [hk]
    exact ToE.Closure.persist_from s h (N := t) k x l hx

/-- A terminal realised form: from replay N the registration is total and never changes. -/
def TerminalForm (N : Nat) : Prop :=
  (∀ x : s.Ω, ∃ l, s.reg x l N) ∧ ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ s.reg x l N

theorem terminal_form_of_completion (hS : Always (SAt s)) (hC : Always (CAt s)) {N : Nat}
    (hF : FAt s N) : TerminalForm s N :=
  ⟨hF, ToE.Closure.complete_absorbing s hS hC hF⟩

theorem completion_of_terminal_form {N : Nat} (h : TerminalForm s N) : FAt s N := h.1

theorem terminal_form_unique {N M : Nat} (hN : TerminalForm s N) (hM : TerminalForm s M) :
    ∀ x l, s.reg x l N ↔ s.reg x l M := by
  intro x l
  have h1 := hN.2 (max N M) (le_max_left N M) x l
  have h2 := hM.2 (max N M) (le_max_right N M) x l
  exact h1.symm.trans h2

/-- Recoverability at replay t: a decoder from marks returns every registered possibility. -/
def Recoverable (t : Nat) : Prop := ∃ d : s.Λ → s.Ω, ∀ x l, s.reg x l t → d l = x

theorem recoverable_iff_separation [Nonempty s.Ω] (t : Nat) : Recoverable s t ↔ RAt s t := by
  classical
  constructor
  · rintro ⟨d, hd⟩ x y l hx hy; rw [← hd x l hx, hd y l hy]
  · intro hR
    refine ⟨fun l => if h : ∃ x, s.reg x l t then Classical.choose h else Classical.arbitrary _, ?_⟩
    intro x l hx
    have h : ∃ x, s.reg x l t := ⟨x, hx⟩
    simp only [h, dite_true]
    exact hR _ _ l (Classical.choose_spec h) hx

/-- Single-valued relations compose. -/
theorem single_valued_compose {α β γ : Type} (r : α → β → Prop) (q : β → γ → Prop)
    (hr : ∀ a b b2, r a b → r a b2 → b = b2) (hq : ∀ b c c2, q b c → q b c2 → c = c2) :
    ∀ (a : α) (c c2 : γ), (∃ b, r a b ∧ q b c) → (∃ b, r a b ∧ q b c2) → c = c2 := by
  rintro a c c2 ⟨b, hb, hc⟩ ⟨b2, hb2, hc2⟩
  have hbb := hr a b b2 hb hb2
  rw [← hbb] at hc2
  exact hq b c c2 hc hc2

/-- Without single-valuedness composition can fail to be single-valued. -/
theorem compose_needs_single_valued :
    ∃ (r : Unit → Bool → Prop) (q : Bool → Bool → Prop),
      (∀ (b c c2 : Bool), q b c → q b c2 → c = c2) ∧
        ¬ (∀ (a : Unit) (c c2 : Bool), (∃ b, r a b ∧ q b c) → (∃ b, r a b ∧ q b c2) → c = c2) := by
  refine ⟨fun _ _ => True, fun b c => c = b, fun b c c2 h1 h2 => h1.trans h2.symm, ?_⟩
  intro h
  have := h () true false ⟨true, trivial, rfl⟩ ⟨false, trivial, rfl⟩
  exact absurd this (by decide)

end ToE.GeneratorCorrespondence
