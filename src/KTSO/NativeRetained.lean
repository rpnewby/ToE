import KTSO.RetainedBurdenPipeline
import KTSO.NativeAdequacy

/-!
# N1 on the retained-state interface, with residue continuation. Draft.

Interface: `GM.RetainedBurdenPipeline.Pipeline` (P17-free; imports only the
kernel GenerativePipeline and Mathlib). Its stage-indexed carriers keep the
full state through the burden checkpoint.

Premises, all explicit and none claimed canonical (see
`NativeAdequacy.restart_not_determined`):

* A7a `toGenesis`: a retained state with an attempted step is a genesis.
* A7b `ofReborn`: a reborn object becomes the next retained state.
* A7c `ofResidue`: the retained checkpoint of a refused transition becomes the
  next retained state (FiniteKTSO's native behaviour; kernel A3).

The history records, for every cycle, the refused transition if any and the
resulting retained state. It observes operational outcome and retained state
together.
-/

namespace GM.NativeRetained

open GM.RetainedBurdenPipeline

universe u

/-- A retained-state continuation structure on a pipeline. -/
structure Continuation (S A : Type u) where
  P : Pipeline.{u}
  toGenesis : S × A → P.Carrier .genesis
  ofReborn : P.Carrier .reborn → S
  ofResidue : (t : Transition) → P.Carrier t.source → S

variable {S A : Type u}

/-- One cycle: the refused transition, if any, and the next retained state. -/
def cycle (C : Continuation S A) (s : S) (a : A) : Option Transition × S :=
  match runObservedWithReentry C.P (C.toGenesis (s, a)) with
  | .lawful b => (none, C.ofReborn b)
  | .unlawful f => (some f.1, C.ofResidue f.1 f.2)

/-- The retained history along a route of attempts. -/
def history (C : Continuation S A) : S → List A → List (Option Transition × S)
  | _, [] => []
  | s, a :: route => cycle C s a :: history C (cycle C s a).2 route

/-- The operational shadow of the history. -/
def outcomes (C : Continuation S A) (s : S) (route : List A) : List (Option Transition) :=
  (history C s route).map Prod.fst

/-- Retained-state future equivalence. -/
def StateFutureEq (C : Continuation S A) (s t : S) : Prop :=
  ∀ route, history C s route = history C t route

/-- Operational future equivalence. -/
def OpFutureEq (C : Continuation S A) (s t : S) : Prop :=
  ∀ route, outcomes C s route = outcomes C t route

theorem stateFutureEq_imp_op {C : Continuation S A} {s t : S}
    (h : StateFutureEq C s t) : OpFutureEq C s t := by
  intro route
  simp [outcomes, h route]

/-- Re-entry and residue continuation compose: the history after one cycle is
the history from the retained state that cycle produced. -/
theorem history_cons (C : Continuation S A) (s : S) (a : A) (route : List A) :
    history C s (a :: route) = cycle C s a :: history C (cycle C s a).2 route := rfl

/-- A5 analogue: retained states with equal futures stay equal after every
attempted step. -/
theorem stateFutureEq_step {C : Continuation S A} {s t : S}
    (h : StateFutureEq C s t) (a : A) :
    StateFutureEq C (cycle C s a).2 (cycle C t a).2 := by
  intro route
  have h' := h (a :: route)
  simp only [history_cons, List.cons.injEq] at h'
  exact h'.2

section Finite

open GM.FiniteKTSO

/-- Stage carriers for the finite KTSO family on the retained interface. -/
def fCarrier : Stage → Type
  | .genesis => State × Unit
  | _ => State

/-- FiniteKTSO on the retained interface: K at Δ₀, T at κ, the burden
checkpoint retains the state, S at Υ, the gate and O at the recipient. -/
def finitePipeline (gr : Grammar) : GM.RetainedBurdenPipeline.Pipeline.{0} where
  Carrier := fCarrier
  ktso := CanonicalExample.canonicalDag
  axis := CanonicalExample.canonicalAxis
  step
    | .deltaZero, g => some (applyK gr.k g.1)
    | .kappa, x => some (applyT gr.t x)
    | .burden, x => some x
    | .upsilon, x => some (applyS gr.s x)
    | .tau, x => some x
    | .sigma, x => some x
    | .omega, x => some x
    | .recipient, x => if x.theta = true then some (applyO gr.o x) else none
    | .reentry, x => some x

def finiteResidue (gr : Grammar) : (t : Transition) → (finitePipeline gr).Carrier t.source → State
  | .deltaZero, g => g.1
  | .kappa, x => x
  | .burden, x => x
  | .upsilon, x => x
  | .tau, x => x
  | .sigma, x => x
  | .omega, x => x
  | .recipient, x => x
  | .reentry, x => x

def finiteC (gr : Grammar) : Continuation State Unit where
  P := finitePipeline gr
  toGenesis := id
  ofReborn := id
  ofResidue := finiteResidue gr

/-- One retained cycle is FiniteKTSO's own native step. -/
theorem finite_cycle :
    ∀ gr : Grammar, ∀ s : State,
      cycle (finiteC gr) s () =
        (if GateLawful (gr, s) then none else some .recipient, nextState (gr, s)) := by
  intro gr s
  rcases gr with ⟨k, t, sr, o⟩
  rcases s with ⟨g, r, f, θ⟩
  cases k <;> cases t <;> cases sr <;> cases o <;>
    cases g <;> cases r <;> cases f <;> cases θ <;>
    first
      | rfl
      | decide

theorem finite_next (gr : Grammar) (s : State) :
    (cycle (finiteC gr) s ()).2 = nextState (gr, s) := by
  rw [finite_cycle]

theorem finite_base :
    ∀ gr : Grammar, ∀ s : State,
      ((history (finiteC gr) s [()])[0]?.map Prod.fst = some none ↔
        futureTrace gr s 0 = .lawful) := by
  intro gr s
  rcases gr with ⟨k, t, sr, o⟩
  rcases s with ⟨g, r, f, θ⟩
  cases k <;> cases t <;> cases sr <;> cases o <;>
    cases g <;> cases r <;> cases f <;> cases θ <;>
    decide

/-- Replay: at every depth the retained history reports a lawful cycle exactly
when FiniteKTSO's native futureTrace does. -/
theorem finite_replay (gr : Grammar) :
    ∀ n s, ((history (finiteC gr) s (List.replicate (n + 1) ()))[n]?.map Prod.fst = some none ↔
      futureTrace gr s n = .lawful) := by
  intro n
  induction n with
  | zero => intro s; exact finite_base gr s
  | succ n ih =>
      intro s
      have key : futureTrace gr s (n + 1) = futureTrace gr (nextState (gr, s)) n := rfl
      rw [key, ← ih (nextState (gr, s)), ← finite_next gr s]
      exact Iff.rfl

end Finite

end GM.NativeRetained

#print axioms GM.NativeRetained.stateFutureEq_step
#print axioms GM.NativeRetained.finite_cycle
#print axioms GM.NativeRetained.finite_replay
