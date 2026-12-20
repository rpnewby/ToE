import Mathlib.Tactic

/-!
# Repair-provenance twins

This file formalises the finite counterexample in which two worlds have the
same transition, lawfulness, refusal and visible-output shadow, while a typed
recipient context distinguishes the provenance of the successful repair.
-/

namespace GM.RepairProvenanceTwins

inductive State
  | s0
  | s1
  deriving DecidableEq, Repr

inductive Action
  | repair
  | use
  deriving DecidableEq, Repr

inductive Provenance
  | rCertificate
  | thetaPermission
  deriving DecidableEq, Repr

structure World where
  provenance : Provenance
  deriving DecidableEq, Repr

def worldA : World := ⟨.rCertificate⟩

def worldB : World := ⟨.thetaPermission⟩

def transition (_world : World) : State → Action → Option State
  | .s0, .repair => some .s1
  | .s1, .repair => some .s1
  | .s0, .use => none
  | .s1, .use => some .s1

def lawful (world : World) (state : State) (action : Action) : Bool :=
  (transition world state action).isSome

def visible (_world : World) (_state : State) : Unit := ()

def run : World → State → List Action → Option State
  | _, state, [] => some state
  | world, state, action :: actions =>
      match transition world state action with
      | none => none
      | some next => run world next actions

def lawfulTrace : World → State → List Action → List Bool
  | _, _, [] => []
  | world, state, action :: actions =>
      let allowed := lawful world state action
      allowed ::
        match transition world state action with
        | none => []
        | some next => lawfulTrace world next actions

theorem transition_shadow_equal (state : State) (action : Action) :
    transition worldA state action = transition worldB state action := by
  cases state <;> cases action <;> rfl

theorem lawfulness_shadow_equal (state : State) (action : Action) :
    lawful worldA state action = lawful worldB state action := by
  simp [lawful, transition_shadow_equal]

theorem visible_shadow_equal (state : State) :
    visible worldA state = visible worldB state := by
  rfl

theorem every_finite_run_shadow_equal (state : State) (actions : List Action) :
    run worldA state actions = run worldB state actions := by
  induction actions generalizing state with
  | nil => rfl
  | cons action actions ih =>
      cases state <;> cases action <;> simp [run, transition, ih]

theorem every_finite_lawfulness_trace_equal
    (state : State) (actions : List Action) :
    lawfulTrace worldA state actions = lawfulTrace worldB state actions := by
  induction actions generalizing state with
  | nil => rfl
  | cons action actions ih =>
      cases state <;> cases action <;> simp [lawfulTrace, lawful, transition, ih]

def recipientAcceptsR (world : World) : Bool :=
  decide (world.provenance = .rCertificate)

theorem typed_recipient_distinguishes :
    recipientAcceptsR worldA = true ∧ recipientAcceptsR worldB = false := by
  decide

theorem operational_shadow_does_not_determine_typed_acceptance :
    (∀ state action,
      transition worldA state action = transition worldB state action ∧
      lawful worldA state action = lawful worldB state action ∧
      visible worldA state = visible worldB state) ∧
    recipientAcceptsR worldA ≠ recipientAcceptsR worldB := by
  constructor
  · intro state action
    exact ⟨transition_shadow_equal state action,
      lawfulness_shadow_equal state action, visible_shadow_equal state⟩
  · decide

end GM.RepairProvenanceTwins
