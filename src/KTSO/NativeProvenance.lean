import KTSO.NativeRetained
import KTSO.GMFormalKernel.RepairProvenanceTwins

/-!
# Trace adequacy, N2 provenance and dependent attempts. Draft, not frozen.

* `op_not_state`: operational future equivalence does not imply retained-state
  future equivalence. The retained history observes both; the operational
  shadow alone is not adequate for Gate 2.
* N2: derivational provenance (how each retained state arose: lawful re-entry
  or residue of a named refused transition) is read from the history, with no
  ledger. `typed_provenance_needs_state` re-exports the kernel's
  RepairProvenanceTwins result: typed provenance is not recoverable from the
  operational shadow, so it must live in the retained state, where
  `stateFutureEq_preserves_readers` shows every reader of the state is
  preserved by retained-state equivalence.
* `DContinuation`: attempts may depend on the retained state (genesis
  `Σ s, A s`), as P17's genesis carrier `Σ r, Attempt r` requires. The
  non-dependent continuation is the constant special case.
-/

namespace GM.NativeProvenance

open GM.RetainedBurdenPipeline GM.NativeRetained

universe u

section Adequacy

def bCarrier : Stage → Type
  | .genesis => Bool × Unit
  | _ => Bool

/-- A pipeline that never refuses and keeps its retained state. -/
def keepPipeline : GM.RetainedBurdenPipeline.Pipeline.{0} where
  Carrier := bCarrier
  ktso := CanonicalExample.canonicalDag
  axis := CanonicalExample.canonicalAxis
  step
    | .deltaZero, g => some g.1
    | .kappa, x => some x
    | .burden, x => some x
    | .upsilon, x => some x
    | .tau, x => some x
    | .sigma, x => some x
    | .omega, x => some x
    | .recipient, x => some x
    | .reentry, x => some x

def keepResidue : (t : Transition) → keepPipeline.Carrier t.source → Bool
  | .deltaZero, g => g.1
  | .kappa, x => x
  | .burden, x => x
  | .upsilon, x => x
  | .tau, x => x
  | .sigma, x => x
  | .omega, x => x
  | .recipient, x => x
  | .reentry, x => x

def keepC : Continuation Bool Unit := ⟨keepPipeline, id, id, keepResidue⟩

theorem keep_history (s : Bool) (route : List Unit) :
    history keepC s route = route.map (fun _ => (none, s)) := by
  induction route with
  | nil => rfl
  | cons a route ih =>
      have hc : cycle keepC s a = (none, s) := rfl
      rw [history_cons, hc]
      simp [ih]

/-- Operational equivalence without retained-state equivalence. -/
theorem op_not_state :
    OpFutureEq keepC true false ∧ ¬ StateFutureEq keepC true false := by
  constructor
  · intro route
    simp [outcomes, keep_history]
  · intro h
    have h1 := h [()]
    simp [keep_history] at h1

end Adequacy

section Provenance

variable {S A P : Type u}

/-- Derivational provenance of each retained state along a route. -/
def provenance (C : Continuation S A) (s : S) (route : List A) : List (Option Transition) :=
  outcomes C s route

/-- Every reader of the retained state is preserved by retained-state
equivalence, so typed provenance carried in the state is observed. -/
theorem stateFutureEq_preserves_readers {C : Continuation S A} {s t : S}
    (h : StateFutureEq C s t) (reader : S → P) (route : List A) :
    (history C s route).map (reader ∘ Prod.snd) =
      (history C t route).map (reader ∘ Prod.snd) := by
  rw [h route]

/-- Kernel result: identical transitions, lawfulness and visible output do not
determine typed acceptance. -/
theorem typed_provenance_needs_state :
    (∀ state action,
      GM.RepairProvenanceTwins.transition GM.RepairProvenanceTwins.worldA state action =
        GM.RepairProvenanceTwins.transition GM.RepairProvenanceTwins.worldB state action) ∧
    GM.RepairProvenanceTwins.recipientAcceptsR GM.RepairProvenanceTwins.worldA ≠
      GM.RepairProvenanceTwins.recipientAcceptsR GM.RepairProvenanceTwins.worldB :=
  ⟨fun s a =>
    (GM.RepairProvenanceTwins.operational_shadow_does_not_determine_typed_acceptance.1 s a).1,
   GM.RepairProvenanceTwins.operational_shadow_does_not_determine_typed_acceptance.2⟩

end Provenance

section Dependent

/-- A continuation whose attempts may depend on the retained state. -/
structure DContinuation (S : Type u) (A : S → Type u) where
  P : GM.RetainedBurdenPipeline.Pipeline.{u}
  toGenesis : (Σ s, A s) → P.Carrier .genesis
  ofReborn : P.Carrier .reborn → S
  ofResidue : (t : Transition) → P.Carrier t.source → S

variable {S : Type u} {A : S → Type u}

def dcycle (C : DContinuation S A) (s : S) (a : A s) : Option Transition × S :=
  match runObservedWithReentry C.P (C.toGenesis ⟨s, a⟩) with
  | .lawful b => (none, C.ofReborn b)
  | .unlawful f => (some f.1, C.ofResidue f.1 f.2)

/-- History along a sequence of state-dependent attempt policies. -/
def dhistory (C : DContinuation S A) : S → List ((s : S) → A s) → List (Option Transition × S)
  | _, [] => []
  | s, p :: ps => dcycle C s (p s) :: dhistory C (dcycle C s (p s)).2 ps

def ofConst {S A : Type u} (C : Continuation S A) : DContinuation S (fun _ => A) :=
  ⟨C.P, fun g => C.toGenesis (g.1, g.2), C.ofReborn, C.ofResidue⟩

theorem dcycle_ofConst {S A : Type u} (C : Continuation S A) (s : S) (a : A) :
    dcycle (ofConst C) s a = cycle C s a := by
  unfold dcycle cycle ofConst
  dsimp only
  cases runObservedWithReentry C.P (C.toGenesis (s, a)) <;> rfl

end Dependent

end GM.NativeProvenance

#print axioms GM.NativeProvenance.op_not_state
#print axioms GM.NativeProvenance.stateFutureEq_preserves_readers
#print axioms GM.NativeProvenance.typed_provenance_needs_state
#print axioms GM.NativeProvenance.dcycle_ofConst
