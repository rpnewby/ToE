import KTSO.GMFormalKernel.GenerativePipelineExample
import Mathlib.Tactic

/-!
# Exact finite KTSO instance of the canonical generative pipeline

This file internalises the admitted 3 x 3 x 3 x 3 KTSO grammar family and its
sixteen Boolean starts.  The resulting 1,296 cases are evaluated by Lean's
kernel-backed native decision procedure.  The finite result is then connected
to `GenerativePipeline`: every lawful case has a certified re-entry path, and
every unlawful case retains the exact state after K, T and S at the failed O
interface.

The theorem is deliberately bounded.  It says nothing about grammars outside
this finite family and does not promote the scientific interpretation of the
family.
-/

namespace GM.FiniteKTSO

structure State where
  g : Bool
  r : Bool
  f : Bool
  theta : Bool
deriving DecidableEq, Repr, Fintype

inductive KRule where
  | toggleR
  | toggleGByTheta
  | toggleRByF
deriving DecidableEq, Repr

instance : Fintype KRule where
  elems := {.toggleR, .toggleGByTheta, .toggleRByF}
  complete value := by cases value <;> simp

inductive TRule where
  | toggleFByR
  | toggleFByG
  | toggleGByR
deriving DecidableEq, Repr

instance : Fintype TRule where
  elems := {.toggleFByR, .toggleFByG, .toggleGByR}
  complete value := by cases value <;> simp

inductive SRule where
  | toggleThetaByF
  | toggleThetaByR
  | thetaIsFEqualsG
deriving DecidableEq, Repr

instance : Fintype SRule where
  elems := {.toggleThetaByF, .toggleThetaByR, .thetaIsFEqualsG}
  complete value := by cases value <;> simp

inductive ORule where
  | toggleRByG
  | toggleGByF
  | toggleFByR
deriving DecidableEq, Repr

instance : Fintype ORule where
  elems := {.toggleRByG, .toggleGByF, .toggleFByR}
  complete value := by cases value <;> simp

structure Grammar where
  k : KRule
  t : TRule
  s : SRule
  o : ORule
deriving DecidableEq, Repr, Fintype

abbrev Case := Grammar × State

def applyK : KRule → State → State
  | .toggleR, state => { state with r := !state.r }
  | .toggleGByTheta, state => { state with g := xor state.g state.theta }
  | .toggleRByF, state => { state with r := xor state.r state.f }

def applyT : TRule → State → State
  | .toggleFByR, state => { state with f := xor state.f state.r }
  | .toggleFByG, state => { state with f := xor state.f state.g }
  | .toggleGByR, state => { state with g := xor state.g state.r }

def applyS : SRule → State → State
  | .toggleThetaByF, state => { state with theta := xor state.theta state.f }
  | .toggleThetaByR, state => { state with theta := xor state.theta state.r }
  | .thetaIsFEqualsG, state => { state with theta := state.f == state.g }

def applyO : ORule → State → State
  | .toggleRByG, state => { state with r := xor state.r state.g }
  | .toggleGByF, state => { state with g := xor state.g state.f }
  | .toggleFByR, state => { state with f := xor state.f state.r }

def afterK (case : Case) : State :=
  applyK case.1.k case.2

def afterT (case : Case) : State :=
  applyT case.1.t (afterK case)

/-- The exact retained prefix at the guarded O interface. -/
def retainedPrefix (case : Case) : State :=
  applyS case.1.s (afterT case)

def GateLawful (case : Case) : Prop :=
  (retainedPrefix case).theta = true

instance gateLawfulDecidable (case : Case) : Decidable (GateLawful case) := by
  unfold GateLawful
  infer_instance

def FirstAttemptFailure (case : Case) : Prop :=
  (retainedPrefix case).theta = false

instance firstAttemptFailureDecidable
    (case : Case) : Decidable (FirstAttemptFailure case) := by
  unfold FirstAttemptFailure
  infer_instance

def retainedCase (case : Case) : Case :=
  (case.1, retainedPrefix case)

def NextAttemptLawful (case : Case) : Prop :=
  GateLawful (retainedCase case)

instance nextAttemptLawfulDecidable
    (case : Case) : Decidable (NextAttemptLawful case) := by
  unfold NextAttemptLawful
  infer_instance

def nextState (case : Case) : State :=
  if GateLawful case then
    applyO case.1.o (retainedPrefix case)
  else retainedPrefix case

inductive Lawfulness where
  | lawful
  | unlawful
deriving DecidableEq, Repr

instance : Fintype Lawfulness where
  elems := {.lawful, .unlawful}
  complete value := by cases value <;> simp

def lawfulness (case : Case) : Lawfulness :=
  if GateLawful case then .lawful else .unlawful

def stateAfter : Nat → Grammar → State → State
  | 0, _, state => state
  | n + 1, grammar, state => stateAfter n grammar (nextState (grammar, state))

def futureTrace (grammar : Grammar) (state : State) (n : Nat) : Lawfulness :=
  lawfulness (grammar, stateAfter n grammar state)

def allGrammars : Finset Grammar := Finset.univ

def allStates : Finset State := Finset.univ

def allCases : Finset Case := Finset.univ

def firstFailureCount : Nat :=
  (allCases.filter FirstAttemptFailure).card

def nonidentityResidueCount : Nat :=
  (allCases.filter fun case =>
    FirstAttemptFailure case ∧ retainedPrefix case ≠ case.2).card

def nextAttemptLawfulFailureCount : Nat :=
  (allCases.filter fun case =>
    FirstAttemptFailure case ∧ NextAttemptLawful case).card

theorem grammar_count : allGrammars.card = 81 := by
  native_decide

theorem state_count : allStates.card = 16 := by
  native_decide

theorem case_count : allCases.card = 1296 := by
  native_decide

theorem first_failure_count : firstFailureCount = 648 := by
  native_decide

theorem nonidentity_residue_count : nonidentityResidueCount = 543 := by
  native_decide

theorem next_attempt_lawful_failure_count :
    nextAttemptLawfulFailureCount = 324 := by
  native_decide

theorem every_grammar_has_eight_failed_starts :
    ∀ grammar : Grammar,
      ((allStates.filter fun state =>
        FirstAttemptFailure (grammar, state)).card = 8) := by
  native_decide

theorem every_grammar_splits_failed_residues_four_four :
    ∀ grammar : Grammar,
      ((allStates.filter fun state =>
          FirstAttemptFailure (grammar, state) ∧
          NextAttemptLawful (grammar, state)).card = 4) ∧
      ((allStates.filter fun state =>
          FirstAttemptFailure (grammar, state) ∧
          ¬ NextAttemptLawful (grammar, state)).card = 4) := by
  native_decide

/-! ## Instantiation of the canonical generative pipeline -/

abbrev Pipeline :=
  GenerativePipeline Unit State State Nat Nat Nat
    State State State State State State

def pipeline (case : Case) : Pipeline where
  ktso := CanonicalExample.canonicalDag
  axis := CanonicalExample.canonicalAxis
  deltaZero := fun _ => some (afterK case)
  kappa := fun _ => some (afterT case)
  burden := fun _ => some (.known CanonicalExample.zeroFrontier)
  upsilon := fun _ => some (retainedPrefix case)
  tau := some
  sigma := some
  omega := some
  recipient := fun retained =>
    if retained.theta = true then some (applyO case.1.o retained) else none
  reentry := some

theorem run_eq_gate (case : Case) :
    (pipeline case).run () =
      if GateLawful case then
        some (applyO case.1.o (retainedPrefix case)) else none := by
  by_cases lawful : (retainedPrefix case).theta = true
  · simp [pipeline, GenerativePipeline.run, GenerativePipeline.runObserved,
      GateLawful, lawful]
  · simp [pipeline, GenerativePipeline.run, GenerativePipeline.runObserved,
      GateLawful, lawful]

theorem failure_iff_run_none (case : Case) :
    FirstAttemptFailure case ↔ (pipeline case).run () = none := by
  by_cases lawful : GateLawful case
  · constructor
    · intro failed
      unfold FirstAttemptFailure at failed
      unfold GateLawful at lawful
      simp_all
    · intro runNone
      rw [run_eq_gate] at runNone
      simp [lawful] at runNone
  · have failed : FirstAttemptFailure case := by
      unfold GateLawful at lawful
      unfold FirstAttemptFailure
      cases value : (retainedPrefix case).theta <;> simp_all
    constructor
    · intro _
      rw [run_eq_gate]
      simp [lawful]
    · intro _
      exact failed

theorem failed_case_retains_exact_prefix
    (case : Case) (failed : FirstAttemptFailure case) :
    (pipeline case).runObserved () =
      .unlawful (.recipient (retainedPrefix case)) := by
  have gateFalse : (retainedPrefix case).theta ≠ true := by
    simpa [FirstAttemptFailure] using failed
  simp [pipeline, GenerativePipeline.runObserved, gateFalse]

def witness (case : Case) (lawful : GateLawful case) :
    (pipeline case).Witness () (applyO case.1.o (retainedPrefix case)) where
  deltaZeroValue := afterK case
  kappaValue := afterT case
  burdenValue := .known CanonicalExample.zeroFrontier
  upsilonValue := retainedPrefix case
  tauValue := retainedPrefix case
  sigmaValue := retainedPrefix case
  omegaValue := retainedPrefix case
  deltaZero_eq := rfl
  kappa_eq := rfl
  burden_eq := rfl
  upsilon_eq := rfl
  tau_eq := rfl
  sigma_eq := rfl
  omega_eq := rfl
  recipient_eq := by simp [pipeline, GateLawful] at lawful ⊢; exact lawful

def certifiedPath (case : Case) (lawful : GateLawful case) :
    (pipeline case).CertifiedPath ()
      (applyO case.1.o (retainedPrefix case)) where
  witness := witness case lawful
  burdenCertificate := CanonicalExample.zeroBurdenCertificate

def genesisFuture (case : Case) (_ : Unit) : Nat → Lawfulness :=
  futureTrace case.1 (applyO case.1.o (retainedPrefix case))

def rebornFuture (case : Case) (state : State) : Nat → Lawfulness :=
  futureTrace case.1 state

theorem reentryContract (case : Case) :
    GenerativePipeline.ReentryContract
      (pipeline case) (genesisFuture case) (rebornFuture case) where
  preserves_trace := by
    intro genesis recipient reborn runEq reentryEq
    have rebornEq : reborn = recipient := by
      have equality := reentryEq
      simp [pipeline] at equality
      exact equality.symm
    subst reborn
    cases gate : (retainedPrefix case).theta <;>
      simp [pipeline, GenerativePipeline.run, GenerativePipeline.runObserved,
        gate] at runEq
    subst recipient
    rfl

theorem lawful_case_is_certified_by_master_theorem
    (case : Case) (lawful : GateLawful case) :
    (pipeline case).run () =
        some (applyO case.1.o (retainedPrefix case)) ∧
      (pipeline case).runWithReentry () =
        some (applyO case.1.o (retainedPrefix case)) ∧
      rebornFuture case (applyO case.1.o (retainedPrefix case)) =
        genesisFuture case () ∧
      ∃ frontier,
        (certifiedPath case lawful).witness.burdenValue =
          BurdenProfile.known frontier ∧
        frontier.carrier = minimalBurdenSet
          (certifiedPath case lawful).burdenCertificate.feasible := by
  exact GenerativePipeline.certified_pipeline_reentry_sound
    (reentryContract case) (certifiedPath case lawful) rfl

theorem every_case_has_exact_pipeline_disposition :
    ∀ case : Case,
      (FirstAttemptFailure case ∧
        (pipeline case).runObserved () =
          .unlawful (.recipient (retainedPrefix case))) ∨
      (∃ _lawful : GateLawful case,
        (pipeline case).runWithReentry () =
          some (applyO case.1.o (retainedPrefix case))) := by
  intro case
  cases gate : (retainedPrefix case).theta
  · left
    have failed : FirstAttemptFailure case := by
      simpa [FirstAttemptFailure] using gate
    exact ⟨failed, failed_case_retains_exact_prefix case failed⟩
  · right
    have lawful : GateLawful case := by
      simpa [GateLawful] using gate
    exact ⟨lawful, (lawful_case_is_certified_by_master_theorem case lawful).2.1⟩

theorem exact_1296_pipeline_census :
    allGrammars.card = 81 ∧
      allStates.card = 16 ∧
      allCases.card = 1296 ∧
      firstFailureCount = 648 ∧
      nonidentityResidueCount = 543 ∧
      nextAttemptLawfulFailureCount = 324 := by
  exact ⟨grammar_count, state_count, case_count, first_failure_count,
    nonidentity_residue_count, next_attempt_lawful_failure_count⟩

end GM.FiniteKTSO
