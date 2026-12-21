import KTSO.NativeLaws

/-!
# Native continuation (N1) and derived future trace (D6). Draft, not frozen.

Proposed axiom A7 (continuation). A genesis is a retained state together with
an exogenous attempted step, and the re-entry target is again a retained state:
the kernel axis `G → … → R_ω → G′` re-enters a genesis. Native sources for the
route reading of the future: `GMFormalKernel.TypedReentryFuture` (futures as
lawfulness of attempted routes from a retained state) and
`GMFormalKernel.FiniteKTSO` (`nextState`, `stateAfter`, `futureTrace`).

The continuation is not a new function on the pipeline. Given a state and an
attempt, the successor is whatever the pipeline itself returns, so it is unique
when it exists, may be refused at any phase including re-entry, and branches
only through the choice of attempt.

The future trace is derived from repeated cycles and records completion or the
cycle index and phase of the first refusal. A5 and A6 are then theorems for
every such pipeline.
-/

namespace GM.NativeContinuation

open GenerativePipeline GM.NativeLaws

universe u

section Derived

variable {S A DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient : Type u}
  [PartialOrder M] [PartialOrder X] [PartialOrder E]

/-- A7: genesis is a retained state with an attempted step; re-entry returns a
retained state. -/
abbrev EndoPipeline (S A DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient : Type u)
    [LE M] [LE X] [LE E] :=
  GenerativePipeline (S × A) DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient S

/-- Observation of a route: completed, or refused at a cycle index and phase. -/
inductive Obs where
  | done
  | refused (cycle : Nat) (stage : FailureStage)
  deriving DecidableEq

def Obs.shift : Obs → Obs
  | .done => .done
  | .refused i st => .refused (i + 1) st

/-- One native cycle from a retained state under an attempted step. -/
def cycle (P : EndoPipeline S A DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient)
    (s : S) (a : A) : Except FailureStage S :=
  match P.runObservedWithReentry (s, a) with
  | .lawful s' => .ok s'
  | .unlawful r => .error r.stage

/-- The derived future trace: repeated native cycles along a route of attempts. -/
def trace (P : EndoPipeline S A DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient) :
    S → List A → Obs
  | _, [] => .done
  | s, a :: route =>
      match cycle P s a with
      | .error st => .refused 0 st
      | .ok s' => (trace P s' route).shift

/-- The future of a genesis is the future after its own cycle. -/
def genesisTrace (P : EndoPipeline S A DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient)
    (g : S × A) : List A → Obs :=
  match cycle P g.1 g.2 with
  | .ok s' => trace P s'
  | .error st => fun _ => .refused 0 st

variable {P : EndoPipeline S A DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient}

theorem cycle_of_run {s : S} {a : A} {r : Recipient} {s' : S}
    (runEq : P.run (s, a) = some r) (reEq : P.reentry r = some s') :
    cycle P s a = .ok s' := by
  have obs := (run_eq_some_iff_observed_lawful P (s, a) r).1 runEq
  simp [cycle, runObservedWithReentry, obs, reEq]

theorem cycle_of_run_refused {s : S} {a : A} {r : Recipient}
    (runEq : P.run (s, a) = some r) (reEq : P.reentry r = none) :
    cycle P s a = .error .reentry := by
  have obs := (run_eq_some_iff_observed_lawful P (s, a) r).1 runEq
  simp [cycle, runObservedWithReentry, obs, reEq, FailureResidue.stage]

/-- The continuation is unique when it exists. -/
theorem continuation_unique {s : S} {a : A} {s₁ s₂ : S}
    (h₁ : cycle P s a = .ok s₁) (h₂ : cycle P s a = .ok s₂) : s₁ = s₂ := by
  rw [h₁] at h₂
  cases h₂
  rfl

/-- A6 is derived: re-entry preserves the derived future. -/
theorem derived_reentry : ReentryContract P (genesisTrace P) (trace P) where
  preserves_trace := by
    intro g r s' runEq reEq
    obtain ⟨s, a⟩ := g
    simp [genesisTrace, cycle_of_run runEq reEq]

/-- A5 is derived: lawful genesis states with the same recipient have the same
derived future. -/
theorem derived_futureAdequate : P.LawfulFutureAdequate (genesisTrace P) := by
  intro g h r gRun hRun
  obtain ⟨s, a⟩ := g
  obtain ⟨t, b⟩ := h
  cases hre : P.reentry r with
  | none =>
      simp [genesisTrace, cycle_of_run_refused gRun hre, cycle_of_run_refused hRun hre]
  | some s' =>
      simp [genesisTrace, cycle_of_run gRun hre, cycle_of_run hRun hre]

/-- Every continuation pipeline satisfies the native laws with its derived
trace. A5 and A6 move from Layer 1 to Layer 2. -/
theorem native_laws_derived : NativeLaws P (genesisTrace P) (trace P) :=
  ⟨derived_futureAdequate, derived_reentry⟩

end Derived

section Examples

/-- A pipeline whose κ phase refuses the retained state `false`. -/
def gate : EndoPipeline Bool Unit Bool Bool Nat Nat Nat Bool Bool Bool Bool Bool where
  ktso := CanonicalExample.canonicalDag
  axis := CanonicalExample.canonicalAxis
  deltaZero := fun g => some g.1
  kappa := fun b => if b then some b else none
  burden := fun _ => some BurdenProfile.unknown
  upsilon := fun _ => some true
  tau := some
  sigma := some
  omega := some
  recipient := some
  reentry := some

/-- The derived trace is not constant in general: it separates states that the
dynamics separate. -/
theorem gate_trace_distinguishes : trace gate true ≠ trace gate false := by
  intro h
  have h1 := congrFun h [()]
  exact absurd h1 (by decide)

/-- A pipeline that never refuses. -/
def static : EndoPipeline Bool Unit Bool Bool Nat Nat Nat Bool Bool Bool Bool Bool where
  ktso := CanonicalExample.canonicalDag
  axis := CanonicalExample.canonicalAxis
  deltaZero := fun g => some g.1
  kappa := some
  burden := fun _ => some BurdenProfile.unknown
  upsilon := fun _ => some true
  tau := some
  sigma := some
  omega := some
  recipient := some
  reentry := some

/-- A constant trace is legitimate when the dynamics are static: here it is
derived, not chosen. -/
theorem static_trace_constant (s : Bool) (route : List Unit) :
    trace static s route = .done := by
  induction route generalizing s with
  | nil => rfl
  | cons a route ih =>
      have hc : cycle static s a = .ok true := rfl
      simp [trace, hc, ih, Obs.shift]

end Examples

end GM.NativeContinuation

#print axioms GM.NativeContinuation.native_laws_derived
#print axioms GM.NativeContinuation.continuation_unique
#print axioms GM.NativeContinuation.gate_trace_distinguishes
#print axioms GM.NativeContinuation.static_trace_constant
