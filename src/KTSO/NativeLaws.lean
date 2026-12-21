import KTSO.GMFormalKernel.FiniteKTSO

/-!
# Native law specification for KTSO carriers (Gate 1 draft, not frozen)

Layer 1 native axioms over the kernel interface `GM.GenerativePipeline`.

* A1 to A4 are carried by the interface type itself: the genesis-relative
  acyclic axis (`ktso`, `axis`), every phase partial with no prescribed
  refusal location, the retained first-failure residue (`runObserved`), and
  the non-scalar burden profile (known frontier or unknown).
* A5 (future adequacy) and A6 (re-entry preserves the declared future trace)
  are the fields of `NativeLaws`, stated relative to declared future traces.

No P17 module is imported. No burden value, Upsilon norm, marginal, refusal
location, gauge group, dimension or signature is required.

`laws_of_constant_trace` records a limit of this draft: with a constant
declared trace every pipeline satisfies A5 and A6, so the trace must be fixed
natively rather than chosen. `laws_constrain` shows that with a non-constant
trace the laws do exclude some pipelines.
-/

namespace GM.NativeLaws

open GenerativePipeline

universe u

section Laws

variable {Genesis DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient Reborn
  Future : Type u}
  [PartialOrder M] [PartialOrder X] [PartialOrder E]

/-- Layer 1 laws A5 and A6 for a kernel pipeline and declared future traces. -/
structure NativeLaws
    (P : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn)
    (genesisTrace : Genesis → Future) (rebornTrace : Reborn → Future) : Prop where
  futureAdequate : P.LawfulFutureAdequate genesisTrace
  reentry : ReentryContract P genesisTrace rebornTrace

/-- A6 as a usable consequence. -/
theorem reentry_preserves_future
    {P : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn}
    {genesisTrace : Genesis → Future} {rebornTrace : Reborn → Future}
    (laws : NativeLaws P genesisTrace rebornTrace)
    {genesis : Genesis} {recipient : Recipient} {reborn : Reborn}
    (runEq : P.run genesis = some recipient)
    (reentryEq : P.reentry recipient = some reborn) :
    rebornTrace reborn = genesisTrace genesis :=
  laws.reentry.preserves_trace runEq reentryEq

/-- Vacuity warning: a constant declared trace makes A5 and A6 hold for every
pipeline. The future trace must be natively determined, not chosen. -/
theorem laws_of_constant_trace
    (P : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn)
    (c : Future) :
    NativeLaws P (fun _ => c) (fun _ => c) :=
  ⟨fun _ _ _ _ _ => rfl, ⟨fun _ _ _ _ _ => rfl⟩⟩

end Laws

section Witness

open GM.FiniteKTSO

/-- Non-vacuity: every case of the P17-free finite KTSO family satisfies the
laws with its own native future trace. -/
theorem finiteKTSO_satisfies (case : Case) :
    NativeLaws (pipeline case) (genesisFuture case) (rebornFuture case) :=
  ⟨fun left right _ _ _ => by cases left; cases right; rfl, reentryContract case⟩

end Witness

section Constraint

/-- A pipeline whose re-entry changes the declared future. -/
def badPipeline :
    GenerativePipeline Unit Unit Unit Nat Nat Nat Unit Unit Unit Unit Unit Bool where
  ktso := CanonicalExample.canonicalDag
  axis := CanonicalExample.canonicalAxis
  deltaZero := fun _ => some ()
  kappa := fun _ => some ()
  burden := fun _ => some BurdenProfile.unknown
  upsilon := fun _ => some ()
  tau := fun _ => some ()
  sigma := fun _ => some ()
  omega := fun _ => some ()
  recipient := fun _ => some ()
  reentry := fun _ => some true

/-- With a non-constant trace the laws exclude some pipelines. -/
theorem laws_constrain :
    ¬ NativeLaws badPipeline (fun _ : Unit => false) (fun b : Bool => b) := by
  intro laws
  have h := laws.reentry.preserves_trace
    (show badPipeline.run () = some () from rfl)
    (show badPipeline.reentry () = some true from rfl)
  simp at h

end Constraint

end GM.NativeLaws

#print axioms GM.NativeLaws.reentry_preserves_future
#print axioms GM.NativeLaws.laws_of_constant_trace
#print axioms GM.NativeLaws.finiteKTSO_satisfies
#print axioms GM.NativeLaws.laws_constrain
