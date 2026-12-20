import KTSO.Gate1RetainedDep

/-!
Transport of a dependent retained continuation along stage-wise carrier
equivalences (the RetainedBurdenPipeline `interpret` construction). This is
the generic source-versus-native instance: P17's `nativePipeline` is
`interpret` of its `sourcePipeline` (P17SourcePhasePipeline:258).
Result: the transported continuation has exactly the same labelled steps, so
the identity relation is a uniform bisimulation between source and native.
Draft, conditional; not reviewed.
-/
namespace KTSO.Gate1Interp
open GM.RetainedBurdenPipeline KTSO.Gate1RetainedDep KTSO.UniformDepBisim
open KTSO.Gate1Retained (label)

variable {S : Type} {A : S → Type} {K : Type}
variable (C : DRContinuation S A K) (Native : Stage → Type)
variable (e : (s : Stage) → C.P.Carrier s ≃ Native s)

theorem outcome_transport (s : S) (a : A s) :
    runObservedWithReentry (interpret C.P Native e) (e .genesis (C.toGenesis ⟨s, a⟩)) =
      mapOutcome (mapFailure C.P Native e) (e .reborn) (outcome C s a) :=
  (runObservedWithReentry_natural C.P Native e _).symm

def transport : DRContinuation S A K where
  P := interpret C.P Native e
  attemptLabel := C.attemptLabel
  toGenesis := fun x => e .genesis (C.toGenesis x)
  ofReborn := fun n => C.ofReborn ((e .reborn).symm n)
  ofResidue := fun t x => C.ofResidue t ((e t.source).symm x)
  reachedNonempty := by
    intro s a
    obtain ⟨hl, hu⟩ := C.reachedNonempty s a
    have ht := outcome_transport C Native e s a
    refine ⟨fun n hn => ?_, fun f hf => ?_⟩
    · cases ho : outcome C s a with
      | lawful b =>
        rw [ho] at ht
        rw [ht] at hn
        cases hn
        obtain ⟨s', hs⟩ := hl b ho
        exact ⟨s', by simpa using hs⟩
      | unlawful g =>
        rw [ho] at ht; rw [ht] at hn; cases hn
    · cases ho : outcome C s a with
      | lawful b => rw [ho] at ht; rw [ht] at hf; cases hf
      | unlawful g =>
        rw [ho] at ht
        rw [ht] at hf
        cases hf
        obtain ⟨t, x⟩ := g
        obtain ⟨s', hs⟩ := hu ⟨t, x⟩ ho
        refine ⟨s', ?_⟩
        show C.ofResidue t ((e t.source).symm ((e t.source) x)) s'
        rw [Equiv.symm_apply_apply]
        exact hs

/-- Transport preserves every labelled step exactly. -/
theorem step_transport (s : S) (a : A s) (l : Option Transition) (s' : S) :
    step (transport C Native e) s a l s' ↔ step C s a l s' := by
  have ht : outcome (transport C Native e) s a =
      mapOutcome (mapFailure C.P Native e) (e .reborn) (outcome C s a) :=
    outcome_transport C Native e s a
  unfold step
  rw [ht]
  cases outcome C s a with
  | lawful b =>
    simp [mapOutcome, label, succ, transport]
  | unlawful g =>
    obtain ⟨t, x⟩ := g
    simp [mapOutcome, mapFailure, label, succ, transport]

/-- Source and transported (native) continuations are uniformly bisimilar
under the identity relation on retained states. -/
theorem transport_ubisim :
    UBisim C.attemptLabel (transport C Native e).attemptLabel
      (step C) (step (transport C Native e)) Eq := by
  intro x y hxy
  subst hxy
  refine ⟨fun a => ⟨a, rfl, fun l x' h => ⟨x', (step_transport C Native e x a l x').2 h, rfl⟩,
      fun l y' h => ⟨y', (step_transport C Native e x a l y').1 h, rfl⟩⟩,
    fun a => ⟨a, rfl, fun l x' h => ⟨x', (step_transport C Native e x a l x').2 h, rfl⟩,
      fun l y' h => ⟨y', (step_transport C Native e x a l y').1 h, rfl⟩⟩⟩

end KTSO.Gate1Interp
