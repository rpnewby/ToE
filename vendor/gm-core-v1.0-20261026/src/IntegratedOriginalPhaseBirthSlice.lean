import OriginalLanguageConclusion
import IntegratedPinnedRetainedPhaseIndex

/-! Candidate interface from PHASE-INDEXED-EVENT-SPEC-v2.
This implements only the original birth slice of the reviewed phase typing.
It does not replace the old full-metadata Signature or instantiate later phases.
Native source law/authority remain bound by the original source-language maps;
phase tags and provenance data alone never prove that source law.
-/
namespace GM.PhaseIndexedEvent
open RetainedBurdenPipeline
universe u

/-- The phase index is native; Carrier must be independently source-interpreted.
No whole-axis carrier family or default later-stage carrier is manufactured. -/
structure PhaseObject (_phase : Stage) where
  Carrier : Type u

/-- Evidence-bearing events of one fixed source transition. Burden readout is
not a field of every transition. The native burden checkpoint is a separate
required interpretation; this interface is not a full operational Signature. -/
structure EventSlice (t : Transition)
    (sourceObject : PhaseObject.{u} t.source)
    (targetObject : PhaseObject.{u} t.target) where
  Event : Type u
  source : Event → sourceObject.Carrier
  target : Event → targetObject.Carrier

end GM.PhaseIndexedEvent

namespace GM.NativeCorridorFormation.AtlasPrimitive.Language
open JointTranslation NativeTarget NativeTarget.StaticReplay GM.PhaseIndexedEvent
universe u
variable {H : Type u} {X : H → Type u} (L : Language H X)
  (h : H) (pr : L.Provenance h) (ph : L.Phase h) (ad : L.Admitted h)
  (N : L.ValueLanguage h)

def originalGenesisObject : PhaseObject .genesis :=
  ⟨SourceContext (L.corridor h pr ph ad)⟩

def originalDeltaZeroObject : PhaseObject .deltaZero :=
  ⟨LawfulTarget (L.readout h pr ph ad N)⟩

/-- Every original Joint completion is retained as an event. Neither source
admission nor event identity is defined by equality with a chosen output. -/
def originalBirthSlice : EventSlice .deltaZero
    (L.originalGenesisObject h pr ph ad) (L.originalDeltaZeroObject h pr ph ad N) where
  Event := JointReplay.LawfulCompletion (c := L.corridor h pr ph ad) L.conditions
  source _ := ⟨L.corridor h pr ph ad,rfl⟩
  target w := asLawful (L.readout h pr ph ad N) w.val

/-- The actual source occurrence is consumed by the new phase-indexed target.
The full raw occurrence remains the event itself, not merely its target value. -/
def birthEvent (z : X h) (e : L.Exposure h z) (s : L.Selected h z)
    (i : L.Induced h z e) (co : L.Coherent h z e) :
    (L.originalBirthSlice h pr ph ad N).Event :=
  JointReplay.fromJoint L.conditions ⟨z,e⟩
    (L.joint_from_occurrence h pr ph ad z e s i co)

theorem birthEvent_source (z : X h) (e : L.Exposure h z) (s : L.Selected h z)
    (i : L.Induced h z e) (co : L.Coherent h z e) :
    ((L.originalBirthSlice h pr ph ad N).source
      (L.birthEvent h pr ph ad N z e s i co)).val = L.corridor h pr ph ad := rfl

theorem birthEvent_native_target (z : X h) (e : L.Exposure h z) (s : L.Selected h z)
    (i : L.Induced h z e) (co : L.Coherent h z e) :
    ((L.originalBirthSlice h pr ph ad N).target
      (L.birthEvent h pr ph ad N z e s i co)).val = ⟨z,N.denote z e s i⟩ := rfl

theorem birthEvent_raw_identity (z : X h) (e : L.Exposure h z) (s : L.Selected h z)
    (i : L.Induced h z e) (co : L.Coherent h z e) :
    forget (L.birthEvent h pr ph ad N z e s i co).val = ⟨z,e⟩ := rfl

theorem original_phase_birth_exists (positive : L.PositiveLaw h) :
    ∃ ad : L.Admitted h, Nonempty (L.originalBirthSlice h pr ph ad N).Event := by
  obtain ⟨z,e,ad,s,i,co⟩ := positive
  exact ⟨ad,⟨L.birthEvent h pr ph ad N z e s i co⟩⟩

#print axioms original_phase_birth_exists
#print axioms birthEvent_native_target
#print axioms birthEvent_raw_identity
end GM.NativeCorridorFormation.AtlasPrimitive.Language
