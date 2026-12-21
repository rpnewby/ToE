import NativeJointReplay
import NativeLawfulTransport

/-!
Fixed-profile GEN2A/GEN2F assembly relative to original interpreted source laws.
P.grain and P.continuation retain the reviewed O1R A/F qualifications; arbitrary
predicates are NOT certified finite by this code. QualifiedAction is a declared
component scope, not an identification of the full original automorphism group.
No completed certificate, Gov or value clause is assumed by assemble.
-/
namespace GM.NativeCorridorFormation.SourceRelativeCertificate
open JointTranslation NativeTarget NativeTarget.StaticReplay


universe u
variable {V : SupportVocabulary.{u}} {F : FormationRules V}
  {S : CompletionSemantics F}

structure SupportEntry (P : SourceConditions S) (c : Corridor F) where
  point : c.support.Carrier
  lawful : P.omega c

structure RegistrationEntry {P : SourceConditions S} {c : Corridor F}
    (support : SupportEntry P c) where
  lawful : P.registration c

structure AuditEntry {P : SourceConditions S} {c : Corridor F}
    {support : SupportEntry P c} (registration : RegistrationEntry support) where
  originalA0 : P.grain c

def ResolutionEntry {P : SourceConditions S} {c : Corridor F}
    {support : SupportEntry P c} {registration : RegistrationEntry support}
    (_audit : AuditEntry registration) := JointTranslation.JointReplay.LawfulCompletion (c := c) P

structure QualifiedAction (P : SourceConditions S) (c : Corridor F) where
  components : NativeTarget.StaticReplay.Transport.Components S c
  preserves_joint : ∀ w : JointTranslation.JointReplay.LawfulCompletion (c := c) P,
    Joint P (forget (NativeTarget.StaticReplay.Transport.completion components w.val))

def transform {P : SourceConditions S} {c : Corridor F}
    (g : QualifiedAction P c) (w : JointTranslation.JointReplay.LawfulCompletion (c := c) P) :
    JointTranslation.JointReplay.LawfulCompletion (c := c) P :=
  ⟨NativeTarget.StaticReplay.Transport.completion g.components w.val, g.preserves_joint w⟩

variable (P : SourceConditions S) (c : Corridor F) (E : ExposureReadout S c)
  (unique : ∀ z₁ z₂, S.Selected c z₁ → S.Selected c z₂ → z₁ = z₂)

def Coherence (f : JointTranslation.JointReplay.LawfulCompletion (c := c) P) : Prop :=
  ∀ w : JointTranslation.JointReplay.LawfulCompletion (c := c) P, target E w.val = target E f.val

structure Gov (f : JointTranslation.JointReplay.LawfulCompletion (c := c) P) : Prop where
  replay : ∀ t : LawfulTarget E, Nonempty (JointTranslation.JointReplay.Replay P E t)
  replay_value : ∀ (t : LawfulTarget E) (w : JointTranslation.JointReplay.Replay P E t),
    target E w.val = t.val
  lawful_target_lift : ∀ t : LawfulTarget E,
    ∃ w : JointTranslation.JointReplay.LawfulCompletion (c := c) P, target E w.val = t.val
  fixes_target : ∀ t : LawfulTarget E,
    normalize E unique f.val (includeTarget E t) = t
  retract : ∀ d : Domain E,
    StaticReplay.retract E unique f.val (StaticReplay.retract E unique f.val d) =
      StaticReplay.retract E unique f.val d
  naturality : ∀ (g : QualifiedAction P c) (d : Domain E),
    normalize E unique f.val (NativeTarget.StaticReplay.Transport.domain E g.components d) =
      NativeTarget.StaticReplay.Transport.value E g.components (normalize E unique f.val d)
  retraction_naturality : ∀ (g : QualifiedAction P c) (d : Domain E),
    StaticReplay.retract E unique f.val (NativeTarget.StaticReplay.Transport.domain E g.components d) =
      NativeTarget.StaticReplay.Transport.domain E g.components (StaticReplay.retract E unique f.val d)
  action_lawful : ∀ g : QualifiedAction P c,
    Joint P (forget (transform g f).val)

-- A dependent telescope at one declared original source profile.
structure Certificate where
  support : SupportEntry P c
  registration : RegistrationEntry support
  audit : AuditEntry registration
  resolution : ResolutionEntry audit
  coherence : Coherence P c E resolution
  governance : Gov P c E unique resolution

def deriveGov (f : JointTranslation.JointReplay.LawfulCompletion (c := c) P) : Gov P c E unique f where
  replay t := JointTranslation.JointReplay.replay_nonempty P E f t
  replay_value t w := JointTranslation.JointReplay.replay_preserves P E unique f t w
  lawful_target_lift t := ⟨JointTranslation.JointReplay.lawfulLift P E unique f t,
    JointTranslation.JointReplay.lawfulLift_target P E unique f t⟩
  fixes_target t := normalize_include E unique f.val t
  retract d := retract_idempotent E unique f.val d
  naturality g d := NativeTarget.StaticReplay.Transport.normalization_equivariant E unique g.components f.val d
  retraction_naturality g d := NativeTarget.StaticReplay.Transport.retraction_equivariant E unique g.components f.val d
  action_lawful g := (transform g f).property

def assemble (d : Presentation S c) (h : Joint P d) : Certificate P c E unique :=
  let w : SupportEntry P c := ⟨d.1, h.omega⟩
  let r : RegistrationEntry w := ⟨h.registration⟩
  let a : AuditEntry r := ⟨h.grain⟩
  let f : ResolutionEntry a := JointTranslation.JointReplay.fromJoint P d h
  { support := w, registration := r, audit := a, resolution := f
    coherence := fun other => target_coherent E unique other.val f.val
    governance := deriveGov P c E unique f }

def forgetCertificate (cert : Certificate P c E unique) : Completion S c :=
  cert.resolution.val

def value (cert : Certificate P c E unique) : ClosureValue E :=
  target E (forgetCertificate P c E unique cert)

theorem value_factorization (cert : Certificate P c E unique) :
    value P c E unique cert = target E cert.resolution.val := rfl

theorem all_certificate_values (a b : Certificate P c E unique) :
    value P c E unique a = value P c E unique b :=
  target_coherent E unique a.resolution.val b.resolution.val

theorem assembled_presentation (d : Presentation S c) (h : Joint P d) :
    forget (forgetCertificate P c E unique (assemble P c E unique d h)) = d :=
  forget_toCompletion d h

theorem resolution_finitary_qualification (cert : Certificate P c E unique) :
    P.continuation c := cert.resolution.property.continuation

-- Nonempty certificate + singleton value image + governance at DECLARED action
-- scope. Original input-law truth and original-aut identification are not proved.
theorem relative_certified_value_and_governance
    (positive : ∃ d : Presentation S c, Joint P d) :
    ∃ delta : ClosureValue E,
      Nonempty (Certificate P c E unique) ∧
      (∀ cert : Certificate P c E unique, value P c E unique cert = delta) ∧
      (∀ cert : Certificate P c E unique, Gov P c E unique cert.resolution) := by
  obtain ⟨d, hd⟩ := positive
  let cert := assemble P c E unique d hd
  exact ⟨value P c E unique cert, ⟨cert⟩,
    fun other => all_certificate_values P c E unique other cert,
    fun other => other.governance⟩

end GM.NativeCorridorFormation.SourceRelativeCertificate

#print axioms GM.NativeCorridorFormation.SourceRelativeCertificate.deriveGov
#print axioms GM.NativeCorridorFormation.SourceRelativeCertificate.assembled_presentation
#print axioms GM.NativeCorridorFormation.SourceRelativeCertificate.all_certificate_values
#print axioms GM.NativeCorridorFormation.SourceRelativeCertificate.relative_certified_value_and_governance

