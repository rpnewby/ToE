import NativeStaticReplay
import JointPresentationToCompletion

/-! Keep the full original Joint conditions when reusing static replay.
This is relative to the original fixed source laws, not original existence.
-/
namespace GM.NativeCorridorFormation.JointTranslation.JointReplay
open NativeTarget NativeTarget.StaticReplay
universe u
variable {V : SupportVocabulary.{u}} {F : FormationRules V}
  {S : CompletionSemantics F} {c : Corridor F}
variable (P : SourceConditions S) (E : ExposureReadout S c)
  (unique : ∀ z₁ z₂, S.Selected c z₁ → S.Selected c z₂ → z₁ = z₂)

def LawfulCompletion := {w : Completion S c // Joint P (forget w)}

def fromJoint (d : Presentation S c) (h : Joint P d) : LawfulCompletion (c := c) P :=
  ⟨toCompletion d h, by simpa only [forget_toCompletion] using h⟩

theorem lift_presentation_eq (w₀ : Completion S c) (t : LawfulTarget E) :
    forget (lift E unique w₀ t) = forget w₀ := by
  apply Sigma.ext
    (unique t.val.1 w₀.selected (selected_law E t) w₀.selection_law)
  exact lift_raw_exposure_retained E unique w₀ t

def lawfulLift (w₀ : LawfulCompletion (c := c) P) (t : LawfulTarget E) :
    LawfulCompletion (c := c) P :=
  ⟨lift E unique w₀.val t, by
    rw [lift_presentation_eq E unique w₀.val t]
    exact w₀.property⟩

theorem lawfulLift_target (w₀ : LawfulCompletion (c := c) P) (t : LawfulTarget E) :
    target E (lawfulLift P E unique w₀ t).val = t.val :=
  target_lift E unique w₀.val t

theorem lawfulLift_coherence (w₀ : LawfulCompletion (c := c) P) (t : LawfulTarget E) :
    P.coherence c (forget (lawfulLift P E unique w₀ t).val) :=
  (lawfulLift P E unique w₀ t).property.coherence

-- The whole Joint-qualified source class, not a singleton chosen history.
def Replay (_t : LawfulTarget E) := LawfulCompletion (c := c) P

theorem replay_nonempty (w₀ : LawfulCompletion (c := c) P) (t : LawfulTarget E) :
    Nonempty (Replay P E t) := ⟨w₀⟩

include unique in
theorem replay_preserves (w₀ : LawfulCompletion (c := c) P) (t : LawfulTarget E)
    (w : Replay P E t) : target E w.val = t.val :=
  StaticReplay.replay_preserves E unique w₀.val t w.val

theorem joint_source_gives_replay
    (h : ∃ d : Presentation S c, Joint P d) :
    ∀ t : LawfulTarget E, Nonempty (Replay P E t) := by
  obtain ⟨d, hd⟩ := h
  intro t
  exact ⟨fromJoint P d hd⟩

end GM.NativeCorridorFormation.JointTranslation.JointReplay

#print axioms GM.NativeCorridorFormation.JointTranslation.JointReplay.lift_presentation_eq
#print axioms GM.NativeCorridorFormation.JointTranslation.JointReplay.lawfulLift_coherence
#print axioms GM.NativeCorridorFormation.JointTranslation.JointReplay.replay_preserves
#print axioms GM.NativeCorridorFormation.JointTranslation.JointReplay.joint_source_gives_replay

