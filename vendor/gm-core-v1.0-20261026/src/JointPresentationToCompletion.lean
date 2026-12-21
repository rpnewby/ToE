import NativeCorridorFormation

/-! Representation comparison for the reviewed fixed-source D* presentation.
This does not supply V/F/S, the source predicates, or the original existential.
Source C0 coherence beyond induced exposure is retained as a separate premise.
-/
namespace GM.NativeCorridorFormation.JointTranslation

universe u
variable {V : SupportVocabulary.{u}} {F : FormationRules V}

def Presentation (S : CompletionSemantics F) (c : Corridor F) :=
  (z : c.support.Carrier) × S.Exposure c z

structure SourceConditions (S : CompletionSemantics F) where
  omega : Corridor F → Prop
  grain : Corridor F → Prop
  registration : Corridor F → Prop
  continuation : Corridor F → Prop
  coherence : (c : Corridor F) → Presentation S c → Prop

structure Joint {S : CompletionSemantics F} (P : SourceConditions S)
    {c : Corridor F} (d : Presentation S c) : Prop where
  omega : P.omega c
  grain : P.grain c
  registration : P.registration c
  continuation : P.continuation c
  selected : S.Selected c d.1
  induced : S.Induced c d.1 d.2
  coherence : P.coherence c d

variable {S : CompletionSemantics F} {P : SourceConditions S} {c : Corridor F}

def toCompletion (d : Presentation S c) (h : Joint P d) : Completion S c :=
  ⟨d.1, h.selected, d.2, h.induced⟩

def forget (w : Completion S c) : Presentation S c := ⟨w.selected, w.exposure⟩

theorem forget_toCompletion (d : Presentation S c) (h : Joint P d) :
    forget (toCompletion d h) = d := by
  cases d
  rfl

theorem selected_preserved (d : Presentation S c) (h : Joint P d) :
    (toCompletion d h).selected = d.1 := rfl

theorem exposure_preserved (d : Presentation S c) (h : Joint P d) :
    (toCompletion d h).exposure = d.2 := rfl

theorem source_coherence_preserved (d : Presentation S c) (h : Joint P d) :
    P.coherence c (forget (toCompletion d h)) := by
  rw [forget_toCompletion]
  exact h.coherence

theorem completion_exists (h : ∃ d : Presentation S c, Joint P d) :
    Nonempty (Completion S c) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨toCompletion d hd⟩

theorem original_support_nonempty (h : ∃ d : Presentation S c, Joint P d) :
    Nonempty c.support.Carrier := by
  obtain ⟨w⟩ := completion_exists h
  exact w.support_nonempty

/- No converse: Completion alone need not supply the original four role
conditions or additional C0 coherence. No choice or new axiom is needed. -/
end GM.NativeCorridorFormation.JointTranslation
