import AtlasNativeValue

/-! Projection of the ORIGINAL full six-role Aut0 domain, not its definition.
See ATLAS-ACTION-SOURCE-MAP.md. The source signature supplies its action laws.
Nothing here certifies arbitrary component maps as original automorphisms,
or infers raw grain/registration/continuation preservation from fixed h.
-/
namespace GM.NativeCorridorFormation.AtlasPrimitive.Language
open JointTranslation NativeTarget SourceRelativeCertificate
universe u
variable {H : Type u} {X : H → Type u} (L : Language H X) (h : H)

/-- Aut0 is the already source-declared full structure-preserving domain.
This record exposes only the projections needed by the target interface.
It deliberately does NOT define membership of Aut0 from these projections. -/
structure ActionLanguage (Aut0 : Type u) where
  point : Aut0 → X h → X h
  raw : (g : Aut0) → (z : X h) → L.Exposure h z → L.Exposure h (point g z)
  selected : ∀ g z, L.Selected h z → L.Selected h (point g z)
  induced : ∀ g z e, L.Induced h z e → L.Induced h (point g z) (raw g z e)
  coherent : ∀ g z e, L.Coherent h z e → L.Coherent h (point g z) (raw g z e)

variable (pr : L.Provenance h) (ph : L.Phase h) (ad : L.Admitted h)
  {Aut0 : Type u} (A : L.ActionLanguage h Aut0)

def actionComponents (g : Aut0) : StaticReplay.Transport.Components L.semantics
    (L.corridor h pr ph ad) where
  point := A.point g
  raw := A.raw g
  selected := A.selected g
  induced := A.induced g

def qualifiedAction (g : Aut0) : QualifiedAction L.conditions (L.corridor h pr ph ad) where
  components := L.actionComponents h pr ph ad A g
  preserves_joint w :=
    ⟨w.property.omega, w.property.grain, w.property.registration, w.property.continuation,
      A.selected g w.val.selected w.val.selection_law,
      A.induced g w.val.selected w.val.exposure w.val.exposure_law,
      A.coherent g w.val.selected w.val.exposure w.property.coherence⟩

/-- Retain the original source action, rather than replacing its domain by
the larger type of all qualified component maps. -/
def retainedAction (g : Aut0) :
    (original : Aut0) × { q : QualifiedAction L.conditions (L.corridor h pr ph ad) //
      q = L.qualifiedAction h pr ph ad A original } :=
  ⟨g,⟨L.qualifiedAction h pr ph ad A g,rfl⟩⟩

theorem original_action_retained (g : Aut0) :
    (L.retainedAction h pr ph ad A g).1 = g := rfl

theorem action_point_preserved (g : Aut0) (z : X h) :
    (L.qualifiedAction h pr ph ad A g).components.point z = A.point g z := rfl

theorem action_exposure_preserved (g : Aut0) (z : X h) (e : L.Exposure h z) :
    (L.qualifiedAction h pr ph ad A g).components.raw z e = A.raw g z e := rfl

theorem original_action_joint (g : Aut0)
    (w : JointReplay.LawfulCompletion (c := L.corridor h pr ph ad) L.conditions) :
    Joint L.conditions
      (forget (StaticReplay.Transport.completion (L.actionComponents h pr ph ad A g) w.val)) :=
  (L.qualifiedAction h pr ph ad A g).preserves_joint w

#print axioms qualifiedAction
#print axioms original_action_joint
#print axioms original_action_retained
end GM.NativeCorridorFormation.AtlasPrimitive.Language
