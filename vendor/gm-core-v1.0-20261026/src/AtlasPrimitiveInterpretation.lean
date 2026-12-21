import JointPresentationToCompletion

/-! Explicit interpretation of the retained original source signature.
H contains the WHOLE raw context; X is its original full support. No source
existence or source judgment is proved here. See ORIGINAL-SIGNATURE-SOURCE-MAP.
The fixed-head positive law remains a local hypothesis, not a global axiom.
-/
namespace GM.NativeCorridorFormation.AtlasPrimitive
open JointTranslation
universe u

structure Language (H : Type u) (X : H → Type u) where
  Provenance : H → Type u
  Phase : H → Prop
  Omega : H → Prop
  A : H → Prop
  R : H → Prop
  F : H → Prop
  Selected : (h : H) → X h → Prop
  Exposure : (h : H) → X h → Type u
  Induced : (h : H) → (z : X h) → Exposure h z → Prop
  Coherent : (h : H) → (z : X h) → Exposure h z → Prop

namespace Language

variable {H : Type u} {X : H → Type u} (L : Language H X)

def vocabulary : SupportVocabulary.{u} where
  Index := H
  Data h := { raw : H // raw = h }
  Carrier _ raw := X raw.val
  Provenance _ raw := L.Provenance raw.val
  PrimitivePhase _ raw := L.Phase raw.val
  LawfulSupport _ raw := L.Omega raw.val

def decode (w : NativeSupport L.vocabulary) : H := w.data.val

def formation : FormationRules L.vocabulary where
  Grain w := ULift.{u} (PLift (L.A (L.decode w)))
  Registration w _ := ULift.{u} (PLift (L.R (L.decode w)))
  Continuation w _ _ := ULift.{u} (PLift (L.F (L.decode w)))

def semantics : CompletionSemantics L.formation where
  Selected c := L.Selected (L.decode c.support)
  Exposure c := L.Exposure (L.decode c.support)
  Induced c := L.Induced (L.decode c.support)

def conditions : SourceConditions L.semantics where
  omega c := L.Omega (L.decode c.support)
  grain c := L.A (L.decode c.support)
  registration c := L.R (L.decode c.support)
  continuation c := L.F (L.decode c.support)
  coherence c d := L.Coherent (L.decode c.support) d.1 d.2

/-- Admission is the original pre-selection four-role conjunction. -/
def Admitted (h : H) : Prop := L.Omega h ∧ L.A h ∧ L.R h ∧ L.F h

def corridor (h : H) (provenance : L.Provenance h)
    (phase : L.Phase h) (adm : L.Admitted h) : Corridor L.formation where
  support := ⟨h, ⟨h, rfl⟩, provenance, phase, adm.1⟩
  grain := ULift.up (PLift.up adm.2.1)
  registration := ULift.up (PLift.up adm.2.2.1)
  continuation := ULift.up (PLift.up adm.2.2.2)

variable (h : H) (pr : L.Provenance h) (ph : L.Phase h) (ad : L.Admitted h)

theorem decode_corridor : L.decode (L.corridor h pr ph ad).support = h := rfl
theorem index_preserved : (L.corridor h pr ph ad).support.index = h := rfl
theorem carrier_preserved : (L.corridor h pr ph ad).support.Carrier = X h := rfl
theorem provenance_preserved : (L.corridor h pr ph ad).support.provenance = pr := rfl

/-- Applies to every original dependent raw-data observer, including grain,
registration and continuation. Their raw data stay in h, not in PLift. -/
theorem raw_data_preserved (D : H → Type u) (observe : (k : H) → D k) :
    observe (L.decode (L.corridor h pr ph ad).support) = observe h := rfl

theorem selected_preserved (z : X h) :
    L.semantics.Selected (L.corridor h pr ph ad) z ↔ L.Selected h z := Iff.rfl
theorem exposure_family_preserved (z : X h) :
    L.semantics.Exposure (L.corridor h pr ph ad) z = L.Exposure h z := rfl
theorem induced_preserved (z : X h) (e : L.Exposure h z) :
    L.semantics.Induced (L.corridor h pr ph ad) z e ↔ L.Induced h z e := Iff.rfl

/-- The original law at its FIXED source head, with one dependent z,e. -/
def PositiveLaw : Prop := ∃ z : X h, ∃ e : L.Exposure h z,
  L.Admitted h ∧ L.Selected h z ∧ L.Induced h z e ∧ L.Coherent h z e

theorem joint_from_occurrence (z : X h) (e : L.Exposure h z)
    (sel : L.Selected h z) (ind : L.Induced h z e) (coh : L.Coherent h z e) :
    Joint L.conditions (c := L.corridor h pr ph ad) ⟨z,e⟩ :=
  ⟨ad.1, ad.2.1, ad.2.2.1, ad.2.2.2, sel, ind, coh⟩

def completion (z : X h) (e : L.Exposure h z)
    (sel : L.Selected h z) (ind : L.Induced h z e) (coh : L.Coherent h z e) :
    Completion L.semantics (L.corridor h pr ph ad) :=
  toCompletion ⟨z,e⟩ (L.joint_from_occurrence h pr ph ad z e sel ind coh)

theorem completion_preserves_pair (z : X h) (e : L.Exposure h z)
    (sel : L.Selected h z) (ind : L.Induced h z e) (coh : L.Coherent h z e) :
    forget (L.completion h pr ph ad z e sel ind coh) = ⟨z,e⟩ := rfl

/-- Source-relative application only: the positive original law is an input.
The same admission proof builds the corridor and the same z,e supplies Joint. -/
theorem interpret_positive_law (law : L.PositiveLaw h) :
    ∃ ad : L.Admitted h,
      ∃ d : Presentation L.semantics (L.corridor h pr ph ad), Joint L.conditions d := by
  obtain ⟨z,e,ad,sel,ind,coh⟩ := law
  exact ⟨ad,⟨z,e⟩,L.joint_from_occurrence h pr ph ad z e sel ind coh⟩

/-- This realizes only the reviewed support interpretation of p0. It does not
instantiate the separately declared operational Cycle0 state or transitions. -/
theorem source_relative_p0 (ph : L.Phase h) (law : L.PositiveLaw h) :
    L.Phase h ∧ L.Admitted h ∧ Nonempty (X h) := by
  obtain ⟨z,e,ad,_,_,_⟩ := law
  exact ⟨ph,ad,⟨z⟩⟩

#print axioms interpret_positive_law
#print axioms source_relative_p0
#print axioms completion_preserves_pair
end Language
end GM.NativeCorridorFormation.AtlasPrimitive
