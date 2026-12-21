import Init

/-!
G0A/certificate clauses 1--4: dependent corridor formation and preservation.
The native data and evidence families remain explicit inputs. No original
source inhabitant, composition admission, selection, exposure or birth is
postulated by this module. This is the reviewed contextual representation
step, not a closed native source instance.
-/

namespace GM.NativeCorridorFormation

universe u

/-- The original source's support vocabulary; not a replacement carrier. -/
structure SupportVocabulary where
  Index : Type u
  Data : Index → Type u
  Carrier : (i : Index) → Data i → Type u
  Provenance : (i : Index) → Data i → Type u
  PrimitivePhase : (i : Index) → Data i → Prop
  LawfulSupport : (i : Index) → Data i → Prop

/-- Source-relevant provenance is data, separately from propositional proofs. -/
structure NativeSupport (V : SupportVocabulary.{u}) where
  index : V.Index
  data : V.Data index
  provenance : V.Provenance index data
  primitive : V.PrimitivePhase index data
  lawful : V.LawfulSupport index data

def NativeSupport.Carrier {V : SupportVocabulary.{u}}
    (w : NativeSupport V) : Type u := V.Carrier w.index w.data

/-- These families carry the original grain, oriented registration and
ordered-continuation data AND their native evidence. No family is assumed
inhabited, and no source relation is replaced by an arbitrary host relation. -/
structure FormationRules (V : SupportVocabulary.{u}) where
  Grain : NativeSupport V → Type u
  Registration : (w : NativeSupport V) → Grain w → Type u
  Continuation : (w : NativeSupport V) → (a : Grain w) →
    Registration w a → Type u

structure Corridor {V : SupportVocabulary.{u}} (F : FormationRules V) where
  support : NativeSupport V
  grain : F.Grain support
  registration : F.Registration support grain
  continuation : F.Continuation support grain registration

namespace Corridor

variable {V : SupportVocabulary.{u}} {F : FormationRules V}

/-- Dependent evidence assembly, NOT primitive pair composition R. -/
def form (w : NativeSupport V) (a : F.Grain w)
    (r : F.Registration w a) (f : F.Continuation w a r) : Corridor F :=
  ⟨w, a, r, f⟩

theorem support_form (w : NativeSupport V) (a : F.Grain w)
    (r : F.Registration w a) (f : F.Continuation w a r) :
    (form w a r f).support = w := rfl

theorem grain_form (w : NativeSupport V) (a : F.Grain w)
    (r : F.Registration w a) (f : F.Continuation w a r) :
    (form w a r f).grain = a := rfl

theorem registration_form (w : NativeSupport V) (a : F.Grain w)
    (r : F.Registration w a) (f : F.Continuation w a r) :
    (form w a r f).registration = r := rfl

theorem continuation_form (w : NativeSupport V) (a : F.Grain w)
    (r : F.Registration w a) (f : F.Continuation w a r) :
    (form w a r f).continuation = f := rfl

def rebuild (c : Corridor F) : Corridor F :=
  form c.support c.grain c.registration c.continuation

theorem rebuild_eq (c : Corridor F) : rebuild c = c := by
  cases c
  rfl

theorem rebuild_carrier (c : Corridor F) :
    (rebuild c).support.Carrier = c.support.Carrier := rfl

theorem rebuild_source (c : Corridor F) :
    (rebuild c).support.index = c.support.index := rfl

theorem rebuild_provenance (c : Corridor F) :
    (rebuild c).support.provenance = c.support.provenance := rfl

theorem rebuild_registration (c : Corridor F) :
    (rebuild c).registration = c.registration := rfl

theorem rebuild_grain (c : Corridor F) :
    (rebuild c).grain = c.grain := rfl

theorem rebuild_phase (c : Corridor F) :
    V.PrimitivePhase (rebuild c).support.index (rebuild c).support.data :=
  c.support.primitive

theorem rebuild_support_lawfulness (c : Corridor F) :
    V.LawfulSupport (rebuild c).support.index (rebuild c).support.data :=
  c.support.lawful

/-- Preserve the source's FULL declared admission predicate by identity;
support-lawfulness is not silently substituted for that predicate. -/
theorem rebuild_admission (Admitted : Corridor F → Prop) (c : Corridor F)
    (h : Admitted c) : Admitted (rebuild c) :=
  c.rebuild_eq.symm ▸ h

end Corridor

/-- Source selection and induced exposure stay distinct and dependent.
No uniqueness or functional exposure law is assumed here. -/
structure CompletionSemantics {V : SupportVocabulary.{u}}
    (F : FormationRules V) where
  Selected : (c : Corridor F) → c.support.Carrier → Prop
  Exposure : (c : Corridor F) → c.support.Carrier → Type u
  Induced : (c : Corridor F) → (z : c.support.Carrier) → Exposure c z → Prop

structure Completion {V : SupportVocabulary.{u}} {F : FormationRules V}
    (S : CompletionSemantics F) (c : Corridor F) where
  selected : c.support.Carrier
  selection_law : S.Selected c selected
  exposure : S.Exposure c selected
  exposure_law : S.Induced c selected exposure

namespace Completion

variable {V : SupportVocabulary.{u}} {F : FormationRules V}
  {S : CompletionSemantics F}

def transport {c d : Corridor F} (h : c = d)
    (w : Completion S c) : Completion S d := h ▸ w

theorem transport_refl {c : Corridor F} (w : Completion S c) :
    transport rfl w = w := rfl

theorem transport_roundtrip {c d : Corridor F} (h : c = d)
    (w : Completion S c) : transport h.symm (transport h w) = w := by
  cases h
  rfl

theorem transport_selected {c d : Corridor F} (h : c = d)
    (w : Completion S c) : HEq (transport h w).selected w.selected := by
  cases h
  rfl

theorem transport_exposure {c d : Corridor F} (h : c = d)
    (w : Completion S c) : HEq (transport h w).exposure w.exposure := by
  cases h
  rfl

def onRebuilt {c : Corridor F} (w : Completion S c) :
    Completion S c.rebuild := transport c.rebuild_eq.symm w

theorem rebuilt_roundtrip {c : Corridor F} (w : Completion S c) :
    transport c.rebuild_eq (onRebuilt w) = w := by
  cases c
  rfl

theorem rebuilt_selected {c : Corridor F} (w : Completion S c) :
    (onRebuilt w).selected = w.selected := by
  cases c
  rfl

theorem rebuilt_exposure {c : Corridor F} (w : Completion S c) :
    HEq (onRebuilt w).exposure w.exposure := by
  cases c
  rfl

/-- Completion supplies an inhabitant of the SAME retained source support.
This is not a source-existence theorem: its input is existing completion. -/
theorem support_nonempty {c : Corridor F} (w : Completion S c) :
    Nonempty c.support.Carrier := ⟨w.selected⟩

end Completion
end GM.NativeCorridorFormation
