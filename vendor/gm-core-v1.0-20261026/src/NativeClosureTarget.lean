import NativeCorridorFormation

/-!
Fixed-original-corridor elaboration of (Corr, Sel, Exp).
G0A selection uniqueness and canonical induced native exposure are explicit
source laws. Raw exposure presentations need not be equal. No original source
inhabitant or joint-existence theorem is asserted here.
-/
namespace GM.NativeCorridorFormation.NativeTarget

universe u
variable {V : SupportVocabulary.{u}} {F : FormationRules V}
  {S : CompletionSemantics F} {c : Corridor F}

/-- The original native exposure object, defined only on lawful selections.
`read` interprets a lawful source completion's exposure presentation. Its source
interpretation must retain all native exposure/trace data; this record does not
certify an arbitrary readout as faithful. It supplies no exposure at an
unselected support point and no equality of raw presentations. -/
structure ExposureReadout (S : CompletionSemantics F) (c : Corridor F) where
  NativeExposure : c.support.Carrier → Type u
  inducedValue : (z : c.support.Carrier) → S.Selected c z → NativeExposure z
  read : (w : Completion S c) → NativeExposure w.selected
  denotes_induced : (w : Completion S c) →
    read w = inducedValue w.selected w.selection_law

/-- The original corridor is retained as a type index, not replaced by a
singleton support. Selected objects and their dependent native exposures are
the two varying components of this fixed-source closure value. -/
def ClosureValue (E : ExposureReadout S c) :=
  (z : c.support.Carrier) × E.NativeExposure z

def target (E : ExposureReadout S c) (w : Completion S c) : ClosureValue E :=
  ⟨w.selected, E.read w⟩

def corridor (E : ExposureReadout S c) (_ : ClosureValue E) : Corridor F := c

theorem target_corridor (E : ExposureReadout S c) (w : Completion S c) :
    corridor E (target E w) = c := rfl

theorem target_selected (E : ExposureReadout S c) (w : Completion S c) :
    (target E w).1 = w.selected := rfl

theorem target_exposure (E : ExposureReadout S c) (w : Completion S c) :
    (target E w).2 = E.read w := rfl

/-- Exact transport in the dependent native-exposure family. Only proofs of
lawful selection are irrelevant; source data, raw exposure presentations and
data-bearing trace are not equated or discarded by proof irrelevance. -/
theorem exposure_transport (E : ExposureReadout S c)
    (w₁ w₂ : Completion S c) (h : w₁.selected = w₂.selected) :
    h ▸ E.read w₁ = E.read w₂ := by
  cases w₁ with
  | mk z₁ s₁ e₁ u₁ =>
    cases w₂ with
    | mk z₂ s₂ e₂ u₂ =>
      cases h
      exact (E.denotes_induced ⟨z₁, s₁, e₁, u₁⟩).trans
        (E.denotes_induced ⟨z₁, s₂, e₂, u₂⟩).symm

theorem target_eq_of_selected_eq (E : ExposureReadout S c)
    (w₁ w₂ : Completion S c) (h : w₁.selected = w₂.selected) :
    target E w₁ = target E w₂ := by
  cases w₁ with
  | mk z₁ s₁ e₁ u₁ =>
    cases w₂ with
    | mk z₂ s₂ e₂ u₂ =>
      cases h
      apply congrArg (fun e => (⟨z₁, e⟩ : ClosureValue E))
      exact (E.denotes_induced ⟨z₁, s₁, e₁, u₁⟩).trans
        (E.denotes_induced ⟨z₁, s₂, e₂, u₂⟩).symm

/-- The accepted all-completions native target calculation. This does not
assert that any Completion exists, nor that arbitrary presentations are equal.
It is the kernel comparison needed once the original law is instantiated. -/
theorem target_coherent (E : ExposureReadout S c)
    (unique : ∀ z₁ z₂, S.Selected c z₁ → S.Selected c z₂ → z₁ = z₂)
    (w₁ w₂ : Completion S c) : target E w₁ = target E w₂ :=
  target_eq_of_selected_eq E w₁ w₂
    (unique w₁.selected w₂.selected w₁.selection_law w₂.selection_law)

end GM.NativeCorridorFormation.NativeTarget
