import NativeStaticReplay

/-! Component transport for the accepted fixed-corridor governance argument.
This is NOT a definition of the full native automorphism class: original
support/admission, grain, registration and continuation preservation must be
established before a native automorphism is interpreted here. No birth or
original-source instantiation is asserted. -/
namespace GM.NativeCorridorFormation.NativeTarget.StaticReplay.Transport
universe u
variable {V : SupportVocabulary.{u}} {F : FormationRules V}
  {S : CompletionSemantics F} {c : Corridor F}

/-- The selection/exposure component of a fixed-source transformation.
No target action or target-commutation equation is supplied as a field. -/
structure Components (S : CompletionSemantics F) (c : Corridor F) where
  point : c.support.Carrier → c.support.Carrier
  selected : ∀ z, S.Selected c z → S.Selected c (point z)
  raw : ∀ z, S.Exposure c z → S.Exposure c (point z)
  induced : ∀ z e, S.Induced c z e → S.Induced c (point z) (raw z e)

def completion (g : Components S c) (w : Completion S c) : Completion S c :=
  ⟨g.point w.selected, g.selected _ w.selection_law,
   g.raw _ w.exposure, g.induced _ _ w.exposure_law⟩

/-- Act only on lawful values, where exposure is already canonically induced.
This does not manufacture an action on arbitrary ambient native exposures. -/
def value (E : ExposureReadout S c) (g : Components S c)
    (t : LawfulTarget E) : LawfulTarget E :=
  let s := g.selected _ (selected_law E t)
  ⟨⟨g.point t.val.1, E.inducedValue _ s⟩, ⟨s, rfl⟩⟩

theorem readout_commutes (E : ExposureReadout S c) (g : Components S c)
    (w : Completion S c) :
    asLawful E (completion g w) = value E g (asLawful E w) := by
  apply Subtype.ext
  apply Sigma.ext (x := (asLawful E (completion g w)).val)
    (y := (value E g (asLawful E w)).val) rfl
  exact heq_of_eq (E.denotes_induced (completion g w))

def identity : Components S c where
  point z := z
  selected _ s := s
  raw _ e := e
  induced _ _ h := h

def compose (g h : Components S c) : Components S c where
  point z := g.point (h.point z)
  selected z s := g.selected _ (h.selected z s)
  raw z e := g.raw _ (h.raw z e)
  induced z e he := g.induced _ _ (h.induced z e he)

theorem value_identity (E : ExposureReadout S c) (t : LawfulTarget E) :
    value E identity t = t := by
  apply Subtype.ext
  apply Sigma.ext (x := (value E identity t).val) (y := t.val) rfl
  exact heq_of_eq (exposure_law E t).symm

theorem value_compose (E : ExposureReadout S c) (g h : Components S c)
    (t : LawfulTarget E) :
    value E (compose g h) t = value E g (value E h t) := rfl

def domain (E : ExposureReadout S c) (g : Components S c) : Domain E → Domain E
  | .inl i => .inl i
  | .inr t => .inr (value E g t)

theorem inclusion_commutes (E : ExposureReadout S c) (g : Components S c)
    (t : LawfulTarget E) :
    domain E g (includeTarget E t) = includeTarget E (value E g t) := rfl

variable (E : ExposureReadout S c)
  (unique : ∀ z₁ z₂, S.Selected c z₁ → S.Selected c z₂ → z₁ = z₂)

theorem normalization_covariant (g : Components S c)
    (w : Completion S c) (d : Domain E) :
    normalize E unique (completion g w) (domain E g d) =
      value E g (normalize E unique w d) := by
  cases d with
  | inl i => exact readout_commutes E g w
  | inr t =>
    change normalize E unique (completion g w) (includeTarget E (value E g t)) =
      value E g (normalize E unique w (includeTarget E t))
    rw [normalize_include, normalize_include]

theorem normalization_equivariant (g : Components S c)
    (w : Completion S c) (d : Domain E) :
    normalize E unique w (domain E g d) = value E g (normalize E unique w d) :=
  (normalization_independent E unique w (completion g w) (domain E g d)).trans
    (normalization_covariant E unique g w d)

theorem retraction_equivariant (g : Components S c)
    (w : Completion S c) (d : Domain E) :
    retract E unique w (domain E g d) = domain E g (retract E unique w d) := by
  unfold retract
  rw [normalization_equivariant]
  rfl

end GM.NativeCorridorFormation.NativeTarget.StaticReplay.Transport
