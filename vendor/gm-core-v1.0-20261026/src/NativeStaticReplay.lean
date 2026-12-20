import NativeClosureTarget

/-!
Static re-examination at the original fixed corridor. The original completion
is an explicit input, not constructed here. Native lawful values are defined
by selection and induced exposure, BEFORE and independently of that input.
No source-existence axiom, image-defined target, kappa or naturality claim.
-/
namespace GM.NativeCorridorFormation.NativeTarget.StaticReplay

universe u
variable {V : SupportVocabulary.{u}} {F : FormationRules V}
  {S : CompletionSemantics F} {c : Corridor F}

def Lawful (E : ExposureReadout S c) (v : ClosureValue E) : Prop :=
  ∃ s : S.Selected c v.1, v.2 = E.inducedValue v.1 s

def LawfulTarget (E : ExposureReadout S c) := {v : ClosureValue E // Lawful E v}

def asLawful (E : ExposureReadout S c) (w : Completion S c) : LawfulTarget E :=
  ⟨target E w, ⟨w.selection_law, E.denotes_induced w⟩⟩

theorem selected_law (E : ExposureReadout S c) (t : LawfulTarget E) :
    S.Selected c t.val.1 := by
  obtain ⟨s, _⟩ := t.property
  exact s

theorem exposure_law (E : ExposureReadout S c) (t : LawfulTarget E) :
    t.val.2 = E.inducedValue t.val.1 (selected_law E t) := by
  obtain ⟨s, hs⟩ := t.property
  exact hs

variable (E : ExposureReadout S c)
  (unique : ∀ z₁ z₂, S.Selected c z₁ → S.Selected c z₂ → z₁ = z₂)

private theorem transport_induced {z z' : c.support.Carrier} (h : z = z')
    (e : S.Exposure c z) (he : S.Induced c z e) :
    S.Induced c z' (h ▸ e) := by
  cases h
  exact he

private theorem transport_raw_heq {z z' : c.support.Carrier} (h : z = z')
    (e : S.Exposure c z) : HEq (h ▸ e) e := by
  cases h
  rfl

/-- Retain the supplied raw exposure, transported along source-selected equality.
No independent realization/availability function is assumed. -/
def lift (w₀ : Completion S c) (t : LawfulTarget E) : Completion S c :=
  let h := unique w₀.selected t.val.1 w₀.selection_law (selected_law E t)
  { selected := t.val.1
    selection_law := selected_law E t
    exposure := h ▸ w₀.exposure
    exposure_law := transport_induced h w₀.exposure w₀.exposure_law }

theorem lift_selected (w₀ : Completion S c) (t : LawfulTarget E) :
    (lift E unique w₀ t).selected = t.val.1 := rfl

theorem lift_raw_exposure_retained (w₀ : Completion S c) (t : LawfulTarget E) :
    HEq (lift E unique w₀ t).exposure w₀.exposure := by
  exact transport_raw_heq
    (unique w₀.selected t.val.1 w₀.selection_law (selected_law E t)) w₀.exposure

theorem target_lift (w₀ : Completion S c) (t : LawfulTarget E) :
    target E (lift E unique w₀ t) = t.val := by
  apply Sigma.ext (x := target E (lift E unique w₀ t)) (y := t.val)
    (lift_selected E unique w₀ t)
  exact heq_of_eq ((E.denotes_induced (lift E unique w₀ t)).trans
    (exposure_law E t).symm)

include unique in
theorem every_lawful_target_lifts (w₀ : Completion S c) (t : LawfulTarget E) :
    ∃ w : Completion S c, target E w = t.val :=
  ⟨lift E unique w₀ t, target_lift E unique w₀ t⟩

/-- Every lawful completion of the unchanged source is an admitted replay.
Admission mentions neither a chosen completion nor target equality. -/
def Replay (_t : LawfulTarget E) := Completion S c

theorem replay_nonempty (w₀ : Completion S c) (t : LawfulTarget E) :
    Nonempty (Replay E t) := ⟨w₀⟩

include unique in
theorem replay_preserves (w₀ : Completion S c) (t : LawfulTarget E)
    (w : Replay E t) : target E w = t.val :=
  (target_coherent E unique w (lift E unique w₀ t)).trans
    (target_lift E unique w₀ t)

/-- Fixed-context input indexing, not a new native carrier or native phase. -/
def SourceContext (c : Corridor F) := {d : Corridor F // d = c}

def Domain := SourceContext c ⊕ LawfulTarget E

def includeTarget (t : LawfulTarget E) : Domain E := .inr t

/-- The completed branch performs lawful source re-examination via lift; it
is not defined to return its input target unchanged. -/
def normalize (w₀ : Completion S c) : Domain E → LawfulTarget E
  | .inl _ => asLawful E w₀
  | .inr t => asLawful E (lift E unique w₀ t)

theorem normalize_include (w₀ : Completion S c) (t : LawfulTarget E) :
    normalize E unique w₀ (includeTarget E t) = t := by
  apply Subtype.ext
  exact target_lift E unique w₀ t

def retract (w₀ : Completion S c) (d : Domain E) : Domain E :=
  includeTarget E (normalize E unique w₀ d)

theorem retract_idempotent (w₀ : Completion S c) (d : Domain E) :
    retract E unique w₀ (retract E unique w₀ d) = retract E unique w₀ d := by
  unfold retract
  rw [normalize_include]

theorem normalization_independent (w₀ w₁ : Completion S c) (d : Domain E) :
    normalize E unique w₀ d = normalize E unique w₁ d := by
  cases d with
  | inl i =>
    apply Subtype.ext
    exact target_coherent E unique w₀ w₁
  | inr t =>
    change normalize E unique w₀ (includeTarget E t) =
      normalize E unique w₁ (includeTarget E t)
    rw [normalize_include, normalize_include]

end GM.NativeCorridorFormation.NativeTarget.StaticReplay
