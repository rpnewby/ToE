import AtlasPrimitiveInterpretation
import SourceRelativeCertificate

/-! Original native-value interpretation. See ATLAS-VALUE-SOURCE-MAP.md.
Canonical native values are distinct from raw exposure presentations.
Source laws are local inputs; this does not prove their generating derivation.
-/
namespace GM.NativeCorridorFormation.AtlasPrimitive.Language
open JointTranslation NativeTarget SourceRelativeCertificate
universe u
variable {H : Type u} {X : H → Type u} (L : Language H X)

structure ValueLanguage (h : H) where
  NativeValue : X h → Type u
  canonical : (z : X h) → L.Selected h z → NativeValue z
  denote : (z : X h) → (e : L.Exposure h z) →
    L.Selected h z → L.Induced h z e → NativeValue z
  induced_denotes : ∀ z e (s : L.Selected h z) (i : L.Induced h z e),
    denote z e s i = canonical z s
  unique : ∀ z w, L.Selected h z → L.Selected h w → z = w

variable (h : H) (pr : L.Provenance h) (ph : L.Phase h) (ad : L.Admitted h)
  (N : L.ValueLanguage h)

def readout : ExposureReadout L.semantics (L.corridor h pr ph ad) where
  NativeExposure := N.NativeValue
  inducedValue := N.canonical
  read w := N.denote w.selected w.exposure w.selection_law w.exposure_law
  denotes_induced w := N.induced_denotes w.selected w.exposure w.selection_law w.exposure_law

def certificate (z : X h) (e : L.Exposure h z)
    (s : L.Selected h z) (i : L.Induced h z e) (co : L.Coherent h z e) :=
  assemble L.conditions (L.corridor h pr ph ad) (L.readout h pr ph ad N) N.unique
    ⟨z,e⟩ (L.joint_from_occurrence h pr ph ad z e s i co)

theorem certificate_preserves_source_pair (z : X h) (e : L.Exposure h z)
    (s : L.Selected h z) (i : L.Induced h z e) (co : L.Coherent h z e) :
    forget (L.certificate h pr ph ad N z e s i co).resolution.val = ⟨z,e⟩ := rfl

theorem certificate_native_value (z : X h) (e : L.Exposure h z)
    (s : L.Selected h z) (i : L.Induced h z e) (co : L.Coherent h z e) :
    value L.conditions (L.corridor h pr ph ad) (L.readout h pr ph ad N) N.unique
      (L.certificate h pr ph ad N z e s i co) = ⟨z,N.denote z e s i⟩ := rfl

theorem all_original_values_equal
    (w₁ w₂ : Completion L.semantics (L.corridor h pr ph ad)) :
    (⟨w₁.selected,N.denote w₁.selected w₁.exposure w₁.selection_law w₁.exposure_law⟩ :
      (z : X h) × N.NativeValue z) =
    ⟨w₂.selected,N.denote w₂.selected w₂.exposure w₂.selection_law w₂.exposure_law⟩ :=
  target_coherent (L.readout h pr ph ad N) N.unique w₁ w₂

/-- Consumes the original same-source law, not a final Certificate or Gov.
Governance here is at the checked QualifiedAction scope, not an assertion
that every native source automorphism has yet been interpreted there. -/
theorem original_law_certificate (law : L.PositiveLaw h) :
    ∃ ad : L.Admitted h,
      Nonempty (Certificate L.conditions (L.corridor h pr ph ad)
        (L.readout h pr ph ad N) N.unique) := by
  obtain ⟨z,e,ad,s,i,co⟩ := law
  exact ⟨ad,⟨L.certificate h pr ph ad N z e s i co⟩⟩

#print axioms original_law_certificate
#print axioms all_original_values_equal
#print axioms certificate_native_value
end GM.NativeCorridorFormation.AtlasPrimitive.Language
