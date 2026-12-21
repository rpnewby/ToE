import AtlasSourceAction

/-! Final application at the original-language-relative source scope.
No upstream generating proof, operational Cycle0 event or kappa is asserted.
All premises and native meanings are bound in ORIGINAL-LANGUAGE-CONCLUSION-MAP.
-/
namespace GM.NativeCorridorFormation.AtlasPrimitive.Language
open JointTranslation NativeTarget SourceRelativeCertificate NativeTarget.StaticReplay
universe u
variable {H : Type u} {X : H → Type u} (L : Language H X)
  (h : H) (pr : L.Provenance h) (ph : L.Phase h)
  (N : L.ValueLanguage h) {Aut0 : Type u} (A : L.ActionLanguage h Aut0)

/-- One original occurrence supplies the dependent certificate, p0, native
value and static governance for every original source action. -/
theorem original_native_conclusion (positive : L.PositiveLaw h) :
    ∃ z : X h, ∃ e : L.Exposure h z, ∃ ad : L.Admitted h,
    ∃ s : L.Selected h z, ∃ i : L.Induced h z e, ∃ co : L.Coherent h z e,
      let c := L.corridor h pr ph ad
      let E := L.readout h pr ph ad N
      let cert := L.certificate h pr ph ad N z e s i co
      (L.Phase h ∧ L.Admitted h ∧ Nonempty (X h)) ∧
      (forget cert.resolution.val = ⟨z,e⟩) ∧
      (value L.conditions c E N.unique cert = ⟨z,N.denote z e s i⟩) ∧
      (∀ other : Certificate L.conditions c E N.unique,
        value L.conditions c E N.unique other = ⟨z,N.denote z e s i⟩) ∧
      (∀ g : Aut0, ∀ d : Domain E,
        normalize E N.unique cert.resolution.val
          (Transport.domain E (L.actionComponents h pr ph ad A g) d) =
        Transport.value E (L.actionComponents h pr ph ad A g)
          (normalize E N.unique cert.resolution.val d)) ∧
      (∀ g : Aut0, ∀ d : Domain E,
        retract E N.unique cert.resolution.val
          (Transport.domain E (L.actionComponents h pr ph ad A g) d) =
        Transport.domain E (L.actionComponents h pr ph ad A g)
          (retract E N.unique cert.resolution.val d)) ∧
      Gov L.conditions c E N.unique cert.resolution := by
  obtain ⟨z,e,ad,s,i,co⟩ := positive
  refine ⟨z,e,ad,s,i,co,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨ph,ad,⟨z⟩⟩
  · exact L.certificate_preserves_source_pair h pr ph ad N z e s i co
  · exact L.certificate_native_value h pr ph ad N z e s i co
  · intro other
    exact (all_certificate_values L.conditions (L.corridor h pr ph ad)
      (L.readout h pr ph ad N) N.unique other
      (L.certificate h pr ph ad N z e s i co)).trans
      (L.certificate_native_value h pr ph ad N z e s i co)
  · intro g d
    exact (L.certificate h pr ph ad N z e s i co).governance.naturality
      (L.qualifiedAction h pr ph ad A g) d
  · intro g d
    exact (L.certificate h pr ph ad N z e s i co).governance.retraction_naturality
      (L.qualifiedAction h pr ph ad A g) d
  · exact (L.certificate h pr ph ad N z e s i co).governance

#print axioms original_native_conclusion
end GM.NativeCorridorFormation.AtlasPrimitive.Language
