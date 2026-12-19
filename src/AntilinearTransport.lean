import Mathlib

/-!
# Linear and antilinear parts, and their transport by a comparison map (D24 structure)

The owner's item 5 (19 December 2026): under realification the corrected Higgs coefficient must
have the D24 antilinear block form, and its Nambu-doubled operator must be the image of the
native construction under `I ⊕ Ī`. This module proves the structural part, for any real-linear
map between spaces with complex structures (`J² = -1`).

* `linPart`, `antiPart`: `X = (X - J' X J)/2 + (X + J' X J)/2`; the first part commutes with the
  complex structures (`linPart_comm`), the second anticommutes (`antiPart_anticomm`), and they sum
  to `X` (`lin_add_anti`).
* `decomp_unique`: the decomposition is unique. A real-linear map is the sum of a complex-linear
  and an antilinear map in exactly one way.
* `transport_lin`, `transport_anti`: if `I : E → M` and `I' : E' → M'` intertwine the complex
  structures, the parts of the transported map `I' ∘ X ∘ I⁻¹` are the transported parts. So the
  antilinear block seen on the matter side is exactly the image of the antilinear part of the
  native operator, and the complex-linear block likewise: an intertwining equivalence neither
  creates nor destroys antilinear content.
* `nambu_comm`: on the doubled space `M × M` with complex structure `J ⊕ -J` (the conjugate copy),
  the operator `(u, v) ↦ (A u + B v, B u + A v)` with `A` linear and `B` antilinear commutes with
  `J ⊕ -J`; so the Nambu-doubled form of `A + B` is complex-linear on the doubled carrier.

Reading. This shows that D24's antilinear block form is forced by the decomposition and is
carried across by any intertwining equivalence, so D24 realises the identified `J` and does not generate it.
It does not show that the admitted Higgs coefficient's antilinear part equals the D24 table entry
by entry; that needs the admitted coefficient and a chosen comparison map (`NativeComparison`),
and is numerical work on the native source.

Corrections from independent review (19 Dec, Codex, review.json sha256 efe634cd, SURVIVES WITH
CORRECTION): the transport theorems need linear equivalences. `NativeComparison` comparison maps
are defined on the whole spine space and vanish on `ker J`, so they apply here only after
restriction to the lasting sector with an invertible matrix (or passage to a quotient), with the
operator acting on that sector; that step is not formalised, and the reading "carried across by
any comparison map" holds only in that restricted sense. `nambu_comm` is a pointwise identity;
it does not bundle the doubled operator or prove uniqueness (diag(1, 0) also commutes), and no
bilinear form, duality, adjoint, fermionic sign or normalisation is fixed, so no particular
bilinear or Hamiltonian representation is claimed. The construction takes `J` as input: it is
compatible with a D24 realisation if the concrete identifications hold and does not decide
whether some other construction recovers `J`. `decomp_unique` does not use the hypothesis on `J`.

Classification: characterisation (structural part of item 5).
-/

namespace ToE.AntilinearTransport

variable {E F E' F' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup E'] [Module ℝ E'] [AddCommGroup F'] [Module ℝ F']

/-- The complex-linear part of `X : E → F` for complex structures `J` on `E`, `J'` on `F`. -/
noncomputable def linPart (J : E →ₗ[ℝ] E) (J' : F →ₗ[ℝ] F) (X : E →ₗ[ℝ] F) : E →ₗ[ℝ] F :=
  (1 / 2 : ℝ) • (X - J' ∘ₗ X ∘ₗ J)

/-- The antilinear part. -/
noncomputable def antiPart (J : E →ₗ[ℝ] E) (J' : F →ₗ[ℝ] F) (X : E →ₗ[ℝ] F) : E →ₗ[ℝ] F :=
  (1 / 2 : ℝ) • (X + J' ∘ₗ X ∘ₗ J)

variable {J : E →ₗ[ℝ] E} {J' : F →ₗ[ℝ] F}

theorem lin_add_anti (X : E →ₗ[ℝ] F) : linPart J J' X + antiPart J J' X = X := by
  ext x
  simp only [linPart, antiPart, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply]
  rw [← smul_add, show X x - J' (X (J x)) + (X x + J' (X (J x))) = (2 : ℝ) • X x by
    rw [two_smul]; abel, smul_smul]
  norm_num

theorem linPart_comm (hJ : ∀ x, J (J x) = -x) (hJ' : ∀ y, J' (J' y) = -y) (X : E →ₗ[ℝ] F) :
    linPart J J' X ∘ₗ J = J' ∘ₗ linPart J J' X := by
  ext x
  simp only [linPart, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply, hJ,
    map_neg, map_smul, map_sub, hJ']
  congr 1
  abel

theorem antiPart_anticomm (hJ : ∀ x, J (J x) = -x) (hJ' : ∀ y, J' (J' y) = -y)
    (X : E →ₗ[ℝ] F) : antiPart J J' X ∘ₗ J = -(J' ∘ₗ antiPart J J' X) := by
  ext x
  simp only [antiPart, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, hJ,
    map_neg, map_smul, map_add, hJ', LinearMap.neg_apply]
  rw [← smul_neg]
  congr 1
  abel

/-- **Uniqueness.** If `X = A + B` with `A` commuting and `B` anticommuting with the complex
structures, then `A` and `B` are the linear and antilinear parts. -/
theorem decomp_unique (_hJ : ∀ x, J (J x) = -x) (hJ' : ∀ y, J' (J' y) = -y)
    {A B : E →ₗ[ℝ] F} (hA : A ∘ₗ J = J' ∘ₗ A) (hB : B ∘ₗ J = -(J' ∘ₗ B)) :
    linPart J J' (A + B) = A ∧ antiPart J J' (A + B) = B := by
  have hA' : ∀ x, J' (A (J x)) = -A x := fun x => by
    have := congrArg (fun f => J' (f x)) hA
    simp only [LinearMap.comp_apply] at this; rw [this, hJ']
  have hB' : ∀ x, J' (B (J x)) = B x := fun x => by
    have := congrArg (fun f => J' (f x)) hB
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg] at this; rw [this, hJ', neg_neg]
  constructor <;> ext x <;>
    simp only [linPart, antiPart, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, map_add, hA', hB'] <;>
    · rw [show ∀ v : F, (1 / 2 : ℝ) • v = (2 : ℝ)⁻¹ • v from fun v => by norm_num]
      first
        | rw [show A x + B x - (-A x + B x) = (2 : ℝ) • A x by rw [two_smul]; abel]
        | rw [show A x + B x + (-A x + B x) = (2 : ℝ) • B x by rw [two_smul]; abel]
      rw [smul_smul]; norm_num

/-! ### Transport by comparison maps -/

variable {K : E' →ₗ[ℝ] E'} {K' : F' →ₗ[ℝ] F'}

/-- The transported map `I' ∘ X ∘ I⁻¹`, for linear equivalences `I : E ≃ E'`, `I' : F ≃ F'`. -/
def transport (I : E ≃ₗ[ℝ] E') (I' : F ≃ₗ[ℝ] F') (X : E →ₗ[ℝ] F) : E' →ₗ[ℝ] F' :=
  I'.toLinearMap ∘ₗ X ∘ₗ I.symm.toLinearMap

theorem transport_JJ (I : E ≃ₗ[ℝ] E') (I' : F ≃ₗ[ℝ] F') (hI : ∀ x, I (J x) = K (I x))
    (hI' : ∀ y, I' (J' y) = K' (I' y)) (X : E →ₗ[ℝ] F) (z : E') :
    I' (J' (X (J (I.symm z)))) = K' (transport I I' X (K z)) := by
  have hz : J (I.symm z) = I.symm (K z) := by
    apply I.injective; rw [hI, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [transport, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hz, hI']

/-- **Transport of the linear part.** -/
theorem transport_lin (I : E ≃ₗ[ℝ] E') (I' : F ≃ₗ[ℝ] F') (hI : ∀ x, I (J x) = K (I x))
    (hI' : ∀ y, I' (J' y) = K' (I' y)) (X : E →ₗ[ℝ] F) :
    transport I I' (linPart J J' X) = linPart K K' (transport I I' X) := by
  ext z
  have h := transport_JJ I I' hI hI' X z
  simp only [transport, linPart, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
    LinearMap.sub_apply, map_smul, map_sub] at h ⊢
  rw [h]

/-- **Transport of the antilinear part.** The antilinear block on the target is the image of
the native antilinear part. -/
theorem transport_anti (I : E ≃ₗ[ℝ] E') (I' : F ≃ₗ[ℝ] F') (hI : ∀ x, I (J x) = K (I x))
    (hI' : ∀ y, I' (J' y) = K' (I' y)) (X : E →ₗ[ℝ] F) :
    transport I I' (antiPart J J' X) = antiPart K K' (transport I I' X) := by
  ext z
  have h := transport_JJ I I' hI hI' X z
  simp only [transport, antiPart, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
    LinearMap.add_apply, map_smul, map_add] at h ⊢
  rw [h]

/-! ### Nambu doubling -/

/-- **The Nambu-doubled operator is complex-linear.** On `F × F` with complex structure
`J' ⊕ -J'`, the operator `(u, v) ↦ (A u + B v, B u + A v)` with `A` linear and `B` antilinear
commutes with the doubled complex structure. -/
theorem nambu_comm {A B : F →ₗ[ℝ] F} (hA : A ∘ₗ J' = J' ∘ₗ A) (hB : B ∘ₗ J' = -(J' ∘ₗ B))
    (u v : F) :
    (A (J' u) + B (-J' v), B (J' u) + A (-J' v)) = (J' (A u + B v), -J' (B u + A v)) := by
  have hA' : ∀ x, A (J' x) = J' (A x) := fun x => congrArg (fun f => f x) hA
  have hB' : ∀ x, B (J' x) = -J' (B x) := fun x => congrArg (fun f => f x) hB
  simp only [map_neg, hA', hB', map_add]
  refine Prod.ext ?_ ?_ <;> simp only <;> abel

end ToE.AntilinearTransport
