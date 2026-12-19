import Mathlib
import NativeComparison
import AntilinearTransport

/-!
# The comparison map restricted to the lasting sector is an equivalence

The independent review of `AntilinearTransport` (19 December 2026) found that its transport
theorems, which need linear equivalences, do not apply directly to `NativeComparison` maps: those
are defined on the whole space and vanish on `ker J`. This module supplies the missing step.

For a complex frame `e` of `J` that spans `range J` (`hspan`):
* `range_inf_ker`: `range J` and `ker J` meet only in `0` (skewness).
* `Phi_mem_range`, `eq_Phi_of_mem`: every frame combination lies in `range J`, and every vector
  of `range J` is the frame combination of its own coordinates.
* `J_sq_range`: `J² = -1` on `range J`.
* `lastingEquiv`: the frame coordinates restricted to `range J` form a real-linear equivalence
  `range J ≃ ℂ^d`; `lastingEquiv_J`: it takes `J` (restricted, `Jr`) to multiplication by `i`.
* `matEquiv`: every comparison map whose matrix is invertible restricts to an equivalence of the
  same kind (`matEquiv_J`).
* `lasting_anti`: so `AntilinearTransport.transport_anti` applies: for any operator on the
  lasting sector, the antilinear part of its image under any such comparison is the image of its
  antilinear part.
* `lastingEquiv4`, `lasting_anti4`: the `n = 4` instance, on the ten-dimensional lasting sector of
  the three-cycle.

Scope: the operator must act on the lasting sector (map `range J` to itself or to another space
with a complex structure); an operator on the whole spine space must first be restricted or
compressed, which is a choice this module does not make.

Independent review (19 Dec, Codex, review.json sha256 e386b2ed, SURVIVES WITH CORRECTION): every
restricted claim survives and the `n = 4` sector was rechecked by exact arithmetic. The repair is
the narrower statement: for every real-linear endomorphism of `range J` (under `IsFrame` and
`hspan`), both parts transport through any pair of restricted comparisons with invertible frame
matrices. The unrestricted earlier claim stays false (`W = 0` is a comparison map). If an
operator preserves `range J`, restricting it is canonical; otherwise the hypotheses give the
canonical orthogonal projection `Phi ∘ chiL = -J²`, and studying the compression loses any
kernel component of the output, so it does not represent the whole operator; this module does not
choose it.

Classification: derivation (the restriction step that `AntilinearTransport` assumed).
-/

namespace ToE.LastingComparison

open ToE.NativeComplex ToE.NativeComparison ToE.AntilinearTransport
open scoped InnerProductSpace Matrix

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ} {J : E →ₗ[ℝ] E} {e : Fin d → E}

theorem range_inf_ker (h : IsFrame J e) {x : E} (hr : x ∈ LinearMap.range J) (hk : J x = 0) :
    x = 0 := by
  obtain ⟨y, rfl⟩ := hr
  have : ⟪J y, J y⟫_ℝ = 0 := by rw [skew_adj h.skew, hk, inner_zero_right, neg_zero]
  exact inner_self_eq_zero.1 this

theorem Phi_mem_range (h : IsFrame J e) (z : Fin d → ℂ) : Phi J e z ∈ LinearMap.range J :=
  ⟨-J (Phi J e z), by rw [map_neg, JJ_Phi h, neg_neg]⟩

theorem eq_Phi_of_mem (h : IsFrame J e) (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0)
    {x : E} (hr : x ∈ LinearMap.range J) : x = Phi J e (chiL J e x) := by
  have hm : x - Phi J e (chiL J e x) ∈ LinearMap.range J :=
    Submodule.sub_mem _ hr (Phi_mem_range h _)
  exact sub_eq_zero.1 (range_inf_ker h hm (hspan x))

theorem J_sq_range (h : IsFrame J e) (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0)
    {x : E} (hr : x ∈ LinearMap.range J) : J (J x) = -x := by
  rw [eq_Phi_of_mem h hspan hr, JJ_Phi h]

/-- `J` restricted to its range. -/
def Jr (J : E →ₗ[ℝ] E) : LinearMap.range J →ₗ[ℝ] LinearMap.range J :=
  J.restrict fun x _ => LinearMap.mem_range_self J x

theorem Jr_apply (x : LinearMap.range J) : ((Jr J x : LinearMap.range J) : E) = J x := rfl

theorem Jr_sq (h : IsFrame J e) (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0)
    (x : LinearMap.range J) : Jr J (Jr J x) = -x :=
  Subtype.ext (J_sq_range h hspan x.2)

/-- A comparison map restricted to the lasting sector. -/
def restr (I : E →ₗ[ℝ] (Fin d → ℂ)) (J : E →ₗ[ℝ] E) : LinearMap.range J →ₗ[ℝ] (Fin d → ℂ) :=
  I.domRestrict (LinearMap.range J)

theorem chi_bijective (h : IsFrame J e) (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0) :
    Function.Bijective (restr (chiL J e) J) := by
  refine ⟨fun x y hxy => Subtype.ext ?_, fun z => ⟨⟨Phi J e z, Phi_mem_range h z⟩, chi_Phi h z⟩⟩
  have hx := eq_Phi_of_mem h hspan x.2
  have hy := eq_Phi_of_mem h hspan y.2
  change chiL J e x = chiL J e y at hxy
  rw [hx, hy, hxy]

/-- **The frame coordinates on the lasting sector are an equivalence onto `ℂ^d`.** -/
noncomputable def lastingEquiv (h : IsFrame J e)
    (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0) : LinearMap.range J ≃ₗ[ℝ] (Fin d → ℂ) :=
  LinearEquiv.ofBijective (restr (chiL J e) J) (chi_bijective h hspan)

/-- The target complex structure: multiplication by `i`. -/
def iMul (d : ℕ) : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) :=
  (LinearMap.lsmul ℂ (Fin d → ℂ) Complex.I).restrictScalars ℝ

theorem iMul_apply (z : Fin d → ℂ) : iMul d z = Complex.I • z := rfl

theorem iMul_sq (z : Fin d → ℂ) : iMul d (iMul d z) = -z := by
  simp [iMul_apply, smul_smul]

theorem lastingEquiv_J (h : IsFrame J e) (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0)
    (x : LinearMap.range J) : lastingEquiv h hspan (Jr J x) = iMul d (lastingEquiv h hspan x) :=
  chi_J h x

/-- **Any comparison with invertible matrix restricts to an equivalence.** -/
noncomputable def matEquiv (h : IsFrame J e) (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0)
    (W : Matrix (Fin d) (Fin d) ℂ) (hW : IsUnit W.det) :
    LinearMap.range J ≃ₗ[ℝ] (Fin d → ℂ) :=
  LinearEquiv.ofBijective (restr (ofMat J e W) J) (by
    have hu : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).2 hW
    have hb : Function.Bijective W.mulVec :=
      ⟨Matrix.mulVec_injective_iff_isUnit.2 hu, Matrix.mulVec_surjective_iff_isUnit.2 hu⟩
    exact hb.comp (chi_bijective h hspan))

theorem matEquiv_apply (h : IsFrame J e) (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0)
    (W : Matrix (Fin d) (Fin d) ℂ) (hW : IsUnit W.det) (x : LinearMap.range J) :
    matEquiv h hspan W hW x = ofMat J e W x := rfl

theorem matEquiv_J (h : IsFrame J e) (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0)
    (W : Matrix (Fin d) (Fin d) ℂ) (hW : IsUnit W.det) (x : LinearMap.range J) :
    matEquiv h hspan W hW (Jr J x) = iMul d (matEquiv h hspan W hW x) := by
  rw [matEquiv_apply, matEquiv_apply, iMul_apply]
  exact (ofMat_intertwiner h W).1 x

/-- **Transport of the antilinear part through a lasting comparison.** For an operator `X` on the
lasting sector and comparisons `I`, `I'` with invertible matrices, the antilinear part of
`I' ∘ X ∘ I⁻¹` is the image of the antilinear part of `X`. -/
theorem lasting_anti (h : IsFrame J e) (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0)
    (W W' : Matrix (Fin d) (Fin d) ℂ) (hW : IsUnit W.det) (hW' : IsUnit W'.det)
    (X : LinearMap.range J →ₗ[ℝ] LinearMap.range J) :
    transport (matEquiv h hspan W hW) (matEquiv h hspan W' hW') (antiPart (Jr J) (Jr J) X) =
      antiPart (iMul d) (iMul d) (transport (matEquiv h hspan W hW) (matEquiv h hspan W' hW') X) :=
  transport_anti _ _ (matEquiv_J h hspan W hW) (matEquiv_J h hspan W' hW') X

theorem lasting_lin (h : IsFrame J e) (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0)
    (W W' : Matrix (Fin d) (Fin d) ℂ) (hW : IsUnit W.det) (hW' : IsUnit W'.det)
    (X : LinearMap.range J →ₗ[ℝ] LinearMap.range J) :
    transport (matEquiv h hspan W hW) (matEquiv h hspan W' hW') (linPart (Jr J) (Jr J) X) =
      linPart (iMul d) (iMul d) (transport (matEquiv h hspan W hW) (matEquiv h hspan W' hW') X) :=
  transport_lin _ _ (matEquiv_J h hspan W hW) (matEquiv_J h hspan W' hW') X

/-! ### `n = 4` -/

/-- The ten-dimensional lasting sector of the three-cycle, as `ℂ⁵`. -/
noncomputable def lastingEquiv4 : LinearMap.range J4 ≃ₗ[ℝ] (Fin 5 → ℂ) :=
  lastingEquiv frame4 span4

theorem lastingEquiv4_J (x : LinearMap.range J4) :
    lastingEquiv4 (Jr J4 x) = iMul 5 (lastingEquiv4 x) :=
  lastingEquiv_J frame4 span4 x

theorem lasting_anti4 (W W' : Matrix (Fin 5) (Fin 5) ℂ) (hW : IsUnit W.det)
    (hW' : IsUnit W'.det) (X : LinearMap.range J4 →ₗ[ℝ] LinearMap.range J4) :
    transport (matEquiv frame4 span4 W hW) (matEquiv frame4 span4 W' hW') (antiPart (Jr J4) (Jr J4) X) =
      antiPart (iMul 5) (iMul 5)
        (transport (matEquiv frame4 span4 W hW) (matEquiv frame4 span4 W' hW') X) :=
  lasting_anti frame4 span4 W W' hW hW' X

end

end ToE.LastingComparison
