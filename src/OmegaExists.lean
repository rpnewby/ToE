import Mathlib
import OperatorSpine
import SpineJoin

/-!
# ω has an image: existence of the resolvent

`OperatorSpine` proves ω = J_{λ𝒯} returns at most one image and cited Minty's theorem for
existence. Here existence is proved directly for the spine as it stands, without Minty.

* `proj_exists`, `proj_nonexp`: on a nonempty closed convex set in a real Hilbert space the
  nearest point exists and the map to it never increases distances.
* `resolvent_exists`: for κ the normal cone of such a set, any continuous linear coupling τ and
  linear forcing σ, the resolvent of κ + τ + σ has an image at every point once λ‖τ‖ < 1 (a
  Banach fixed point of z ↦ P_K(z − λ(τx + c))).
* `spine_resolvent_exists`: at closure (`SpineJoin`: doubly stochastic K, τ = κ self-action
  coupled with its adjoint, ‖τ‖ ≤ 2), ω has exactly one image for every input when 0 < λ < 1/2.
-/

namespace ToE.OmegaExists

open ToE.OperatorSpine ToE.SpineJoin
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem proj_exists {K : Set F} (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (u : F) : ∃ v ∈ K, ∀ w ∈ K, ⟪u - v, w - v⟫_ℝ ≤ 0 := by
  obtain ⟨v, hv, heq⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv u
  exact ⟨v, hv, (norm_eq_iInf_iff_real_inner_le_zero hcv hv).1 heq⟩

/-- The nearest point of K. -/
noncomputable def proj {K : Set F} (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (u : F) : F := Classical.choose (proj_exists hne hcl hcv u)

theorem proj_mem {K : Set F} (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K) (u : F) :
    proj hne hcl hcv u ∈ K := (Classical.choose_spec (proj_exists hne hcl hcv u)).1

theorem proj_inner {K : Set F} (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (u : F) : ∀ w ∈ K, ⟪u - proj hne hcl hcv u, w - proj hne hcl hcv u⟫_ℝ ≤ 0 :=
  (Classical.choose_spec (proj_exists hne hcl hcv u)).2

theorem proj_nonexp {K : Set F} (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (u w : F) : ‖proj hne hcl hcv u - proj hne hcl hcv w‖ ≤ ‖u - w‖ := by
  set a := proj hne hcl hcv u
  set b := proj hne hcl hcv w
  have h1 := proj_inner hne hcl hcv u b (proj_mem hne hcl hcv w)
  have h2 := proj_inner hne hcl hcv w a (proj_mem hne hcl hcv u)
  set d := a - b
  have hba : b - a = -d := by simp [d]
  rw [hba, inner_neg_right] at h1
  have e : u - w = (u - a) - (w - b) + d := by simp [d]; abel
  have key : ‖d‖ ^ 2 ≤ ⟪u - w, d⟫_ℝ := by
    rw [e, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  have hcs := real_inner_le_norm (u - w) d
  by_cases hd : ‖d‖ = 0
  · rw [hd]; exact norm_nonneg _
  · have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
    nlinarith

/-- The resolvent of κ + τ + σ has an image at every point when λ‖τ‖ < 1. -/
theorem resolvent_exists {K : Set F} (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (L : F →L[ℝ] F) (c z : F) {lam : ℝ} (hl : 0 < lam) (hlL : lam * ‖L‖ < 1) :
    (resolvent (addOp (addOp (normalCone K) (linOp L)) (subdiff (linForce c))) lam z).Nonempty := by
  let T : F → F := fun x => proj hne hcl hcv (z - lam • (L x + c))
  have hk : 0 ≤ lam * ‖L‖ := mul_nonneg hl.le (norm_nonneg _)
  have hlip : LipschitzWith (Real.toNNReal (lam * ‖L‖)) T := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hk]
    refine (proj_nonexp hne hcl hcv _ _).trans ?_
    have : z - lam • (L x + c) - (z - lam • (L y + c)) = -(lam • L (x - y)) := by
      rw [map_sub, smul_sub, smul_add, smul_add]; abel
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hl.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (L.le_opNorm _) hl.le
  have hc : ContractingWith (Real.toNNReal (lam * ‖L‖)) T := by
    refine ⟨?_, hlip⟩
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hk]
    exact hlL
  have : Nonempty F := ⟨0⟩
  set x := ContractingWith.fixedPoint T hc
  have hx : T x = x := ContractingWith.fixedPoint_isFixedPt hc
  set v := z - lam • (L x + c)
  have hpx : proj hne hcl hcv v = x := hx
  refine ⟨x, (lam⁻¹ • (v - x) + L x) + c, ⟨lam⁻¹ • (v - x) + L x,
    ⟨lam⁻¹ • (v - x), ⟨?_, fun w hw => ?_⟩, L x, rfl, rfl⟩, c, fun y => ?_, rfl⟩, ?_⟩
  · rw [← hpx]; exact proj_mem hne hcl hcv v
  · rw [real_inner_smul_left]
    have := proj_inner hne hcl hcv v w hw
    rw [hpx] at this
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hl.le) this
  · simp only [linForce]; rw [inner_sub_right]; linarith
  · rw [smul_add, smul_add, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
    simp only [v, smul_add]; abel

/-! ## At closure -/

variable {n : Type} [Fintype n] [DecidableEq n]

theorem K_convex : Convex ℝ (K n) := by
  let f : Matrix n n ℝ →ₗ[ℝ] E n :=
    { toFun := toE, map_add' := toE_add, map_smul' := toE_smul }
  exact (convex_doublyStochastic).linear_image f

theorem K_closed : IsClosed (K n) := by
  let f : Matrix n n ℝ →ₗ[ℝ] E n :=
    { toFun := toE, map_add' := toE_add, map_smul' := toE_smul }
  have hcpt : IsCompact (doublyStochastic ℝ n : Set (Matrix n n ℝ)) := by
    have hfin : Set.Finite {P : Matrix n n ℝ | ∃ σ : Equiv.Perm n, σ.permMatrix ℝ = P} :=
      Set.finite_range _
    rw [doublyStochastic_eq_convexHull_permMatrix]
    exact hfin.isCompact_convexHull (𝕜 := ℝ)
  have hf : Continuous f := LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) f
  exact (hcpt.image hf).isClosed

theorem K_nonempty : (K n).Nonempty := ⟨_, ⟨_, permMatrix_mem_doublyStochastic (σ := 1), rfl⟩⟩

theorem tau_norm_le (σ : Equiv.Perm n) : ‖tau σ‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  simp only [tau]
  refine (norm_sub_le _ _).trans ?_
  simp [two_mul]

/-- At closure ω has exactly one image for every input, for 0 < λ < 1/2. -/
theorem spine_resolvent_exists (σ : Equiv.Perm n) (c z : E n) {lam : ℝ} (hl : 0 < lam)
    (h2 : lam < 1 / 2) :
    ∃ x, x ∈ resolvent (addOp (addOp (normalCone (K n)) (linOp (tau σ)))
      (subdiff (linForce c))) lam z ∧
      ∀ y ∈ resolvent (addOp (addOp (normalCone (K n)) (linOp (tau σ)))
        (subdiff (linForce c))) lam z, y = x := by
  have hlL : lam * ‖tau σ‖ < 1 := by nlinarith [tau_norm_le σ, norm_nonneg (tau σ)]
  obtain ⟨x, hx⟩ := resolvent_exists K_nonempty K_closed K_convex (tau σ) c z hl hlL
  refine ⟨x, hx, fun y hy => ?_⟩
  have hmono : Mono (addOp (addOp (normalCone (K n)) (linOp (tau σ))) (subdiff (linForce c))) :=
    add_monotone (add_monotone (normalCone_monotone _) (tau_monotone σ)) (subdiff_monotone _)
  exact resolvent_single_valued hmono hl hy hx

end ToE.OmegaExists
