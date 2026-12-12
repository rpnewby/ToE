import Mathlib
import OperatorSpine
import SpineJoin
import OmegaExists

/-!
# Nonlinear forcing: σ = ∇Φ beyond the linear case

`OmegaExists` and `SpineJoin` treat only linear forcing σ = ∂Φ with Φ(y) = ⟪c, y⟫. Here σ is
the subdifferential of a convex function Φ whose gradient is Lipschitz, or more generally any
operator admitting a Lipschitz selection g.

Abstract real Hilbert space F, nonempty closed convex K, continuous linear coupling L:

* `resolvent_exists_sel`: if g is a β-Lipschitz selection of S (g x ∈ S x for all x), the resolvent
  of κ + L + S has an image at every point once λ(‖L‖ + β) < 1. Banach fixed point of
  x ↦ P_K(z − λ(L x + g x)), mirroring `OmegaExists.resolvent_exists`.
* `pointOp`, `pointOp_monotone`: a single-valued map g as an operator; monotone iff
  ⟪g x − g y, x − y⟫ ≥ 0. `resolvent_unique_monotone`: for monotone Lipschitz g and monotone L,
  exactly one image.
* `gradient_ineq`: for Φ convex with gradient d at x, Φ x + ⟪d, y − x⟫ ≤ Φ y, i.e. d ∈ ∂Φ(x).
  Hence `resolvent_unique_gradient`: for convex Φ with β-Lipschitz gradient and monotone L,
  the resolvent of κ + L + ∂Φ has exactly one image when λ(‖L‖ + β) < 1.
* `isMinOn_iff_variational` (first-order optimality): for Φ convex, differentiable at x ∈ K, K
  convex, x minimises Φ on K iff ⟪∇Φ(x), y − x⟫ ≥ 0 for all y ∈ K.
* `zero_iff_isMinOn`, `zero_iff_linearised`: the zeros of κ + ∂Φ are exactly the minimisers of Φ
  on K, and exactly the zeros of the linear forcing frozen at c = ∇Φ(x) (so `SpineJoin`'s linear
  theory applies pointwise).

At closure (`SpineJoin`: K doubly stochastic, τ = A − A⋆ with ‖τ‖ ≤ 2):

* `spine_resolvent_unique`: for convex Φ with β-Lipschitz gradient, ω has exactly one image for
  every input once λ(2 + β) < 1.
* `spine_exists_zero`: κ + ∂Φ always has a zero on K (K is compact).
* `completed_zero_full_iff`: a completed registration (permutation state) is a zero of the full
  κ + τ + ∂Φ iff it solves the assignment problem for its own linearised forcing:
  ⟪∇Φ(c_σ), c_σ⟫ ≤ ⟪∇Φ(c_σ), c_ρ⟫ for every permutation ρ. A finite, checkable criterion.

What remains open: for convex nonlinear Φ the minimiser on K need not be a vertex, so a zero
of κ + τ + ∂Φ need not be a completed registration (unlike the linear case,
`SpineJoin.exists_completed_zero`); `completed_zero_full_iff` says exactly when it is.
Existence of the resolvent for merely monotone (non-Lipschitz) forcing still rests on Minty.
-/

noncomputable section

namespace ToE.NonlinearForcing

open ToE.OperatorSpine ToE.SpineJoin ToE.OmegaExists
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A single-valued map as a set-valued operator. -/
def pointOp (g : F → F) (x : F) : Set F := {g x}

omit [CompleteSpace F] in
theorem pointOp_monotone {g : F → F} (hg : ∀ x y, 0 ≤ ⟪g x - g y, x - y⟫_ℝ) :
    Mono (pointOp g) := by
  rintro x y _ _ rfl rfl
  exact hg x y

/-- The resolvent of κ + L + S has an image at every point when S has a β-Lipschitz selection
and λ(‖L‖ + β) < 1. -/
theorem resolvent_exists_sel {K : Set F} (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (L : F →L[ℝ] F) (S : F → Set F) (g : F → F) (hsel : ∀ x, g x ∈ S x)
    {β : NNReal} (hgL : LipschitzWith β g) (z : F) {lam : ℝ} (hl : 0 < lam)
    (hlL : lam * (‖L‖ + β) < 1) :
    (resolvent (addOp (addOp (normalCone K) (linOp L)) S) lam z).Nonempty := by
  let T : F → F := fun x => proj hne hcl hcv (z - lam • (L x + g x))
  have hk : 0 ≤ lam * (‖L‖ + β) := mul_nonneg hl.le (by positivity)
  have hlip : LipschitzWith (Real.toNNReal (lam * (‖L‖ + β))) T := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hk]
    refine (proj_nonexp hne hcl hcv _ _).trans ?_
    have : z - lam • (L x + g x) - (z - lam • (L y + g y)) =
        -(lam • (L (x - y) + (g x - g y))) := by
      rw [map_sub, smul_add, smul_add, smul_add, smul_sub, smul_sub]; abel
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hl.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hl.le
    refine (norm_add_le _ _).trans ?_
    have h1 := L.le_opNorm (x - y)
    have h2 : ‖g x - g y‖ ≤ β * ‖x - y‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]; exact hgL.dist_le_mul x y
    rw [add_mul]; exact add_le_add h1 h2
  have hc : ContractingWith (Real.toNNReal (lam * (‖L‖ + β))) T := by
    refine ⟨?_, hlip⟩
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hk]
    exact hlL
  have : Nonempty F := ⟨0⟩
  set x := ContractingWith.fixedPoint T hc
  have hx : T x = x := ContractingWith.fixedPoint_isFixedPt hc
  set v := z - lam • (L x + g x)
  have hpx : proj hne hcl hcv v = x := hx
  refine ⟨x, (lam⁻¹ • (v - x) + L x) + g x, ⟨lam⁻¹ • (v - x) + L x,
    ⟨lam⁻¹ • (v - x), ⟨?_, fun w hw => ?_⟩, L x, rfl, rfl⟩, g x, hsel x, rfl⟩, ?_⟩
  · rw [← hpx]; exact proj_mem hne hcl hcv v
  · rw [real_inner_smul_left]
    have := proj_inner hne hcl hcv v w hw
    rw [hpx] at this
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hl.le) this
  · rw [smul_add, smul_add, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
    simp only [v, smul_add]; abel

/-- Monotone Lipschitz forcing: exactly one image when λ(‖L‖ + β) < 1. -/
theorem resolvent_unique_monotone {K : Set F} (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (L : F →L[ℝ] F) (hLm : Mono (linOp L)) (g : F → F)
    (hgm : ∀ x y, 0 ≤ ⟪g x - g y, x - y⟫_ℝ) {β : NNReal} (hgL : LipschitzWith β g) (z : F)
    {lam : ℝ} (hl : 0 < lam) (hlL : lam * (‖L‖ + β) < 1) :
    ∃ x, x ∈ resolvent (addOp (addOp (normalCone K) (linOp L)) (pointOp g)) lam z ∧
      ∀ y ∈ resolvent (addOp (addOp (normalCone K) (linOp L)) (pointOp g)) lam z, y = x := by
  obtain ⟨x, hx⟩ := resolvent_exists_sel hne hcl hcv L (pointOp g) g (fun _ => rfl) hgL z hl hlL
  refine ⟨x, hx, fun y hy => ?_⟩
  have hmono : Mono (addOp (addOp (normalCone K) (linOp L)) (pointOp g)) :=
    add_monotone (add_monotone (normalCone_monotone _) hLm) (pointOp_monotone hgm)
  exact resolvent_single_valued hmono hl hy hx

/-- The gradient inequality: for convex Φ with gradient d at x, d ∈ ∂Φ(x). -/
theorem gradient_ineq {Φ : F → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ) {x d : F}
    (hd : HasGradientAt Φ d x) (y : F) : Φ x + ⟪d, y - x⟫_ℝ ≤ Φ y := by
  let φ : ℝ → ℝ := fun t => Φ (x + t • (y - x))
  have hφc : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun a _ b _ p q hp hq hpq => ?_⟩
    have h := hΦ.2 (Set.mem_univ (x + a • (y - x))) (Set.mem_univ (x + b • (y - x))) hp hq hpq
    obtain rfl : q = 1 - p := by linarith
    have e : x + (p • a + (1 - p) • b) • (y - x) =
        p • (x + a • (y - x)) + (1 - p) • (x + b • (y - x)) := by
      simp only [smul_eq_mul]; module
    simp only [φ, smul_eq_mul] at h ⊢
    rw [show x + (p * a + (1 - p) * b) • (y - x) =
        p • (x + a • (y - x)) + (1 - p) • (x + b • (y - x)) by simpa [smul_eq_mul] using e]
    exact h
  have h1 : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hd' : HasFDerivAt Φ (InnerProductSpace.toDual ℝ F d) (x + (0 : ℝ) • (y - x)) := by
    simpa using hasGradientAt_iff_hasFDerivAt.1 hd
  have h2 : HasDerivAt φ (InnerProductSpace.toDual ℝ F d (y - x)) 0 := hd'.comp_hasDerivAt 0 h1
  have h3 := hφc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one h2
  rw [InnerProductSpace.toDual_apply_apply, slope_def_field] at h3
  simp only [φ, sub_zero, div_one, one_smul, zero_smul, add_zero, add_sub_cancel] at h3
  linarith

/-- Convex Φ with β-Lipschitz gradient: the resolvent of κ + L + ∂Φ has exactly one image when
λ(‖L‖ + β) < 1. -/
theorem resolvent_unique_gradient {K : Set F} (hne : K.Nonempty) (hcl : IsClosed K)
    (hcv : Convex ℝ K) (L : F →L[ℝ] F) (hLm : Mono (linOp L)) {Φ : F → ℝ}
    (hΦ : ConvexOn ℝ Set.univ Φ) (g : F → F) (hg : ∀ x, HasGradientAt Φ (g x) x)
    {β : NNReal} (hgL : LipschitzWith β g) (z : F) {lam : ℝ} (hl : 0 < lam)
    (hlL : lam * (‖L‖ + β) < 1) :
    ∃ x, x ∈ resolvent (addOp (addOp (normalCone K) (linOp L)) (subdiff Φ)) lam z ∧
      ∀ y ∈ resolvent (addOp (addOp (normalCone K) (linOp L)) (subdiff Φ)) lam z, y = x := by
  obtain ⟨x, hx⟩ := resolvent_exists_sel hne hcl hcv L (subdiff Φ) g
    (fun x y => gradient_ineq hΦ (hg x) y) hgL z hl hlL
  refine ⟨x, hx, fun y hy => ?_⟩
  have hmono : Mono (addOp (addOp (normalCone K) (linOp L)) (subdiff Φ)) :=
    add_monotone (add_monotone (normalCone_monotone _) hLm) (subdiff_monotone _)
  exact resolvent_single_valued hmono hl hy hx

/-! ## First-order optimality and the zeros of κ + ∂Φ -/

/-- First-order optimality: x minimises convex Φ on convex K iff ⟪∇Φ(x), y − x⟫ ≥ 0 on K. -/
theorem isMinOn_iff_variational {K : Set F} (hcv : Convex ℝ K) {Φ : F → ℝ}
    (hΦ : ConvexOn ℝ Set.univ Φ) {x d : F} (hd : HasGradientAt Φ d x) (hx : x ∈ K) :
    IsMinOn Φ K x ↔ ∀ y ∈ K, 0 ≤ ⟪d, y - x⟫_ℝ := by
  constructor
  · intro hmin y hy
    have hf := (hasGradientAt_iff_hasFDerivAt.1 hd).hasFDerivWithinAt (s := K)
    have := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hf
      (sub_mem_posTangentConeAt_of_segment_subset (hcv.segment_subset hx hy))
    simpa [InnerProductSpace.toDual_apply_apply] using this
  · intro hvi y hy
    have := gradient_ineq hΦ hd y
    have := hvi y hy
    show Φ x ≤ Φ y
    linarith

omit [CompleteSpace F] in
/-- Zeros of κ + ∂Φ lie in K and minimise Φ there (no differentiability needed). -/
theorem isMinOn_of_zero {K : Set F} {Φ : F → ℝ} {x : F}
    (h : (0 : F) ∈ addOp (normalCone K) (subdiff Φ) x) : x ∈ K ∧ IsMinOn Φ K x := by
  obtain ⟨u, ⟨hx, hu⟩, v, hv, h0⟩ := h
  refine ⟨hx, fun y hy => ?_⟩
  have h1 := hu y hy
  have h2 := hv y
  have huv : u = -v := eq_neg_of_add_eq_zero_left h0.symm
  rw [huv, inner_neg_left] at h1
  show Φ x ≤ Φ y
  linarith

/-- For convex differentiable Φ, the zeros of κ + ∂Φ are exactly the minimisers of Φ on K. -/
theorem zero_iff_isMinOn {K : Set F} (hcv : Convex ℝ K) {Φ : F → ℝ}
    (hΦ : ConvexOn ℝ Set.univ Φ) {x d : F} (hd : HasGradientAt Φ d x) :
    (0 : F) ∈ addOp (normalCone K) (subdiff Φ) x ↔ x ∈ K ∧ IsMinOn Φ K x := by
  refine ⟨isMinOn_of_zero, fun ⟨hx, hmin⟩ => ?_⟩
  have hvi := (isMinOn_iff_variational hcv hΦ hd hx).1 hmin
  refine ⟨-d, ⟨hx, fun y hy => ?_⟩, d, fun y => gradient_ineq hΦ hd y, by simp⟩
  rw [inner_neg_left]; linarith [hvi y hy]

/-- The zeros of κ + ∂Φ are the zeros of the linear forcing frozen at c = ∇Φ(x). -/
theorem zero_iff_linearised {K : Set F} (hcv : Convex ℝ K) {Φ : F → ℝ}
    (hΦ : ConvexOn ℝ Set.univ Φ) {x d : F} (hd : HasGradientAt Φ d x) :
    (0 : F) ∈ addOp (normalCone K) (subdiff Φ) x ↔
      (0 : F) ∈ addOp (normalCone K) (subdiff (linForce d)) x := by
  rw [zero_iff_isMinOn hcv hΦ hd, zero_linear_iff]
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun y hy => ?_⟩
    have := (isMinOn_iff_variational hcv hΦ hd hx).1 hmin y hy
    rw [inner_sub_right] at this; linarith
  · rintro ⟨hx, hlin⟩
    refine ⟨hx, (isMinOn_iff_variational hcv hΦ hd hx).2 fun y hy => ?_⟩
    rw [inner_sub_right]; linarith [hlin y hy]

/-! ## At closure -/

variable {n : Type} [Fintype n] [DecidableEq n]

/-- At closure, for convex Φ with β-Lipschitz gradient, ω has exactly one image for every input
once λ(2 + β) < 1. -/
theorem spine_resolvent_unique (σ : Equiv.Perm n) {Φ : E n → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ)
    (g : E n → E n) (hg : ∀ x, HasGradientAt Φ (g x) x) {β : NNReal} (hgL : LipschitzWith β g)
    (z : E n) {lam : ℝ} (hl : 0 < lam) (h2 : lam * (2 + β) < 1) :
    ∃ x, x ∈ resolvent (addOp (addOp (normalCone (K n)) (linOp (tau σ))) (subdiff Φ)) lam z ∧
      ∀ y ∈ resolvent (addOp (addOp (normalCone (K n)) (linOp (tau σ))) (subdiff Φ)) lam z,
        y = x := by
  have hlL : lam * (‖tau σ‖ + β) < 1 := by
    have := tau_norm_le σ
    nlinarith
  exact resolvent_unique_gradient K_nonempty K_closed K_convex (tau σ) (tau_monotone σ) hΦ g hg
    hgL z hl hlL

theorem K_compact : IsCompact (K n) := by
  let f : Matrix n n ℝ →ₗ[ℝ] E n :=
    { toFun := toE, map_add' := toE_add, map_smul' := toE_smul }
  have hcpt : IsCompact (doublyStochastic ℝ n : Set (Matrix n n ℝ)) := by
    have hfin : Set.Finite {P : Matrix n n ℝ | ∃ σ : Equiv.Perm n, σ.permMatrix ℝ = P} :=
      Set.finite_range _
    rw [doublyStochastic_eq_convexHull_permMatrix]
    exact hfin.isCompact_convexHull (𝕜 := ℝ)
  exact hcpt.image (LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) f)

/-- At closure, κ + ∂Φ has a zero for every convex differentiable Φ. -/
theorem spine_exists_zero {Φ : E n → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ) (g : E n → E n)
    (hg : ∀ x, HasGradientAt Φ (g x) x) :
    ∃ x, (0 : E n) ∈ addOp (normalCone (K n)) (subdiff Φ) x := by
  have hcont : ContinuousOn Φ (K n) := fun x _ => (hg x).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hmin⟩ := K_compact.exists_isMinOn K_nonempty hcont
  exact ⟨x, (zero_iff_isMinOn K_convex hΦ (hg x)).2 ⟨hx, hmin⟩⟩

/-- A linear bound holds on K iff it holds at every completed registration (Birkhoff). -/
theorem le_on_K_iff_vertices (c : E n) (a : ℝ) :
    (∀ y ∈ K n, a ≤ ⟪c, y⟫_ℝ) ↔ ∀ ρ : Equiv.Perm n, a ≤ ⟪c, completed ρ⟫_ℝ := by
  refine ⟨fun h ρ => h _ ⟨_, permMatrix_mem_doublyStochastic, rfl⟩, fun h => ?_⟩
  rintro y ⟨M, hM, rfl⟩
  have hM' : M ∈ convexHull ℝ {P | ∃ τ : Equiv.Perm n, τ.permMatrix ℝ = P} := by
    rw [← doublyStochastic_eq_convexHull_permMatrix]; exact hM
  have hconv : Convex ℝ {M : Matrix n n ℝ | a ≤ ⟪c, toE M⟫_ℝ} := by
    intro A hA B hB p q hp hq hpq
    simp only [Set.mem_ofPred_eq, toE_add, toE_smul, inner_add_right, inner_smul_right] at *
    have e : p * a + q * a = a := by rw [← add_mul, hpq, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hA hp, mul_le_mul_of_nonneg_left hB hq]
  refine convexHull_min ?_ hconv hM'
  rintro P ⟨τ, rfl⟩
  exact h τ

/-- At the completed state τ does no work: zeros of κ + τ + S and of κ + S coincide there. -/
theorem completed_zero_full_iff_partial (σ : Equiv.Perm n) (S : E n → Set (E n)) :
    (0 : E n) ∈ addOp (addOp (normalCone (K n)) (linOp (tau σ))) S (completed σ) ↔
      (0 : E n) ∈ addOp (normalCone (K n)) S (completed σ) := by
  constructor
  · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, s, hs, h0⟩
    have hv0 : v = 0 := by
      have : v = tau σ (completed σ) := hv
      rw [this, tau_vanishes_at_completed]
    exact ⟨u, hu, s, hs, by rw [h0, hv0, add_zero]⟩
  · rintro ⟨u, hu, s, hs, h0⟩
    refine ⟨u, ⟨u, hu, 0, ?_, by simp⟩, s, hs, h0⟩
    show (0 : E n) ∈ ({tau σ (completed σ)} : Set (E n))
    rw [tau_vanishes_at_completed]; rfl

/-- A completed registration is a zero of the full κ + τ + ∂Φ (convex differentiable Φ) iff it
solves the assignment problem for its own linearised forcing ∇Φ(completed σ). -/
theorem completed_zero_full_iff (σ : Equiv.Perm n) {Φ : E n → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ)
    {d : E n} (hd : HasGradientAt Φ d (completed σ)) :
    (0 : E n) ∈ addOp (addOp (normalCone (K n)) (linOp (tau σ))) (subdiff Φ) (completed σ) ↔
      ∀ ρ : Equiv.Perm n, ⟪d, completed σ⟫_ℝ ≤ ⟪d, completed ρ⟫_ℝ := by
  rw [completed_zero_full_iff_partial, zero_iff_linearised K_convex hΦ hd, zero_linear_iff,
    ← le_on_K_iff_vertices]
  exact ⟨fun h => h.2, fun h => ⟨⟨_, permMatrix_mem_doublyStochastic, rfl⟩, h⟩⟩

end ToE.NonlinearForcing

end
