import Mathlib
import BilinearLift
import ReplayEvolution
import FutureSufficient
import OmegaExists

/-!
# Majorana parity squares to one, and the replay's τ step is reversible

Two premises of L3 (one matter sector) are discharged here.

**A. P² = 1.** `BilinearLift.one_sector_of_dGamma` takes `P * P = 1` as a hypothesis. For
Majorana elements γ_j (γ_j² = 1, pairwise anticommuting) over a duplicate-free list of length N,
the plain product Q = ∏ γ squares to (−1)^(N(N−1)/2) (`prod_sq`), so it is not itself an
involution in general. The normalised parity P = i^(N(N−1)/2) · Q does satisfy P² = 1
(`parity_mul_self`); the phase is a scalar, so P still anticommutes with every γ_k of the list
(N even) and with every complex mode built from them. `one_sector_majorana` is then
`one_sector_of_dGamma` with the P² = 1 hypothesis proved, not assumed.

**B. Reversibility of the τ part.** For a skew continuous linear T on a real inner product space
the forward replay map y ↦ y + λ T y satisfies ‖y + λTy‖² = ‖y‖² + λ²‖Ty‖²
(`ReplayEvolution.resolvent_burden`), hence is injective for every λ (`step_injective`); in finite
dimension it is a linear bijection (`step_bijective`), so the replay step x ↦ (1 + λT)⁻¹ x is a
well-defined linear bijection (`replay`, `replay_spec`, `replay_unique`, `replay_bijective`). By
`FutureSufficient.decomposition_of_injective`, every finite invariant set of states of this replay
splits into minimal sectors (`replay_decomposition`): the reversibility premise holds for the τ
dynamics.

**What stays open (κ part).** The full step ω also projects onto the feasibility set K. That
projection is not injective as soon as K is a proper subset (`proj_not_injective`), and on the
spine K (doubly stochastic registrations) it is not injective whenever there is at least one
possibility (`spine_proj_not_injective`). So reversibility is proved for τ only. What can be
said cheaply: the projection is the identity on K (`proj_self`), in particular on every completed
registration (`proj_completed`), and whenever the pre-projection point lies in K the ω update is
exactly the affine τ+σ step (`omega_step_inside`). Hence L3's irreducibility premise is reduced
to: on the states matter occupies, the κ part acts trivially (the trajectory stays in K so that
P_K = id there), or matter dynamics is identified with the τ part. That identification is not
proved here.
-/

namespace ToE.ParityAndReversibility

open Function Finset

/-! ## A. The Majorana parity squares to one -/

section Square

variable {A ι : Type*} [Ring A] [DecidableEq ι]

/-- The plain Majorana product squares to (−1)^(0 + 1 + ⋯ + (N−1)). -/
theorem prod_sq_sum (γ : ι → A) (hsq : ∀ j, γ j * γ j = 1)
    (hanti : ∀ j k, j ≠ k → γ k * γ j = -(γ j * γ k)) (l : List ι) (hnd : l.Nodup) :
    (l.map γ).prod * (l.map γ).prod = (-1) ^ (∑ i ∈ range l.length, i) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hj, hnd⟩ := hnd
    set Q := (l.map γ).prod
    have hcount : l.countP (fun i => i ≠ j) = l.length := by
      rw [List.countP_eq_length]
      intro i hi
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp [this]
    have hs := BilinearLift.mul_prod_sign γ j (fun i hi => hanti i j hi) l
    rw [hcount] at hs
    -- hs : γ j * Q = (-1)^m * (Q * γ j)
    have hc : Commute ((-1 : A) ^ l.length) (γ j) := (Commute.neg_one_left _).pow_left _
    have hc' : Commute ((-1 : A) ^ l.length) Q := (Commute.neg_one_left _).pow_left _
    have hpm : ((-1 : A) ^ l.length) * ((-1 : A) ^ l.length) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have hQg : Q * γ j = (-1) ^ l.length * (γ j * Q) := by
      rw [hs, ← mul_assoc, hpm, one_mul]
    simp only [List.map_cons, List.prod_cons, List.length_cons, sum_range_succ]
    calc γ j * Q * (γ j * Q) = γ j * (Q * γ j) * Q := by simp only [mul_assoc]
      _ = γ j * ((-1) ^ l.length * (γ j * Q)) * Q := by rw [hQg]
      _ = (-1) ^ l.length * (γ j * γ j) * (Q * Q) := by
          rw [← mul_assoc (γ j), ← hc.eq]; simp only [mul_assoc]
      _ = (-1) ^ l.length * (-1) ^ (∑ i ∈ range l.length, i) := by rw [hsq, ih hnd, mul_one]
      _ = (-1) ^ (∑ i ∈ range l.length, i + l.length) := by rw [← pow_add, add_comm]

/-- **Square of the Majorana product.** (∏ γ)² = (−1)^(N(N−1)/2). -/
theorem prod_sq (γ : ι → A) (hsq : ∀ j, γ j * γ j = 1)
    (hanti : ∀ j k, j ≠ k → γ k * γ j = -(γ j * γ k)) (l : List ι) (hnd : l.Nodup) :
    (l.map γ).prod * (l.map γ).prod = (-1) ^ (l.length * (l.length - 1) / 2) := by
  rw [prod_sq_sum γ hsq hanti l hnd, sum_range_id]

end Square

section Normalised

variable {A ι : Type*} [Ring A] [Algebra ℂ A] [DecidableEq ι]

/-- The normalised Majorana parity P = i^(N(N−1)/2) · ∏ γ. -/
noncomputable def parity (γ : ι → A) (l : List ι) : A :=
  (Complex.I ^ (l.length * (l.length - 1) / 2)) • (l.map γ).prod

/-- **P² = 1** for the normalised Majorana parity. -/
theorem parity_mul_self (γ : ι → A) (hsq : ∀ j, γ j * γ j = 1)
    (hanti : ∀ j k, j ≠ k → γ k * γ j = -(γ j * γ k)) (l : List ι) (hnd : l.Nodup) :
    parity γ l * parity γ l = 1 := by
  set e := l.length * (l.length - 1) / 2
  have h1 : (-1 : A) ^ e = algebraMap ℂ A ((-1) ^ e) := by simp
  have h2 : Complex.I ^ e * Complex.I ^ e * (-1) ^ e = 1 := by
    rw [← mul_pow, Complex.I_mul_I, ← mul_pow]; norm_num
  rw [parity, smul_mul_smul_comm, prod_sq γ hsq hanti l hnd, h1, Algebra.smul_def,
    ← map_mul, h2, map_one]

/-- The normalised parity still anticommutes with each γ_k of an even duplicate-free list. -/
theorem parity_anticommutes (γ : ι → A) (hanti : ∀ j k, j ≠ k → γ k * γ j = -(γ j * γ k))
    (l : List ι) (hnd : l.Nodup) (heven : Even l.length) (k : ι) (hk : k ∈ l) :
    parity γ l * γ k = -(γ k * parity γ l) := by
  rw [parity, smul_mul_assoc, mul_smul_comm,
    BilinearLift.majorana_parity_anticommutes γ hanti l hnd heven k hk, smul_neg]

/-- The same in the orientation `P * x = -(x * P)` used by `BilinearLift`, for the complex
modes a = ½γ_x + (i/2)γ_y and a† = ½γ_x − (i/2)γ_y. -/
theorem parity_anticommutes_modes (γ : ι → A)
    (hanti : ∀ j k, j ≠ k → γ k * γ j = -(γ j * γ k))
    (l : List ι) (hnd : l.Nodup) (heven : Even l.length) (x y : ι) (hx : x ∈ l) (hy : y ∈ l) :
    parity γ l * ((1/2 : ℂ) • γ x + (Complex.I / 2) • γ y)
        = -(((1/2 : ℂ) • γ x + (Complex.I / 2) • γ y) * parity γ l) ∧
      parity γ l * ((1/2 : ℂ) • γ x - (Complex.I / 2) • γ y)
        = -(((1/2 : ℂ) • γ x - (Complex.I / 2) • γ y) * parity γ l) := by
  have flip : ∀ z, z ∈ l → parity γ l * γ z = -(γ z * parity γ l) :=
    fun z hz => parity_anticommutes γ hanti l hnd heven z hz
  have hx' := flip x hx
  have hy' := flip y hy
  refine ⟨BilinearLift.anticommutes_lincomb _ _ _ hx' hy' _ _, ?_⟩
  rw [sub_eq_add_neg, ← neg_smul]
  exact BilinearLift.anticommutes_lincomb _ _ _ hx' hy' _ _

end Normalised

section L3

variable {V ι μ : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq μ]

/-- **L3 with P² = 1 discharged.** For Majorana operators γ on V and complex modes built from an
even duplicate-free list of them, if V is irreducible under the algebra generated by the
second-quantised generators dΓ(τ), the normalised parity is ±1. Only the Majorana relations and
irreducibility are assumed; P² = 1 is `parity_mul_self`. -/
theorem one_sector_majorana (γ : μ → Module.End ℂ V) (hsq : ∀ j, γ j * γ j = 1)
    (hanti : ∀ j k, j ≠ k → γ k * γ j = -(γ j * γ k))
    (l : List μ) (hnd : l.Nodup) (heven : Even l.length) (ex ey : ι → μ)
    (hex : ∀ p, ex p ∈ l) (hey : ∀ p, ey p ∈ l)
    (hirr : ∀ W : Submodule ℂ V,
      (∀ d ∈ (Algebra.adjoin ℂ (Set.range (BilinearLift.dGamma (R := ℂ)
          (fun p => (1/2 : ℂ) • γ (ex p) + (Complex.I / 2) • γ (ey p))
          (fun p => (1/2 : ℂ) • γ (ex p) - (Complex.I / 2) • γ (ey p)))) :
            Set (Module.End ℂ V)),
        ∀ v ∈ W, d v ∈ W) → W = ⊥ ∨ W = ⊤) :
    parity γ l = 1 ∨ parity γ l = -1 :=
  BilinearLift.one_sector_of_dGamma (parity γ l) (parity_mul_self γ hsq hanti l hnd) _ _
    (fun p => (parity_anticommutes_modes γ hanti l hnd heven _ _ (hex p) (hey p)).1)
    (fun p => (parity_anticommutes_modes γ hanti l hnd heven _ _ (hex p) (hey p)).2) hirr

end L3

/-! ## B. The τ replay step is reversible -/

section Replay

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The forward replay map y ↦ y + λ T y. -/
def step (T : E →L[ℝ] E) (lam : ℝ) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + lam • T

theorem step_apply (T : E →L[ℝ] E) (lam : ℝ) (y : E) : step T lam y = y + lam • T y := rfl

/-- Burden identity for the step: ‖y + λTy‖² = ‖y‖² + λ²‖Ty‖². -/
theorem step_norm_sq (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) (y : E) :
    ‖step T lam y‖ ^ 2 = ‖y‖ ^ 2 + lam ^ 2 * ‖T y‖ ^ 2 :=
  ReplayEvolution.resolvent_burden T hT _ y lam rfl

/-- **Injectivity.** For skew T the replay map y ↦ y + λTy is injective for every λ. -/
theorem step_injective (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) :
    Injective (step T lam) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have h := step_norm_sq T hT lam y
  rw [hy, norm_zero] at h
  have : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y‖, sq_nonneg (lam * ‖T y‖)]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

variable [FiniteDimensional ℝ E]

/-- **Bijectivity** in finite dimension. -/
theorem step_bijective (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) :
    Bijective (step T lam) :=
  ⟨step_injective T hT lam,
    (LinearMap.injective_iff_surjective (f := (step T lam : E →ₗ[ℝ] E))).mp
      (step_injective T hT lam)⟩

/-- The step as a linear equivalence. -/
noncomputable def stepEquiv (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) :
    E ≃ₗ[ℝ] E :=
  LinearEquiv.ofInjectiveEndo (step T lam : E →ₗ[ℝ] E) (step_injective T hT lam)

/-- The replay map x ↦ y = (1 + λT)⁻¹ x. -/
noncomputable def replay (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) : E → E :=
  (stepEquiv T hT lam).symm

/-- The replay output solves the resolvent equation x = y + λ T y. -/
theorem replay_spec (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) (x : E) :
    replay T hT lam x + lam • T (replay T hT lam x) = x :=
  (stepEquiv T hT lam).apply_symm_apply x

/-- … and is its only solution. -/
theorem replay_unique (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) (x y : E)
    (h : x = y + lam • T y) : y = replay T hT lam x := by
  rw [h]; exact ((stepEquiv T hT lam).symm_apply_apply y).symm

/-- **Reversibility of the τ dynamics.** The replay step is a bijection of the state space. -/
theorem replay_bijective (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) :
    Bijective (replay T hT lam) :=
  (stepEquiv T hT lam).symm.bijective

theorem replay_injective (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) :
    Injective (replay T hT lam) :=
  (replay_bijective T hT lam).1

open FutureSufficient in
/-- **Decomposition for the τ replay.** Every finite invariant set of states of the τ replay
splits into minimal sectors: each of its points lies in a minimal sector (a cycle) inside it.
Obtained from `FutureSufficient.decomposition_of_injective` on the restriction. -/
theorem replay_decomposition (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ)
    {S : Set E} (hfin : S.Finite) (hinv : Invariant (replay T hT lam) S) (x : E) (hx : x ∈ S) :
    ∃ U ⊆ S, MinimalSector (replay T hT lam) U ∧ x ∈ U := by
  set J := replay T hT lam
  have : Finite S := hfin.to_subtype
  let g : S → S := fun p => ⟨J p, hinv p p.2⟩
  have hg : Injective g := fun p q h =>
    Subtype.ext (replay_injective T hT lam (congrArg Subtype.val h))
  have hit : ∀ n (p : S), ((g^[n] p : S) : E) = J^[n] p := by
    intro n
    induction n with
    | zero => intro p; rfl
    | succ n ih => intro p; rw [iterate_succ_apply', iterate_succ_apply', ← ih]
  obtain ⟨Tg, -, hmin, hxT⟩ := decomposition_of_injective g hg (S := Set.univ)
    (fun _ _ => Set.mem_univ _) ⟨x, hx⟩ (Set.mem_univ _)
  obtain ⟨p, ⟨n, hn, hper⟩, rfl⟩ := (minimal_iff_cycle g Tg).1 hmin
  have hperE : IsPeriodic J (p : E) := ⟨n, hn, by
    show J^[n] (p : E) = p
    rw [← hit, hper.eq]⟩
  refine ⟨orbit J p, orbit_subset J hinv p.2, (minimal_iff_cycle J _).2 ⟨p, hperE, rfl⟩, ?_⟩
  obtain ⟨m, hm⟩ := hxT
  refine ⟨m, ?_⟩
  show J^[m] (p : E) = x
  rw [← hit]
  exact congrArg Subtype.val hm

end Replay

/-! ## The κ part: projection onto K is not injective, but is the identity on K -/

section Kappa

open scoped InnerProductSpace
open OmegaExists

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The projection onto K fixes every point of K. -/
theorem proj_self {K : Set F} (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    {v : F} (hv : v ∈ K) : proj hne hcl hcv v = v := by
  have h := proj_inner hne hcl hcv v v hv
  rw [real_inner_self_eq_norm_sq] at h
  have : ‖v - proj hne hcl hcv v‖ = 0 := by nlinarith [norm_nonneg (v - proj hne hcl hcv v)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

/-- **Countermodel to reversibility of κ.** If K is a proper subset, the projection identifies a
point outside K with its image: it is not injective. -/
theorem proj_not_injective {K : Set F} (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (hproper : ∃ u, u ∉ K) : ¬ Injective (proj hne hcl hcv) := by
  intro hinj
  obtain ⟨u, hu⟩ := hproper
  have h := proj_self hne hcl hcv (proj_mem hne hcl hcv u)
  exact hu (hinj h ▸ proj_mem hne hcl hcv u)

/-- Whenever the pre-projection point already lies in K, the ω update
x = P_K(z − λ(Lx + c)) is exactly the affine τ+σ step z = x + λ(Lx + c). -/
theorem omega_step_inside {K : Set F} (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (L : F →L[ℝ] F) (c z x : F) (lam : ℝ)
    (hx : x = proj hne hcl hcv (z - lam • (L x + c))) (hin : z - lam • (L x + c) ∈ K) :
    z = x + lam • (L x + c) := by
  rw [proj_self hne hcl hcv hin, eq_sub_iff_add_eq] at hx
  exact hx.symm

end Kappa

section Spine

open SpineJoin OmegaExists

variable {n : Type} [Fintype n] [DecidableEq n]

theorem completed_mem_K (σ : Equiv.Perm n) : completed σ ∈ K n :=
  ⟨_, permMatrix_mem_doublyStochastic, rfl⟩

/-- On every completed registration the κ projection is the identity. -/
theorem proj_completed (σ : Equiv.Perm n) :
    proj K_nonempty K_closed K_convex (completed σ) = completed σ :=
  proj_self _ _ _ (completed_mem_K σ)

/-- With at least one possibility the spine projection is not injective (0 ∉ K). -/
theorem spine_proj_not_injective [Nonempty n] :
    ¬ Injective (proj (K_nonempty (n := n)) K_closed K_convex) := by
  refine proj_not_injective _ _ _ ⟨0, ?_⟩
  rintro ⟨M, hM, hM0⟩
  obtain ⟨i⟩ := ‹Nonempty n›
  have hrow := sum_row_of_mem_doublyStochastic hM i
  have hz : ∀ j, M i j = 0 := fun j => by
    have := congrArg (fun v : E n => v (i, j)) hM0
    simpa [toE] using this
  simp [hz] at hrow

end Spine

end ToE.ParityAndReversibility
