import Mathlib
import ParityAndReversibility
import TauHistory
import BurdenSign
import Development

/-!
# Lasting dynamics below the settled registration

`Development.P_eventually_static` shows that the six conditions allow only a finite transient of
change in the registration layer: from some replay on the registration is constant. Any lasting
dynamics therefore has to live below the registration, in the spine state, where the settled
registration σ acts through the τ replay `y ↦ (1 + λ τσ)⁻¹ y`
(`ParityAndReversibility.replay`). This file settles when that motion exists and what it does.

## General skew replay (any finite-dimensional real inner product space, skew `T`, `λ ≠ 0`)

* `skew_adjoint`: a skew `T` satisfies `⟪T x, z⟫ = -⟪x, T z⟫`.
* `replay_eq_self_iff`: the replay fixes `y` exactly when `T y = 0`.
* `tau_replay_comm`, `tau_iterate_comm`: `T` commutes with the replay and with all its iterates.
* `lasting_motion`: if `T y ≠ 0` then no two consecutive iterates of `y` agree: the orbit never
  becomes constant.
* `burden_step`: one replay step loses exactly `λ² ‖T y_{k+1}‖²` of burden `‖·‖²`.
* `strict_decrease`: if `T y ≠ 0` the norm strictly decreases at every step (an arrow).
* `tau_orbit_tendsto_zero`: along every orbit `T y_k → 0`.
* `replay_tendsto_projection`: every orbit converges to the orthogonal projection of its start
  onto `ker T`; the motion is dissipative and its limit is the part of the state the coupling
  does not see.

## The spine coupling τσ (state space `SpineJoin.E n`)

* `tau_ne_zero_iff`: `τσ ≠ 0` iff σ is not an involution (some `a` with `σ (σ a) ≠ a`).
* `three_le_card_of_not_involution`: a non-involution needs at least three possibilities.
* `spine_lasting_iff`, `spine_moves_iff`: for `λ ≠ 0`, there is a state whose replay orbit
  moves at every step with strictly decreasing burden iff σ is not an involution; and a state
  moved at all iff σ is not an involution.
* `involution_static`, `identity_static`, `fin_two_static`: countermodels with no dynamics below
  the registration (every involution, the identity registration, every registration on two
  possibilities).
* `three_cycle_lasting`: the three-cycle on `Fin 3` has lasting dissipative motion.
* `burden_blind`: the completed registration of every σ has the same burden `Σ M² = |n|`, so the
  least / greatest burden selection on K cannot prefer a non-involution over the identity; and
  `identity_unique_zero`: the identity registration is a unique zero of κ + σ for its forcing.

## Combination with Development

* `from_point_to_lasting`: a system satisfying the six that starts with no registered
  distinction has a development step and then a registration that is eventually constant; for
  any settled spine registration σ and `λ ≠ 0`, lasting, strictly dissipative motion below it
  exists iff σ is not an involution, and every orbit then converges to the projection onto
  `ker τσ`.

## Verdict

Lasting dynamics below the registration is derived, not assumed, once the settled registration
is not an involution: the τ replay then moves some state at every step forever, strictly
decreasing its burden, and converging to its projection onto `ker τσ` (the motion is an arrow,
not a cycle). If the settled registration is an involution (always the case on at most two
possibilities, and for the identity registration) τσ = 0 and there is no dynamics below the
registration at all. Neither the six (which only fix the registration up to settling) nor the
burden selection (`burden_blind`: every completed registration has the same burden) force a
non-involution, so the residual premise is exactly: the settled registration is not an
involution, equivalently it has a cycle of length at least three. A further interface premise,
not addressed here, is the identification of a `System`'s settled registration with a spine
permutation σ; `from_point_to_lasting` takes σ as a parameter.
-/

namespace ToE.LastingDynamics

open scoped InnerProductSpace
open Filter Topology Function
open ToE.ParityAndReversibility (replay replay_spec replay_unique replay_injective stepEquiv)

/-! ## 1. General skew replay -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem skew_adjoint (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (x z : E) :
    ⟪T x, z⟫_ℝ = -⟪x, T z⟫_ℝ := by
  have h := hT (x + z)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hT x, hT z] at h
  linarith [real_inner_comm x (T z)]

variable [FiniteDimensional ℝ E]

theorem replay_zero (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) :
    replay T hT lam 0 = 0 :=
  map_zero (stepEquiv T hT lam).symm

theorem iterate_sub (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) (k : ℕ) (x y : E) :
    (replay T hT lam)^[k] (x - y) = (replay T hT lam)^[k] x - (replay T hT lam)^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', ih]
    exact map_sub (stepEquiv T hT lam).symm _ _

/-- The replay fixes `y` exactly when the coupling vanishes on `y`. -/
theorem replay_eq_self_iff (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) {lam : ℝ} (hlam : lam ≠ 0)
    (y : E) : replay T hT lam y = y ↔ T y = 0 := by
  constructor
  · intro h
    have hs := replay_spec T hT lam y
    rw [h] at hs
    have : lam • T y = 0 := by
      have := congrArg (fun v => v - y) hs
      simpa using this
    exact (smul_eq_zero.1 this).resolve_left hlam
  · intro h
    exact (replay_unique T hT lam y y (by simp [h])).symm

/-- The coupling commutes with the replay. -/
theorem tau_replay_comm (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) (x : E) :
    T (replay T hT lam x) = replay T hT lam (T x) := by
  apply replay_unique
  conv_lhs => rw [← replay_spec T hT lam x]
  rw [map_add, map_smul]

theorem tau_iterate_comm (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) (k : ℕ) (x : E) :
    T ((replay T hT lam)^[k] x) = (replay T hT lam)^[k] (T x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', tau_replay_comm, ih]

/-- If the coupling does not vanish on `y`, it does not vanish on any iterate of `y`. -/
theorem tau_iterate_ne_zero (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) {y : E}
    (hy : T y ≠ 0) (k : ℕ) : T ((replay T hT lam)^[k] y) ≠ 0 := by
  rw [tau_iterate_comm]
  intro h
  apply hy
  apply (replay_injective T hT lam).iterate k
  rw [h, iterate_fixed (replay_zero T hT lam)]

/-- **Lasting motion.** If `T y ≠ 0`, no two consecutive iterates of `y` agree. -/
theorem lasting_motion (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) {lam : ℝ} (hlam : lam ≠ 0)
    {y : E} (hy : T y ≠ 0) (k : ℕ) :
    (replay T hT lam)^[k + 1] y ≠ (replay T hT lam)^[k] y := by
  rw [iterate_succ_apply', Ne, replay_eq_self_iff T hT hlam]
  exact tau_iterate_ne_zero T hT lam hy k

/-- One replay step loses exactly `λ² ‖T y_{k+1}‖²` of burden. -/
theorem burden_step (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) (y : E) (k : ℕ) :
    ‖(replay T hT lam)^[k] y‖ ^ 2 =
      ‖(replay T hT lam)^[k + 1] y‖ ^ 2 + lam ^ 2 * ‖T ((replay T hT lam)^[k + 1] y)‖ ^ 2 := by
  apply ToE.ReplayEvolution.resolvent_burden T hT
  rw [iterate_succ_apply', replay_spec]

/-- **An arrow.** If `T y ≠ 0`, the norm strictly decreases at every step. -/
theorem strict_decrease (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) {lam : ℝ} (hlam : lam ≠ 0)
    {y : E} (hy : T y ≠ 0) (k : ℕ) :
    ‖(replay T hT lam)^[k + 1] y‖ < ‖(replay T hT lam)^[k] y‖ := by
  have h := burden_step T hT lam y k
  have hpos : 0 < ‖T ((replay T hT lam)^[k + 1] y)‖ :=
    norm_pos_iff.2 (tau_iterate_ne_zero T hT lam hy (k + 1))
  have hl : 0 < lam ^ 2 := by positivity
  have h2 : ‖(replay T hT lam)^[k + 1] y‖ ^ 2 < ‖(replay T hT lam)^[k] y‖ ^ 2 := by
    rw [h]; have := mul_pos hl (pow_pos hpos 2); linarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- Along every orbit the coupling tends to zero. -/
theorem tau_orbit_tendsto_zero (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) {lam : ℝ}
    (hlam : lam ≠ 0) (y : E) :
    Tendsto (fun k => ‖T ((replay T hT lam)^[k] y)‖) atTop (𝓝 0) := by
  set a : ℕ → ℝ := fun k => ‖(replay T hT lam)^[k] y‖ ^ 2 with ha
  have hanti : Antitone a := antitone_nat_of_succ_le fun k => by
    have := burden_step T hT lam y k
    have : 0 ≤ lam ^ 2 * ‖T ((replay T hT lam)^[k + 1] y)‖ ^ 2 := by positivity
    simp only [ha]; linarith
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hdiff : Tendsto (fun k => a k - a (k + 1)) atTop (𝓝 0) := by
    have := hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
    simpa using this
  have hsq : Tendsto (fun k => ‖T ((replay T hT lam)^[k + 1] y)‖ ^ 2) atTop (𝓝 0) := by
    have hl : lam ^ 2 ≠ 0 := by positivity
    have := hdiff.div_const (lam ^ 2)
    rw [zero_div] at this
    refine this.congr fun k => ?_
    simp only [ha]
    rw [burden_step T hT lam y k]
    field_simp
    ring
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  have h1 : Tendsto (fun k => ‖T ((replay T hT lam)^[k + 1] y)‖) atTop (𝓝 0) :=
    hsqrt.congr fun k => Real.sqrt_sq (norm_nonneg _)
  exact (tendsto_add_atTop_iff_nat 1).1 h1

/-- The replay preserves the orthogonal complement of `ker T`. -/
theorem replay_mem_orthogonal (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) (lam : ℝ) {w : E}
    (hw : w ∈ (LinearMap.ker (T : E →ₗ[ℝ] E))ᗮ) : replay T hT lam w ∈ (LinearMap.ker (T : E →ₗ[ℝ] E))ᗮ := by
  rw [Submodule.mem_orthogonal] at hw ⊢
  intro z hz
  have h0 := hw z hz
  have hz' : T z = 0 := LinearMap.mem_ker.1 hz
  have hs := replay_spec T hT lam w
  set v := replay T hT lam w
  rw [← hs, inner_add_right, inner_smul_right, ← real_inner_comm z (T v), skew_adjoint T hT v z,
    hz', inner_zero_right] at h0
  linarith

/-- **Convergence to the projection.** Every replay orbit converges to the orthogonal
projection of its start onto `ker T`. -/
theorem replay_tendsto_projection (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) {lam : ℝ}
    (hlam : lam ≠ 0) (y : E) :
    Tendsto (fun k => (replay T hT lam)^[k] y) atTop
      (𝓝 ((LinearMap.ker (T : E →ₗ[ℝ] E)).starProjection y)) := by
  set K := LinearMap.ker (T : E →ₗ[ℝ] E)
  set p := K.starProjection y
  have hpK : p ∈ K := K.starProjection_apply_mem y
  have hpT : T p = 0 := LinearMap.mem_ker.1 hpK
  have hpfix : ∀ k, (replay T hT lam)^[k] p = p :=
    fun k => iterate_fixed ((replay_eq_self_iff T hT hlam p).2 hpT) k
  set w0 := y - p
  have hw0 : w0 ∈ Kᗮ := K.sub_starProjection_mem_orthogonal y
  have hwk : ∀ k, (replay T hT lam)^[k] w0 ∈ Kᗮ := by
    intro k
    induction k with
    | zero => exact hw0
    | succ k ih => rw [iterate_succ_apply']; exact replay_mem_orthogonal T hT lam ih
  have hdiff : ∀ k, (replay T hT lam)^[k] y - p = (replay T hT lam)^[k] w0 := by
    intro k; rw [iterate_sub, hpfix]
  -- the coupling restricted to Kᗮ is injective, hence antilipschitz
  set S : Kᗮ →ₗ[ℝ] E := (T : E →ₗ[ℝ] E).domRestrict Kᗮ
  have hker : LinearMap.ker S = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have hwK : (w : E) ∈ K := LinearMap.mem_ker.2 (by simpa [S] using hw)
    have : (w : E) = 0 := by
      have := Submodule.inner_right_of_mem_orthogonal hwK w.2
      exact inner_self_eq_zero.1 this
    exact Subtype.ext this
  obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith S hker
  have hbound : ∀ k, ‖(replay T hT lam)^[k] w0‖ ≤ C * ‖T ((replay T hT lam)^[k] w0)‖ := by
    intro k
    have := hC.le_mul_dist ⟨_, hwk k⟩ 0
    simpa [S, dist_zero_right] using this
  have htend := tau_orbit_tendsto_zero T hT hlam w0
  have hzero : Tendsto (fun k => ‖(replay T hT lam)^[k] w0‖) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => (C : ℝ) * ‖T ((replay T hT lam)^[k] w0)‖) atTop (𝓝 0) := by
      simpa using htend.const_mul (C : ℝ)
    exact squeeze_zero (fun _ => norm_nonneg _) hbound h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hzero.congr fun k => by rw [hdiff]

/-- The limit is fixed by the replay. -/
theorem projection_fixed (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0) {lam : ℝ} (hlam : lam ≠ 0)
    (y : E) : replay T hT lam ((LinearMap.ker (T : E →ₗ[ℝ] E)).starProjection y) =
      (LinearMap.ker (T : E →ₗ[ℝ] E)).starProjection y :=
  (replay_eq_self_iff T hT hlam _).2
    (LinearMap.mem_ker.1 ((LinearMap.ker (T : E →ₗ[ℝ] E)).starProjection_apply_mem y))

end General

/-! ## 2. The spine coupling τσ -/

section Spine

open ToE.SpineJoin (E tau tau_skew)
open ToE.TauHistory (tauC tau_eq_tauC tauC_involution)

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `τσ ≠ 0` iff the registration σ is not an involution. -/
theorem tau_ne_zero_iff (σ : Equiv.Perm n) : tau σ ≠ 0 ↔ ∃ a, σ (σ a) ≠ a := by
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have hinv : σ * σ = 1 := Equiv.ext fun a => by simp [Equiv.Perm.mul_apply, hno a]
    apply h
    refine ContinuousLinearMap.ext fun y => ?_
    ext p
    rw [tau_eq_tauC, tauC_involution σ hinv]
    simp
  · rintro ⟨a, ha⟩ h
    apply ToE.BurdenSign.tauC_ne_zero σ a ha
    refine ContinuousLinearMap.ext fun x => funext fun p => ?_
    have := tau_eq_tauC σ (WithLp.toLp 2 x) p
    rw [h] at this
    simpa using this.symm

omit [DecidableEq n] in
/-- A non-involution needs at least three possibilities. -/
theorem three_le_card_of_not_involution (σ : Equiv.Perm n) {a : n} (ha : σ (σ a) ≠ a) :
    3 ≤ Fintype.card n := by
  have h1 : a ≠ σ a := fun h => ha (by rw [← h, ← h])
  have h2 : σ a ≠ σ (σ a) := fun h => h1 (σ.injective h)
  exact Fintype.two_lt_card_iff.2 ⟨a, σ a, σ (σ a), h1, ha.symm, h2⟩

omit [DecidableEq n] in
theorem exists_tau_ne_zero (σ : Equiv.Perm n) (h : tau σ ≠ 0) : ∃ y : E n, tau σ y ≠ 0 := by
  by_contra hno
  push Not at hno
  exact h (ContinuousLinearMap.ext hno)

/-- **Lasting dissipative motion iff the registration is not an involution.** For `λ ≠ 0`,
there is a spine state whose orbit moves at every step with strictly decreasing burden iff σ is
not an involution. -/
theorem spine_lasting_iff (σ : Equiv.Perm n) {lam : ℝ} (hlam : lam ≠ 0) :
    (∃ y : E n, ∀ k,
        (replay (tau σ) (tau_skew σ) lam)^[k + 1] y ≠ (replay (tau σ) (tau_skew σ) lam)^[k] y ∧
        ‖(replay (tau σ) (tau_skew σ) lam)^[k + 1] y‖ <
          ‖(replay (tau σ) (tau_skew σ) lam)^[k] y‖) ↔
      ∃ a, σ (σ a) ≠ a := by
  constructor
  · rintro ⟨y, hy⟩
    rw [← tau_ne_zero_iff]
    intro h0
    apply (hy 0).1
    simp only [zero_add, iterate_one, iterate_zero, id_eq]
    exact (replay_eq_self_iff _ _ hlam y).2 (by simp [h0])
  · intro h
    obtain ⟨y, hy⟩ := exists_tau_ne_zero σ ((tau_ne_zero_iff σ).2 h)
    exact ⟨y, fun k => ⟨lasting_motion _ _ hlam hy k, strict_decrease _ _ hlam hy k⟩⟩

/-- Some spine state is moved at all iff σ is not an involution. -/
theorem spine_moves_iff (σ : Equiv.Perm n) {lam : ℝ} (hlam : lam ≠ 0) :
    (∃ y : E n, replay (tau σ) (tau_skew σ) lam y ≠ y) ↔ ∃ a, σ (σ a) ≠ a := by
  rw [← tau_ne_zero_iff]
  constructor
  · rintro ⟨y, hy⟩ h0
    exact hy ((replay_eq_self_iff _ _ hlam y).2 (by simp [h0]))
  · intro h
    obtain ⟨y, hy⟩ := exists_tau_ne_zero σ h
    exact ⟨y, fun he => hy ((replay_eq_self_iff _ _ hlam y).1 he)⟩

/-- **Countermodel.** An involutive registration has no dynamics below it. -/
theorem involution_static (σ : Equiv.Perm n) (h : σ * σ = 1) (lam : ℝ) (y : E n) :
    replay (tau σ) (tau_skew σ) lam y = y := by
  have h0 : tau σ = 0 := by
    by_contra hne
    obtain ⟨a, ha⟩ := (tau_ne_zero_iff σ).1 hne
    exact ha (by simpa [Equiv.Perm.mul_apply] using congrArg (fun f : Equiv.Perm n => f a) h)
  exact (replay_unique _ _ lam y y (by simp [h0])).symm

/-- The identity registration: no dynamics below it. -/
theorem identity_static (lam : ℝ) (y : E n) :
    replay (tau (1 : Equiv.Perm n)) (tau_skew 1) lam y = y :=
  involution_static 1 (by simp) lam y

/-- On two possibilities no registration has dynamics below it. -/
theorem fin_two_static (σ : Equiv.Perm (Fin 2)) (lam : ℝ) (y : E (Fin 2)) :
    replay (tau σ) (tau_skew σ) lam y = y :=
  involution_static σ (by revert σ; decide) lam y

/-- The three-cycle on three possibilities has lasting, strictly dissipative motion. -/
theorem three_cycle_lasting {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ y : E (Fin 3), ∀ k,
      (replay (tau (finRotate 3)) (tau_skew _) lam)^[k + 1] y ≠
          (replay (tau (finRotate 3)) (tau_skew _) lam)^[k] y ∧
        ‖(replay (tau (finRotate 3)) (tau_skew _) lam)^[k + 1] y‖ <
          ‖(replay (tau (finRotate 3)) (tau_skew _) lam)^[k] y‖ :=
  (spine_lasting_iff (finRotate 3) hlam).2 ⟨0, by decide⟩

/-- **The burden does not see involutivity.** Every completed registration has the same burden
`Σ M² = |n|`, so the least/greatest burden selection on K cannot prefer a non-involution. -/
theorem burden_blind (σ : Equiv.Perm n) :
    ToE.BurdenSign.sumSq (σ.permMatrix ℝ) =
      ToE.BurdenSign.sumSq ((1 : Equiv.Perm n).permMatrix ℝ) := by
  rw [ToE.BurdenSign.sumSq_perm, ToE.BurdenSign.sumSq_perm]

/-- The identity registration is a unique zero of κ + σ for its own forcing. -/
theorem identity_unique_zero :
    ToE.SpineJoin.IsZero (-ToE.SpineJoin.completed (1 : Equiv.Perm n))
        (ToE.SpineJoin.completed 1) ∧
      ∀ y, ToE.SpineJoin.IsZero (-ToE.SpineJoin.completed (1 : Equiv.Perm n)) y →
        y = ToE.SpineJoin.completed 1 :=
  ToE.SpineJoin.completed_unique_zero 1

end Spine

/-! ## 3. From the point to lasting motion -/

section Combine

open ToE.SixConditions ToE.NullAndO ToE.Development
open ToE.SpineJoin (E tau tau_skew)

/-- **From the point to lasting dissipative motion.** A system satisfying the six that starts
with no registered distinction has a development step and an eventually constant registration.
For any settled spine registration σ and `λ ≠ 0`, every spine orbit converges to the projection
onto `ker τσ`, and lasting, strictly dissipative motion exists iff σ is not an involution. -/
theorem from_point_to_lasting (s : System) (h0 : ¬ RegDistinction s 0) (hP : P s)
    {n : Type} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) {lam : ℝ} (hlam : lam ≠ 0) :
    (∃ t, ¬ RegDistinction s t ∧ RegDistinction s (t + 1)) ∧ EventuallyStatic s ∧
      (∀ y : E n, Tendsto (fun k => (replay (tau σ) (tau_skew σ) lam)^[k] y) atTop
        (𝓝 ((LinearMap.ker (tau σ : E n →ₗ[ℝ] E n)).starProjection y))) ∧
      ((∃ y : E n, ∀ k,
        (replay (tau σ) (tau_skew σ) lam)^[k + 1] y ≠ (replay (tau σ) (tau_skew σ) lam)^[k] y ∧
        ‖(replay (tau σ) (tau_skew σ) lam)^[k + 1] y‖ <
          ‖(replay (tau σ) (tau_skew σ) lam)^[k] y‖) ↔
        ∃ a, σ (σ a) ≠ a) :=
  ⟨development_step_of_P s h0 hP, P_eventually_static s hP,
    fun y => replay_tendsto_projection _ _ hlam y, spine_lasting_iff σ hlam⟩

end Combine

end ToE.LastingDynamics
