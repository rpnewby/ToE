import Mathlib
import ReplayIdentifications
import RecordBurden

/-!
# Burden additivity and τ-independence: what follows from record counts and what is assumed

`ReplayIdentifications.burden_quadratic` turns two properties of the continuous burden into
"burden is c · (squared amplitude) + const with one c on all modes": (a) it is additive over
modes, (b) it is invariant under every rotation of the plane of two modes. This file closes as
much of the gap to those two properties as can be closed by proof, and states exactly what is
still assumed.

## (a) Additivity, from record counts

* `stateRecord`: the record of a state x : ι → ℝ is the union of each mode's marks, each mark
  tagged by its mode (a `Finset.sigma`). `card_stateRecord`: its size is the sum over modes of
  the per-mode mark counts. `recordBurden_stateRecord`: the record burden of `RecordBurden`
  (Σ over possibilities of record size) of a family of states is the double sum.
* `scaleBurden`: the record count at scale t, normalised by w t. `limit_additive`: if each
  mode's normalised count converges to g_q(a), the state's normalised count converges to
  Σ_q g_q(x_q). `scale_burden_additive`: so any burden obtained as such a scale limit IS
  additive over modes. Additivity is derived, from one structural premise: a state's record is
  the mode-tagged union of per-mode records (marks are local to modes).
* `sq_scale_burden`: such a limit exists and is the squared amplitude: with ⌊2^t a²⌋ marks per
  mode at scale t, normalised by 2^t, the scale burden of x converges to Σ_q x_q².
  The record construction does not by itself pick a²: ⌊2^t |a|⌋ marks would give |a|. The
  selection is done by (b).

## (b) Invariance, from conservation under every elementary skew generator

* `skewGen p q`: the elementary skew generator J_pq, with (J y)_p = −y_q, (J y)_q = y_p and
  (J y)_r = 0 otherwise; `skewGen_skew`: ⟨J y, y⟩ = 0.
* `planeRot_hasDerivAt`: the rotation by θ in the (p, q) plane is the flow of J_pq.
  `rot_invariant_of_flow_conserved`: a burden conserved along every flow curve of J_pq is
  invariant under every rotation of that plane.
* `additive_invariant_quadratic`: for n ≥ 2 modes, an additive burden Σ g_q(x_q) with each g_q
  differentiable and invariant under every plane rotation is c ‖x‖² + Σ_q g_q(0), one c for all
  modes. `quadratic_invariant` is the converse.
* `derived_burden`: the chain. A scale-limit record burden with differentiable per-mode limits,
  conserved by the flow of every elementary skew generator, is c ‖x‖² + d.

## The τ-independence link, and what stays open

* `tau_independent_conserved`: if a burden law assigns to each admissible τ (a set containing
  every J_pq) a functional conserved by τ's flow, and the functional does not depend on which τ
  is realised, then the one functional is conserved by every J_pq. `tau_independent_quadratic`
  combines it with (a).
* `single_tau_insufficient`: τ-independence is needed. On three modes x₀² + x₁² + x₂⁴ is
  additive and conserved by every rotation of the (0, 1) plane (the flow of the realised
  τ = J₀₁), but is not c ‖x‖² + d.

Derived: additivity (from mode-local records), rotation invariance of every plane (from
conservation along every elementary skew flow), and the quadratic form with a common c.
Assumed, stated as hypotheses: (i) records of a state are mode-tagged unions of per-mode records;
(ii) the per-mode normalised counts converge, and the limits are differentiable;
(iii) the burden functional is the same whichever admissible τ is realised (τ-independence).
(iii) is not derived from the six conditions here: `BurdenNotDetermined` shows the six truth
values do not determine burden at all, so "defined by the six conditions only" cannot be used as
a premise from which τ-independence follows; it is a symmetry principle taken as given.
-/

namespace ToE.BurdenAdditivity

open Real Filter Topology

/-! ## (a) Additivity -/

section Additivity

variable {ι Λ : Type} [Fintype ι]

/-- The record of a state: every mode's marks, each tagged by its mode. -/
def stateRecord (r : ι → ℝ → Finset Λ) (x : ι → ℝ) : Finset (Σ _ : ι, Λ) :=
  Finset.univ.sigma fun q => r q (x q)

theorem card_stateRecord (r : ι → ℝ → Finset Λ) (x : ι → ℝ) :
    (stateRecord r x).card = ∑ q, (r q (x q)).card := by
  simp [stateRecord, Finset.card_sigma]

/-- The record burden (`RecordBurden.burden`) of a family of states is the double sum. -/
theorem recordBurden_stateRecord {Ω : Type} [Fintype Ω] (r : ι → ℝ → Finset Λ)
    (s : Ω → ι → ℝ) :
    ToE.RecordBurden.burden (fun w => stateRecord r (s w)) = ∑ w, ∑ q, (r q (s w q)).card := by
  simp only [ToE.RecordBurden.burden, card_stateRecord]

/-- The normalised record count at scale t. -/
noncomputable def scaleBurden (r : ℕ → ι → ℝ → Finset Λ) (w : ℕ → ℝ) (t : ℕ) (x : ι → ℝ) :
    ℝ :=
  ((stateRecord (r t) x).card : ℝ) / w t

theorem scaleBurden_eq (r : ℕ → ι → ℝ → Finset Λ) (w : ℕ → ℝ) (t : ℕ) (x : ι → ℝ) :
    scaleBurden r w t x = ∑ q, ((r t q (x q)).card : ℝ) / w t := by
  rw [scaleBurden, card_stateRecord, Nat.cast_sum, Finset.sum_div]

/-- Additivity passes to the scale limit. -/
theorem limit_additive (r : ℕ → ι → ℝ → Finset Λ) (w : ℕ → ℝ) (g : ι → ℝ → ℝ)
    (hg : ∀ q a, Tendsto (fun t => ((r t q a).card : ℝ) / w t) atTop (𝓝 (g q a)))
    (x : ι → ℝ) :
    Tendsto (fun t => scaleBurden r w t x) atTop (𝓝 (∑ q, g q (x q))) := by
  simp_rw [scaleBurden_eq]
  exact tendsto_finsetSum _ fun q _ => hg q (x q)

/-- Any burden that is the scale limit of record counts is additive over modes. -/
theorem scale_burden_additive (r : ℕ → ι → ℝ → Finset Λ) (w : ℕ → ℝ) (g : ι → ℝ → ℝ)
    (hg : ∀ q a, Tendsto (fun t => ((r t q a).card : ℝ) / w t) atTop (𝓝 (g q a)))
    (B : (ι → ℝ) → ℝ) (hB : ∀ x, Tendsto (fun t => scaleBurden r w t x) atTop (𝓝 (B x)))
    (x : ι → ℝ) : B x = ∑ q, g q (x q) :=
  tendsto_nhds_unique (hB x) (limit_additive r w g hg x)

/-- ⌊2^t a²⌋ marks for amplitude a at scale t. -/
noncomputable def sqMarks (t : ℕ) (_ : ι) (a : ℝ) : Finset ℕ := Finset.range ⌊(2 : ℝ) ^ t * a ^ 2⌋₊

theorem sqMarks_tendsto (a : ℝ) :
    Tendsto (fun t : ℕ => (((Finset.range ⌊(2 : ℝ) ^ t * a ^ 2⌋₊).card : ℕ) : ℝ) / 2 ^ t)
      atTop (𝓝 (a ^ 2)) := by
  have hlow : Tendsto (fun t : ℕ => a ^ 2 - (1 / 2 : ℝ) ^ t) atTop (𝓝 (a ^ 2)) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_sub (a ^ 2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun t => ?_)
    (fun t => ?_)
  · have hp : (0 : ℝ) < 2 ^ t := pow_pos (by norm_num) t
    have hy : (2 : ℝ) ^ t * a ^ 2 < ⌊(2 : ℝ) ^ t * a ^ 2⌋₊ + 1 := Nat.lt_floor_add_one _
    have hk : (1 / 2 : ℝ) ^ t * 2 ^ t = 1 := by rw [← mul_pow]; norm_num
    simp only [Finset.card_range]
    rw [le_div_iff₀ hp]
    nlinarith
  · have hp : (0 : ℝ) < 2 ^ t := pow_pos (by norm_num) t
    have hy : (⌊(2 : ℝ) ^ t * a ^ 2⌋₊ : ℝ) ≤ 2 ^ t * a ^ 2 :=
      Nat.floor_le (mul_nonneg hp.le (sq_nonneg a))
    simp only [Finset.card_range]
    rw [div_le_iff₀ hp]
    linarith

/-- The squared-amplitude burden is a scale limit of record counts. -/
theorem sq_scale_burden (x : ι → ℝ) :
    Tendsto (fun t => scaleBurden (fun t => sqMarks (ι := ι) t) (fun t => (2 : ℝ) ^ t) t x)
      atTop (𝓝 (∑ q, x q ^ 2)) :=
  limit_additive _ _ (fun _ a => a ^ 2) (fun _ a => sqMarks_tendsto a) x

end Additivity

/-! ## (b) Plane rotations, skew generators, and the n-mode quadratic law -/

section Rotations

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Rotation by θ in the plane of modes p and q. -/
noncomputable def planeRot (p q : ι) (θ : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun r => if r = p then x p * cos θ - x q * sin θ
    else if r = q then x p * sin θ + x q * cos θ else x r

/-- The elementary skew generator J_pq. -/
def skewGen (p q : ι) (y : ι → ℝ) : ι → ℝ :=
  fun r => if r = p then - y q else if r = q then y p else 0

theorem skewGen_skew {p q : ι} (hpq : p ≠ q) (y : ι → ℝ) : ∑ r, skewGen p q y r * y r = 0 := by
  rw [Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq]
  · simp [skewGen, hpq.symm]; ring
  · intro r _ h
    simp [skewGen, h.1, h.2]

omit [Fintype ι] in
theorem planeRot_zero (p q : ι) (x : ι → ℝ) : planeRot p q 0 x = x := by
  funext r
  simp only [planeRot, cos_zero, sin_zero, mul_one, mul_zero, sub_zero, zero_add]
  split_ifs with h1 h2
  · rw [h1]
  · rw [h2]
  · rfl

omit [Fintype ι] in
/-- The plane rotation is the flow of the elementary skew generator. -/
theorem planeRot_hasDerivAt {p q : ι} (hpq : p ≠ q) (x : ι → ℝ) (θ : ℝ) :
    HasDerivAt (fun θ => planeRot p q θ x) (skewGen p q (planeRot p q θ x)) θ := by
  rw [hasDerivAt_pi]
  intro r
  by_cases hp : r = p
  · have := ((hasDerivAt_cos θ).const_mul (x p)).sub ((hasDerivAt_sin θ).const_mul (x q))
    simp only [planeRot, skewGen, hp, ite_true, hpq.symm, ite_false]
    convert this using 1
    ring
  · by_cases hq : r = q
    · have := ((hasDerivAt_sin θ).const_mul (x p)).add ((hasDerivAt_cos θ).const_mul (x q))
      simp only [planeRot, skewGen, hq, ite_true, hpq.symm, ite_false]
      convert this using 1
      ring
    · simp only [planeRot, skewGen, hp, hq, ite_false]
      exact hasDerivAt_const _ _

omit [Fintype ι] in
/-- Conservation along every flow curve of J_pq gives invariance under every rotation of the
(p, q) plane. -/
theorem rot_invariant_of_flow_conserved {α : Type*} (B : (ι → ℝ) → α) {p q : ι} (hpq : p ≠ q)
    (hB : ∀ γ : ℝ → ι → ℝ, (∀ t, HasDerivAt γ (skewGen p q (γ t)) t) →
      ∀ t, B (γ t) = B (γ 0)) (θ : ℝ) (x : ι → ℝ) :
    B (planeRot p q θ x) = B x := by
  have := hB (fun θ => planeRot p q θ x) (fun t => planeRot_hasDerivAt hpq x t) θ
  rwa [planeRot_zero] at this

/-- A rotation of the (p, q) plane changes an additive burden only in modes p and q. -/
theorem sum_sub_planeRot (g : ι → ℝ → ℝ) {p q : ι} (hpq : p ≠ q) (θ : ℝ) (x : ι → ℝ) :
    ∑ r, g r (planeRot p q θ x r) - ∑ r, g r (x r) =
      (g p (x p * cos θ - x q * sin θ) - g p (x p)) +
        (g q (x p * sin θ + x q * cos θ) - g q (x q)) := by
  rw [← Finset.sum_sub_distrib,
    Finset.sum_eq_add_of_mem p q (Finset.mem_univ _) (Finset.mem_univ _) hpq]
  · simp [planeRot, hpq.symm]
  · intro r _ h
    simp [planeRot, h.1, h.2]

/-- Two-mode reduction: invariance of the additive burden gives the hypothesis of
`burden_quadratic` for the pair (p, q). -/
theorem pair_rotation (g : ι → ℝ → ℝ) {p q : ι} (hpq : p ≠ q)
    (hrot : ∀ θ x, ∑ r, g r (planeRot p q θ x r) = ∑ r, g r (x r)) (a b θ : ℝ) :
    g p (a * cos θ - b * sin θ) + g q (a * sin θ + b * cos θ) = g p a + g q b := by
  set x : ι → ℝ := fun r => if r = p then a else if r = q then b else 0 with hx
  have hxp : x p = a := by simp [hx]
  have hxq : x q = b := by simp [hx, hpq.symm]
  have h := sum_sub_planeRot g hpq θ x
  rw [hrot θ x, sub_self, hxp, hxq] at h
  linarith

theorem pair_quad (g : ι → ℝ → ℝ) (hg : ∀ q, Differentiable ℝ (g q)) {p q : ι} (hpq : p ≠ q)
    (hrot : ∀ θ x, ∑ r, g r (planeRot p q θ x r) = ∑ r, g r (x r)) :
    (∀ a, g p a = (g p 1 - g p 0) * a ^ 2 + g p 0) ∧
      (∀ b, g q b = (g p 1 - g p 0) * b ^ 2 + g q 0) := by
  obtain ⟨c, dg, dh, h1, h2⟩ := ToE.ReplayIdentifications.burden_quadratic (g p) (g q) (hg p)
    (hg q) (pair_rotation g hpq hrot)
  have e0 := h1 0
  have e1 := h1 1
  have f0 := h2 0
  have hc : g p 1 - g p 0 = c := by rw [e0, e1]; ring
  refine ⟨fun a => ?_, fun b => ?_⟩
  · rw [hc, h1 a, e0]; ring
  · rw [hc, h2 b, f0]; ring

/-- The n-mode law: an additive burden, differentiable in each mode and invariant under every
rotation of every plane of two modes, is c ‖x‖² + Σ_q g_q(0) with one c. -/
theorem additive_invariant_quadratic [Nontrivial ι] (g : ι → ℝ → ℝ)
    (hg : ∀ q, Differentiable ℝ (g q))
    (hrot : ∀ p q, p ≠ q → ∀ θ x, ∑ r, g r (planeRot p q θ x r) = ∑ r, g r (x r)) :
    ∃ c : ℝ, ∀ x : ι → ℝ, ∑ r, g r (x r) = c * ∑ r, x r ^ 2 + ∑ r, g r 0 := by
  obtain ⟨p0, p1, h01⟩ := exists_pair_ne ι
  refine ⟨g p0 1 - g p0 0, fun x => ?_⟩
  have hall : ∀ q a, g q a = (g p0 1 - g p0 0) * a ^ 2 + g q 0 := by
    intro q a
    by_cases hq : q = p0
    · subst hq
      exact (pair_quad g hg h01 (hrot _ _ h01)).1 a
    · exact (pair_quad g hg (Ne.symm hq) (hrot _ _ (Ne.symm hq))).2 a
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => hall r (x r)

/-- Conversely c ‖x‖² + d is invariant under every plane rotation. -/
theorem quadratic_invariant (c d : ℝ) {p q : ι} (hpq : p ≠ q) (θ : ℝ) (x : ι → ℝ) :
    c * ∑ r, planeRot p q θ x r ^ 2 + d = c * ∑ r, x r ^ 2 + d := by
  have h := sum_sub_planeRot (fun _ a => a ^ 2) hpq θ x
  have hs := sin_sq_add_cos_sq θ
  have : ∑ r, planeRot p q θ x r ^ 2 = ∑ r, x r ^ 2 := by
    have : (x p * cos θ - x q * sin θ) ^ 2 - x p ^ 2 + ((x p * sin θ + x q * cos θ) ^ 2
        - x q ^ 2) = 0 := by
      have : (x p * cos θ - x q * sin θ) ^ 2 + (x p * sin θ + x q * cos θ) ^ 2 =
          (x p ^ 2 + x q ^ 2) * (sin θ ^ 2 + cos θ ^ 2) := by ring
      nlinarith
    linarith
  rw [this]

/-- The chain: a scale-limit record burden with differentiable per-mode limits, conserved by the
flow of every elementary skew generator, is c ‖x‖² + d. -/
theorem derived_burden [Nontrivial ι] {Λ : Type} [DecidableEq Λ]
    (rec : ℕ → ι → ℝ → Finset Λ) (w : ℕ → ℝ) (g : ι → ℝ → ℝ)
    (hlim : ∀ q a, Tendsto (fun t => ((rec t q a).card : ℝ) / w t) atTop (𝓝 (g q a)))
    (hg : ∀ q, Differentiable ℝ (g q))
    (B : (ι → ℝ) → ℝ) (hB : ∀ x, Tendsto (fun t => scaleBurden rec w t x) atTop (𝓝 (B x)))
    (hcons : ∀ p q, p ≠ q → ∀ γ : ℝ → ι → ℝ, (∀ t, HasDerivAt γ (skewGen p q (γ t)) t) →
      ∀ t, B (γ t) = B (γ 0)) :
    ∃ c d : ℝ, ∀ x, B x = c * ∑ r, x r ^ 2 + d := by
  have hadd := scale_burden_additive rec w g hlim B hB
  obtain ⟨c, hc⟩ := additive_invariant_quadratic g hg fun p q hpq θ x => by
    rw [← hadd, ← hadd]
    exact rot_invariant_of_flow_conserved B hpq (hcons p q hpq) θ x
  exact ⟨c, ∑ r, g r 0, fun x => by rw [hadd, hc]⟩

end Rotations

/-! ## The τ-independence link -/

section TauIndependence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- A burden law assigns to each admissible generator τ a functional conserved by τ's flow. If
the admissible set contains every elementary J_pq and the functional does not depend on which τ
is realised, the one functional is conserved by every J_pq flow. -/
theorem tau_independent_conserved (Adm : Set ((ι → ℝ) → ι → ℝ))
    (hAdm : ∀ p q, p ≠ q → skewGen p q ∈ Adm)
    (law : ((ι → ℝ) → ι → ℝ) → (ι → ℝ) → ℝ)
    (hcons : ∀ τ ∈ Adm, ∀ γ : ℝ → ι → ℝ, (∀ t, HasDerivAt γ (τ (γ t)) t) →
      ∀ t, law τ (γ t) = law τ (γ 0))
    (hind : ∀ τ ∈ Adm, ∀ τ' ∈ Adm, law τ = law τ') (τ₀ : (ι → ℝ) → ι → ℝ) (h₀ : τ₀ ∈ Adm) :
    ∀ p q, p ≠ q → ∀ γ : ℝ → ι → ℝ, (∀ t, HasDerivAt γ (skewGen p q (γ t)) t) →
      ∀ t, law τ₀ (γ t) = law τ₀ (γ 0) := by
  intro p q hpq γ hγ t
  rw [hind τ₀ h₀ _ (hAdm p q hpq)]
  exact hcons _ (hAdm p q hpq) γ hγ t

/-- The full result from a τ-independent law whose functional is a scale-limit record burden. -/
theorem tau_independent_quadratic [Nontrivial ι] {Λ : Type} [DecidableEq Λ]
    (rec : ℕ → ι → ℝ → Finset Λ) (w : ℕ → ℝ) (g : ι → ℝ → ℝ)
    (hlim : ∀ q a, Tendsto (fun t => ((rec t q a).card : ℝ) / w t) atTop (𝓝 (g q a)))
    (hg : ∀ q, Differentiable ℝ (g q))
    (Adm : Set ((ι → ℝ) → ι → ℝ)) (hAdm : ∀ p q, p ≠ q → skewGen p q ∈ Adm)
    (law : ((ι → ℝ) → ι → ℝ) → (ι → ℝ) → ℝ)
    (hcons : ∀ τ ∈ Adm, ∀ γ : ℝ → ι → ℝ, (∀ t, HasDerivAt γ (τ (γ t)) t) →
      ∀ t, law τ (γ t) = law τ (γ 0))
    (hind : ∀ τ ∈ Adm, ∀ τ' ∈ Adm, law τ = law τ') (τ₀ : (ι → ℝ) → ι → ℝ) (h₀ : τ₀ ∈ Adm)
    (hB : ∀ x, Tendsto (fun t => scaleBurden rec w t x) atTop (𝓝 (law τ₀ x))) :
    ∃ c d : ℝ, ∀ x, law τ₀ x = c * ∑ r, x r ^ 2 + d :=
  derived_burden rec w g hlim hg (law τ₀) hB
    (tau_independent_conserved Adm hAdm law hcons hind τ₀ h₀)

/-- Per-mode weights of the counterexample: a⁴ on mode 2, a² elsewhere. -/
noncomputable def gCounter (r : Fin 3) (a : ℝ) : ℝ := if r = 2 then a ^ 4 else a ^ 2

/-- τ-independence is needed: x₀² + x₁² + x₂⁴ is additive and conserved by every rotation of the
(0, 1) plane, the flow of the realised τ = J₀₁, but it is not c ‖x‖² + d. -/
theorem single_tau_insufficient :
    (∀ θ x, ∑ r, gCounter r (planeRot 0 1 θ x r) = ∑ r, gCounter r (x r)) ∧
      ¬ ∃ c d : ℝ, ∀ x : Fin 3 → ℝ, ∑ r, gCounter r (x r) = c * ∑ r, x r ^ 2 + d := by
  refine ⟨fun θ x => ?_, ?_⟩
  · have h := sum_sub_planeRot gCounter (by decide : (0 : Fin 3) ≠ 1) θ x
    have hs := sin_sq_add_cos_sq θ
    have g0 : ∀ a, gCounter 0 a = a ^ 2 := fun a => by simp [gCounter]
    have g1 : ∀ a, gCounter 1 a = a ^ 2 := fun a => by simp [gCounter]
    rw [g0, g0, g1, g1] at h
    have : (x 0 * cos θ - x 1 * sin θ) ^ 2 + (x 0 * sin θ + x 1 * cos θ) ^ 2 =
        (x 0 ^ 2 + x 1 ^ 2) * (sin θ ^ 2 + cos θ ^ 2) := by ring
    nlinarith
  · rintro ⟨c, d, h⟩
    have h0 := h (fun _ => 0)
    have h1 := h (fun r => if r = 2 then 1 else 0)
    have h2 := h (fun r => if r = 2 then 2 else 0)
    simp [Fin.sum_univ_three, gCounter] at h0 h1 h2
    linarith

end TauIndependence

end ToE.BurdenAdditivity
