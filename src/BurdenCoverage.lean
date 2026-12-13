import Mathlib
import OperatorSpine
import SpineJoin
import BurdenAdditivity
import TauHistory

/-!
# The block-blind quadratic burden on the spine: what forces it

`TauHistory` showed the spine's realised couplings τσ never cover so(n²): they commute with every
weight invariant under the diagonal relabelling σ × σ, so Σ_i x_ii² and the total mass are
conserved along every history and are not c ‖x‖² + d. This file settles the three routes to the
block-blind form c ‖x‖² + d.

## Route 1: mixing from the rest of the step (fails; proved)

* `subdiff_linForce`: σ's forcing Φ(x) = ⟪c, x⟫ has subdifferential exactly {c} at every point: a
  constant, with no linear part.
* `step_operator`: so the spine operator κ + τ + σ is x ↦ N_K(x) + τ x + c. Its only linear
  generator is τ; κ is a normal cone (not linear, no flow), σ a constant shift. The realised
  linear family is exactly {τσ}, which `TauHistory.spine_not_covering` shows does not cover. No
  generator mixing diagonal and off-diagonal coordinates comes from the step.

## Route 2: independent relabelling of possibilities and marks (succeeds; proved)

The arena's coordinates are possibility–mark pairs (`SpineJoin.E n = EuclideanSpace ℝ (n × n)`,
rows possibilities, columns marks). Relabelling possibilities and marks separately is exactly
`NullAndO.Iso` (independent `eΩ`, `eΛ`), the iso-invariance already used for the 𝒢 conditions.

* `indep_transitive`: independent relabellings σ × ρ act transitively on all n² pairs (diagonal
  pairs are moved off the diagonal).
* `K_indep_invariant`: the closure feasibility set K (doubly stochastic matrices) is invariant
  under them, so they are symmetries of the arena.
* `invariant_common`, `iso_common`: an additive burden Σ_p g_p(x_p) invariant under them has one
  profile: g_p(a) − g_p(0) is the same function of a for every pair p.
* `common_quadratic`: an additive burden with one differentiable profile h, conserved along the
  flow of x ↦ x∘e⁻¹ − x∘e for a permutation e with a point p₀, e p₀ ≠ p₀, e² p₀ ≠ p₀, has
  h(a) = α a² + β a + h(0).
* `iso_burden_quadratic` (main): an additive differentiable burden on possibility–mark weights,
  invariant under independent relabelling of possibilities and marks and conserved along ONE
  realised non-zero coupling τσ, is α Σ_p x_p² + β Σ_p x_p + d.
  `history_iso_quadratic`: the same for a history that realises at least one non-zero coupling.
* `iso_burden_on_K` (main): on the closure set K, Σ_p x_p = n, so the burden is
  α ‖x‖² + (β n + d): block-blind quadratic plus a constant.
* `quadratic_conserved`, `quadratic_iso_invariant`: conversely every α Σ x² + β Σ x + d is
  conserved along every τσ and invariant under every σ × ρ. The form is exact.

## What the premises buy, and what stays open (countermodels, proved)

* `diag_not_iso`: Σ_i x_ii² (TauHistory's countermodel, invariant under σ × σ) is not invariant
  under independent relabelling. Diagonal relabelling alone is not enough; independence is the
  premise that does the work.
* `mass_iso_counter`: the total mass Σ_p x_p is iso-invariant, additive and conserved by every
  τσ, and is not c ‖x‖² + d off K. The linear term is removed only by restricting to K.
* `fin_two_counter`: on two possibilities every coupling is zero (`TauHistory.tauC_fin_two`), and
  Σ_p x_p⁴ is iso-invariant, additive, conserved, and not α Σ x² + β Σ x + d. The derivation
  needs n ≥ 3 (a registration with a cycle of length ≥ 3), which is exactly τσ ≠ 0.

Derived: c ‖x‖² + const on K, for n ≥ 3, from (i) additivity with differentiable per-pair
profiles (`BurdenAdditivity`, from mode-local records), (ii) burden invariance under independent
relabelling of possibilities and marks (`NullAndO.Iso`), (iii) conservation along one realised
non-zero coupling τσ (no τ-independence, no coverage). Open: that the burden, a status quantity,
must be Iso-invariant even though τ itself (κ relabelling both sides by the same σ) is only
σ × σ-covariant; the sign of α; the case n = 2.
-/

namespace ToE.BurdenCoverage

open ToE.TauHistory ToE.OperatorSpine ToE.SpineJoin
open scoped InnerProductSpace

/-! ## Route 1: the step's linear part is τ alone -/

section Route1

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The subdifferential of linear forcing is the constant `{c}`: σ has no linear part. -/
theorem subdiff_linForce (c x : F) : subdiff (linForce c) x = {c} := by
  ext g
  simp only [subdiff, linForce, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    have h1 := h (x + (g - c))
    rw [add_sub_cancel_left, inner_add_right] at h1
    have h2 : ⟪g - c, g - c⟫_ℝ ≤ 0 := by rw [inner_sub_left]; linarith
    exact sub_eq_zero.1 (real_inner_self_nonpos.1 h2)
  · rintro rfl y
    rw [inner_sub_right]; linarith

/-- The spine operator κ + τ + σ is `x ↦ N_K(x) + L x + c`: its only linear generator is the
coupling `L`. -/
theorem step_operator (K : Set F) (L : F →L[ℝ] F) (c x : F) :
    addOp (addOp (normalCone K) (linOp L)) (subdiff (linForce c)) x =
      {w | ∃ u ∈ normalCone K x, w = u + L x + c} := by
  ext w
  simp only [addOp, linOp, subdiff_linForce, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, ⟨u, hu, l, rfl, rfl⟩, c', rfl, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u + L x, ⟨u, hu, L x, rfl, rfl⟩, c, rfl, rfl⟩

end Route1

/-! ## Route 2: independent relabelling of possibilities and marks -/

section Additive

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An additive burden. -/
def addB (g : ι → ℝ → ℝ) (x : ι → ℝ) : ℝ := ∑ q, g q (x q)

theorem addB_single (g : ι → ℝ → ℝ) (r : ι) (a : ℝ) :
    addB g (Pi.single r a) = g r a - g r 0 + ∑ q, g q 0 := by
  have h : ∑ q, (g q ((Pi.single r a : ι → ℝ) q) - g q 0) = g r a - g r 0 := by
    rw [Fintype.sum_eq_single r]
    · simp
    · intro q hq; simp [hq]
  rw [← h, addB, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

omit [Fintype ι] in
theorem single_comp (e : Equiv.Perm ι) (q : ι) (a : ℝ) :
    (Pi.single q a : ι → ℝ) ∘ e = Pi.single (e.symm q) a := by
  funext r
  simp only [Function.comp_apply, Pi.single_apply, Equiv.eq_symm_apply]

/-- An additive burden invariant under a transitive family of relabellings has one profile. -/
theorem invariant_common (g : ι → ℝ → ℝ) (G : Set (Equiv.Perm ι))
    (htrans : ∀ p q, ∃ e ∈ G, e p = q)
    (hinv : ∀ e ∈ G, ∀ x, addB g (x ∘ e) = addB g x) :
    ∀ p q a, g p a - g p 0 = g q a - g q 0 := by
  intro p q a
  obtain ⟨e, he, hpq⟩ := htrans p q
  have h := hinv e he (Pi.single q a)
  have hs : e.symm q = p := by rw [Equiv.symm_apply_eq]; exact hpq.symm
  rw [single_comp, hs, addB_single, addB_single] at h
  linarith

/-- The coupling `x ↦ x ∘ e⁻¹ − x ∘ e` of a permutation `e`, at the derivative level: an additive
burden with one differentiable profile `h` that this coupling conserves infinitesimally is
quadratic, provided `e` has a point that is moved and not returned in two steps. -/
theorem common_quadratic (h : ℝ → ℝ) (hh : Differentiable ℝ h) (e : Equiv.Perm ι) (p0 : ι)
    (h1 : e p0 ≠ p0) (h2 : e (e p0) ≠ p0)
    (hcons : ∀ x : ι → ℝ, ∑ q, deriv h (x q) * (x (e.symm q) - x (e q)) = 0) :
    ∃ α β : ℝ, ∀ a, h a = α * a ^ 2 + β * a + h 0 := by
  set p1 := e p0 with hp1
  set k : ℝ → ℝ := fun a => deriv h a - deriv h 0 with hk
  have hne : p0 ≠ p1 := fun h' => h1 h'.symm
  have hs0 : e.symm p0 ≠ p0 := fun h' => h1 (by
    have := congrArg e h'; simpa using this.symm)
  have hs1 : e.symm p0 ≠ p1 := fun h' => h2 (by
    have := congrArg e h'; simp at this; exact this.symm)
  have he0 : e p1 ≠ p0 := h2
  have he1 : e p1 ≠ p1 := fun h' => h1 (e.injective h')
  have key : ∀ s t : ℝ, k s * (0 - t) + k t * (s - 0) = 0 := by
    intro s t
    let x : ι → ℝ := fun r => if r = p0 then s else if r = p1 then t else 0
    have hx0 : ∀ r, r ≠ p0 → r ≠ p1 → x r = 0 := fun r a b => by simp [x, a, b]
    have hsplit : ∑ q, deriv h (x q) * (x (e.symm q) - x (e q)) =
        ∑ q, k (x q) * (x (e.symm q) - x (e q)) +
          deriv h 0 * ∑ q, (x (e.symm q) - x (e q)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by simp only [k]; ring
    have hzero : ∑ q, (x (e.symm q) - x (e q)) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero, Equiv.sum_comp e.symm x, Equiv.sum_comp e x]
    have htwo : ∑ q, k (x q) * (x (e.symm q) - x (e q)) =
        k (x p0) * (x (e.symm p0) - x (e p0)) + k (x p1) * (x (e.symm p1) - x (e p1)) := by
      refine Fintype.sum_eq_add p0 p1 hne fun r ⟨a, b⟩ => ?_
      simp [hx0 r a b, k]
    have hc := hcons x
    rw [hsplit, hzero, mul_zero, add_zero, htwo] at hc
    have e1 : e.symm p1 = p0 := by simp [hp1]
    have xp0 : x p0 = s := by simp [x]
    have xp1 : x p1 = t := by simp [x, hne.symm]
    rw [e1, ← hp1, hx0 _ hs0 hs1, hx0 _ he0 he1, xp0, xp1] at hc
    exact hc
  have hlin : ∀ t, deriv h t = deriv h 0 + k 1 * t := by
    intro t
    have := key 1 t
    simp only [k] at this ⊢
    linarith
  refine ⟨k 1 / 2, deriv h 0, fun a => ?_⟩
  let φ : ℝ → ℝ := fun a => h a - (k 1 / 2 * a ^ 2 + deriv h 0 * a)
  have hφ : ∀ a, HasDerivAt φ 0 a := by
    intro a
    have hq : HasDerivAt (fun a : ℝ => k 1 / 2 * a ^ 2 + deriv h 0 * a)
        (k 1 * a + deriv h 0) a := by
      have := ((hasDerivAt_pow 2 a).const_mul (k 1 / 2)).add
        ((hasDerivAt_id' a).const_mul (deriv h 0))
      convert this using 1; push_cast; ring
    have := (hh a).hasDerivAt.sub hq
    convert this using 1
    rw [hlin a]; ring
  have hc := is_const_of_deriv_eq_zero (fun a => (hφ a).differentiableAt)
    (fun a => (hφ a).deriv) a 0
  simp only [φ] at hc
  linarith

end Additive

section Spine

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Independent relabellings of possibilities (rows) and marks (columns). -/
def indep : Set (Equiv.Perm (n × n)) := {e | ∃ σ ρ : Equiv.Perm n, e = σ.prodCongr ρ}

omit [Fintype n] in
/-- They act transitively on possibility–mark pairs. -/
theorem indep_transitive (p q : n × n) : ∃ e ∈ (indep : Set (Equiv.Perm (n × n))), e p = q :=
  ⟨(Equiv.swap p.1 q.1).prodCongr (Equiv.swap p.2 q.2), ⟨_, _, rfl⟩, by
    ext <;> simp⟩

/-- The closure feasibility set (doubly stochastic) is invariant under them. -/
theorem K_indep_invariant (σ ρ : Equiv.Perm n) {M : Matrix n n ℝ}
    (hM : M ∈ doublyStochastic ℝ n) :
    Matrix.of (fun i j => M (σ i) (ρ j)) ∈ doublyStochastic ℝ n := by
  rw [mem_doublyStochastic_iff_sum] at hM ⊢
  obtain ⟨h0, hr, hc⟩ := hM
  simp only [Matrix.of_apply]
  refine ⟨fun i j => h0 _ _, fun i => ?_, fun j => ?_⟩
  · rw [Equiv.sum_comp ρ (fun j => M (σ i) j)]; exact hr _
  · rw [Equiv.sum_comp σ (fun i => M i (ρ j))]; exact hc _

/-- Iso-invariance: the burden does not change when possibilities and marks are relabelled
separately (`NullAndO.Iso`). -/
def IsoInvariant (B : (n × n → ℝ) → ℝ) : Prop :=
  ∀ σ ρ : Equiv.Perm n, ∀ x, B (x ∘ σ.prodCongr ρ) = B x

/-- An iso-invariant additive burden has one profile on every pair. -/
theorem iso_common (g : n × n → ℝ → ℝ) (hiso : IsoInvariant (addB g)) :
    ∀ p q a, g p a - g p 0 = g q a - g q 0 :=
  invariant_common g indep indep_transitive (by
    rintro _ ⟨σ, ρ, rfl⟩ x; exact hiso σ ρ x)

omit [DecidableEq n] in
theorem addDeriv_apply' (g : n × n → ℝ → ℝ) (x y : n × n → ℝ) :
    addDeriv g x y = ∑ q, deriv (g q) (x q) * y q := by
  simp [addDeriv]

/-- **Main.** An additive, differentiable burden on possibility–mark weights, invariant under
independent relabelling of possibilities and marks, and conserved along one non-zero realised
coupling τσ, is α Σ x_p² + β Σ x_p + d. -/
theorem iso_burden_quadratic (g : n × n → ℝ → ℝ) (hg : ∀ q, Differentiable ℝ (g q))
    (hiso : IsoInvariant (addB g)) (σ : Equiv.Perm n) (hσ : tauC σ ≠ 0)
    (hcons : FlowConserved (addB g) (tauC σ)) :
    ∃ α β d : ℝ, ∀ x, addB g x = α * ∑ p, x p ^ 2 + β * ∑ p, x p + d := by
  -- a point moved by σ and not returned in two steps
  have hσσ : σ * σ ≠ 1 := fun h => hσ (tauC_involution σ h)
  obtain ⟨a, ha⟩ : ∃ a, σ (σ a) ≠ a := by
    by_contra hall
    push Not at hall
    exact hσσ (Equiv.ext fun a => by simpa [Equiv.Perm.mul_apply] using hall a)
  have ha1 : σ a ≠ a := fun h => ha (by rw [h, h])
  set p0 : n × n := (a, a)
  -- one profile
  have hc := iso_common g hiso
  set h : ℝ → ℝ := g p0
  have hgq : ∀ q, g q = fun b => h b - h 0 + g q 0 := fun q => by
    funext b; have := hc q p0 b; simp only [h]; linarith
  have hderiv : ∀ q b, deriv (g q) b = deriv h b := fun q b => by
    rw [hgq q]
    simp only [deriv_add_const, deriv_sub_const]
  -- the infinitesimal condition
  have hinf := (flowConserved_iff (addB g) (addDeriv g)
    (additive_hasFDerivAt g hg) (tauC σ)).1 hcons
  have hcons' : ∀ x : n × n → ℝ, ∑ q, deriv h (x q) *
      (x ((relabel σ).symm q) - x (relabel σ q)) = 0 := by
    intro x
    have := hinf x
    rw [addDeriv_apply'] at this
    simpa [tauC_apply, hderiv] using this
  have hp1 : relabel σ p0 ≠ p0 := by simp [relabel, p0, ha1]
  have hp2 : relabel σ (relabel σ p0) ≠ p0 := by simp [relabel, p0, ha]
  obtain ⟨α, β, hq⟩ := common_quadratic h (hg p0) (relabel σ) p0 hp1 hp2 hcons'
  refine ⟨α, β, ∑ q, g q 0, fun x => ?_⟩
  have : addB g x = ∑ q, (α * x q ^ 2 + β * x q + g q 0) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hgq q]; beta_reduce; rw [hq (x q)]; ring
  rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- The history form: conservation along every coupling a history realises, at least one of them
non-zero. -/
theorem history_iso_quadratic (g : n × n → ℝ → ℝ) (hg : ∀ q, Differentiable ℝ (g q))
    (hiso : IsoInvariant (addB g)) (hist : ℕ → Equiv.Perm n)
    (hcons : ∀ k, FlowConserved (addB g) (tauC (hist k))) (hne : ∃ k, tauC (hist k) ≠ 0) :
    ∃ α β d : ℝ, ∀ x, addB g x = α * ∑ p, x p ^ 2 + β * ∑ p, x p + d := by
  obtain ⟨k, hk⟩ := hne
  exact iso_burden_quadratic g hg hiso (hist k) hk (hcons k)

/-- **Main, on the arena.** On the closure set K the burden is α ‖x‖² + const: block-blind
quadratic, the linear term absorbed because every state of K has total mass n. -/
theorem iso_burden_on_K (g : n × n → ℝ → ℝ) (hg : ∀ q, Differentiable ℝ (g q))
    (hiso : IsoInvariant (addB g)) (σ : Equiv.Perm n) (hσ : tauC σ ≠ 0)
    (hcons : FlowConserved (addB g) (tauC σ)) :
    ∃ α d : ℝ, ∀ M ∈ doublyStochastic ℝ n,
      addB g (fun p => M p.1 p.2) = α * ∑ p : n × n, (M p.1 p.2) ^ 2 + d := by
  obtain ⟨α, β, d, h⟩ := iso_burden_quadratic g hg hiso σ hσ hcons
  refine ⟨α, β * Fintype.card n + d, fun M hM => ?_⟩
  rw [h, Fintype.sum_prod_type (fun p : n × n => M p.1 p.2), sum_entries hM]
  ring

omit [DecidableEq n] in
/-- Conversely every α Σ x² + β Σ x + d is conserved along every realised coupling. -/
theorem quadratic_conserved (α β d : ℝ) (σ : Equiv.Perm n) :
    FlowConserved (fun x : n × n → ℝ => α * ∑ p, x p ^ 2 + β * ∑ p, x p + d) (tauC σ) := by
  have hw := spine_span_conserves (const_invariant α) (const_invariant β) (tauC σ)
    (Submodule.subset_span ⟨σ, rfl⟩)
  intro γ hγ t
  have := hw γ hγ t
  simp only [wBurden, Finset.sum_add_distrib, ← Finset.mul_sum] at this
  simp only [this]

omit [DecidableEq n] in
/-- … and invariant under independent relabelling. -/
theorem quadratic_iso_invariant (α β d : ℝ) :
    IsoInvariant (fun x : n × n → ℝ => α * ∑ p, x p ^ 2 + β * ∑ p, x p + d) := by
  intro σ ρ x
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp (σ.prodCongr ρ) (fun p => x p ^ 2), Equiv.sum_comp (σ.prodCongr ρ) x]

/-! ## Countermodels: what each premise does -/

/-- TauHistory's diagonal countermodel is not iso-invariant: relabelling marks alone moves the
diagonal. Diagonal relabelling σ × σ is not enough; independence is the premise that works. -/
theorem diag_not_iso [Nontrivial n] : ¬ IsoInvariant (wBurden (diagW (n := n)) (fun _ => 0)) := by
  intro hiso
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  have hc := iso_common (fun q b => diagW q * b ^ 2 + 0 * b) hiso (i, i) (i, j) 1
  simp [diagW, hij] at hc

omit [DecidableEq n] in
/-- Off K the linear term survives: total mass is iso-invariant, additive, conserved by every
coupling, and not c ‖x‖² + d. -/
theorem mass_iso_counter [Nonempty n] :
    IsoInvariant (wBurden (fun _ : n × n => 0) (fun _ => 1)) ∧
    (∀ σ : Equiv.Perm n, FlowConserved (wBurden (fun _ : n × n => 0) (fun _ => 1)) (tauC σ)) ∧
    ¬ ∃ c d : ℝ, ∀ x : n × n → ℝ,
      wBurden (fun _ => 0) (fun _ => 1) x = c * ∑ r, x r ^ 2 + d := by
  refine ⟨fun σ ρ x => ?_, fun σ => (mass_burden_counter (n := n)).1 _
    (Submodule.subset_span ⟨σ, rfl⟩), (mass_burden_counter (n := n)).2⟩
  simp only [wBurden, Function.comp_apply]
  exact Equiv.sum_comp (σ.prodCongr ρ) (fun p => 0 * x p ^ 2 + 1 * x p)

/-- On two possibilities nothing is forced: every coupling is zero, and Σ x_p⁴ is iso-invariant,
additive, conserved along every history, and not α Σ x² + β Σ x + d. -/
theorem fin_two_counter :
    IsoInvariant (addB (fun (_ : Fin 2 × Fin 2) (b : ℝ) => b ^ 4)) ∧
    (∀ σ : Equiv.Perm (Fin 2),
      FlowConserved (addB (fun (_ : Fin 2 × Fin 2) (b : ℝ) => b ^ 4)) (tauC σ)) ∧
    ¬ ∃ α β d : ℝ, ∀ x : Fin 2 × Fin 2 → ℝ,
      addB (fun _ b => b ^ 4) x = α * ∑ p, x p ^ 2 + β * ∑ p, x p + d := by
  refine ⟨fun σ ρ x => ?_, fun σ => fin_two_all_conserved _ σ, ?_⟩
  · simp only [addB, Function.comp_apply]
    exact Equiv.sum_comp (σ.prodCongr ρ) (fun p => x p ^ 4)
  · rintro ⟨α, β, d, h⟩
    have e : ∀ b : ℝ, addB (fun (_ : Fin 2 × Fin 2) (b : ℝ) => b ^ 4)
        (Pi.single (0, 0) b) = α * b ^ 2 + β * b + d := fun b => by
      rw [h]
      congr 2
      · rw [Fintype.sum_eq_single (0, 0)]
        · simp
        · intro q hq; simp [hq]
      · rw [Fintype.sum_eq_single (0, 0)]
        · simp
        · intro q hq; simp [hq]
    have e0 := e 0
    have e1 := e 1
    have e2 := e (-1)
    have e3 := e 2
    simp only [addB_single] at e0 e1 e2 e3
    norm_num at e0 e1 e2 e3
    linarith

end Spine

end ToE.BurdenCoverage
