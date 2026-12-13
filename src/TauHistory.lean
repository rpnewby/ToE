import Mathlib
import BurdenAdditivity
import SpineJoin

/-!
# τ along a history: the realised family of couplings, and what it can force

`BurdenAdditivity` derives c ‖x‖² + d from conservation under every elementary skew generator
`J_pq`, and gets that from τ-independence (the burden is conserved whichever admissible τ is
realised). `FutureSufficient.tau_gap` shows invariance on equivalent histories does not give
τ-independence. This file tests a route that needs no counterfactual τ: along a history the
registration σ changes, so the history realises a family of couplings {τ σ_k}, and a burden
conserved along the actual history is conserved by every realised member.

## 1. Conservation is linear in the generator (proved, general)

* `flowConserved_iff`: for B with derivative B' (any complete normed space), B is conserved along
  every flow curve of the linear field J iff B' x (J x) = 0 for all x. (⇒ uses the flow
  t ↦ exp(tJ) x, `flow_exists`.)
* `infinitesimal_span`, `conserved_span`, `history_conserved_span`: so a burden conserved by each
  realised coupling is conserved by every element of their real span. No Lie brackets needed.
* `zero_conserves`: the zero field conserves every function.

## 2. Coverage replaces τ-independence (proved, abstract)

* `coverage_quadratic`, `history_quadratic`: if an additive burden Σ g_q(x_q), g_q differentiable,
  is conserved along every coupling a history realises, and the realised couplings span a space
  containing every `J_pq` (coverage), then it is c ‖x‖² + Σ g_q(0). This is
  `BurdenAdditivity.tau_independent_quadratic` with "one law for every admissible τ" replaced by
  "conserved along what actually happened" plus coverage. Coverage is a condition on the history
  (finitely many registrations suffice, since the span is finite dimensional), not on τ′s that
  never occur; it replaces `FutureSufficient.class_burdens_conserved_iff`'s "every admissible τ′
  keeps each state in its τ-future class".

## 3. The spine's realised family does not cover (proved: the route fails for the spine's τ)

`SpineJoin.tau σ = A − A⋆` with A the relabelling of possibility–mark pairs by σ × σ. In
coordinates (`tauC`, `tau_eq_tauC`): (τ σ x)_p = x(e⁻¹ p) − x(e p), e = σ × σ.
* `tauC_involution`, `tauC_fin_two`, `fin_two_all_conserved`: an involutive σ (any transposition)
  realises τ = 0. On two possibilities every realised coupling is 0, so every function at all is
  conserved along every history.
* `Keeps w v`: skew generators commuting with the weight w and killing v. `keeps_add`,
  `keeps_smul`, `keeps_bracket`, `keeps_span`: a Lie subalgebra and a subspace. `keeps_conserved`:
  every member conserves Σ_p w_p x_p² + v_p x_p. `tauC_keeps`: every realised coupling is in it
  when w, v are relabel-invariant (constant on the diagonal p.1 = p.2 and on the off-diagonal).
  So the span of all realised couplings, and the Lie algebra they generate, sit inside a proper
  subalgebra of so(n²): it preserves the diagonal and off-diagonal blocks separately and kills
  the block indicators.
* `diag_burden_counter`: Σ_i x_ii² is additive, conserved by every element of the span of all
  realised couplings (so along every history, however many registrations it visits), and not
  c ‖x‖² + d (n ≥ 2). `mass_burden_counter`: the total mass Σ_p x_p likewise (n ≥ 1).
* `spine_not_covering`: hence for n ≥ 2 the realised couplings never span every `J_pq`;
  coverage fails for the spine's τ whatever the history.

## What stays open

τ-independence is not derived from the history for the spine's τ. The weakest premise that
would do it is coverage (§2), and the spine's own coupling family violates it (§3): the family
is confined to the block-preserving subalgebra, which allows independent quadratic weights on
the diagonal and off-diagonal blocks and linear terms in the block totals. To reach c ‖x‖² + d
one needs, besides conservation, either couplings outside the relabelling family (mixing
diagonal and off-diagonal registrations) or a separate premise that the burden weights the two
blocks equally and has no linear term. The exact span of {τ σ} (the skew part of the image of
the group algebra ℝ[S_n] acting on ℝ^(n×n)) is not computed here beyond these containments.
-/

namespace ToE.TauHistory

open Real Filter Topology ToE.BurdenAdditivity

/-! ## 1. Conservation is an infinitesimal, linear condition on the generator -/

section Infinitesimal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `B` is conserved along every flow curve of the linear vector field `J`. -/
def FlowConserved (B : F → ℝ) (J : F →L[ℝ] F) : Prop :=
  ∀ γ : ℝ → F, (∀ t, HasDerivAt γ (J (γ t)) t) → ∀ t, B (γ t) = B (γ 0)

/-- Every linear vector field has a flow through every point: `t ↦ exp(tJ) x`. -/
theorem flow_exists (J : F →L[ℝ] F) (x : F) (t : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • J) x) (J (NormedSpace.exp (t • J) x)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) J t
  have := (ContinuousLinearMap.apply ℝ F x).hasFDerivAt.comp_hasDerivAt t h
  exact this

/-- Conservation along the flow of `J` holds iff `⟪∇B x, J x⟫ = 0` at every point. -/
theorem flowConserved_iff (B : F → ℝ) (B' : F → F →L[ℝ] ℝ) (hB : ∀ x, HasFDerivAt B (B' x) x)
    (J : F →L[ℝ] F) : FlowConserved B J ↔ ∀ x, B' x (J x) = 0 := by
  constructor
  · intro h x
    set γ := fun t : ℝ => NormedSpace.exp (t • J) x with hγdef
    have hγ : ∀ t, HasDerivAt γ (J (γ t)) t := flow_exists J x
    have h0 : γ 0 = x := by simp [γ]
    have hd : HasDerivAt (fun t => B (γ t)) (B' (γ 0) (J (γ 0))) 0 :=
      (hB (γ 0)).comp_hasDerivAt 0 (hγ 0)
    have hc : (fun t => B (γ t)) = fun _ => B (γ 0) := funext (h γ hγ)
    rw [hc] at hd
    have := hd.unique (hasDerivAt_const 0 (B (γ 0)))
    rwa [h0] at this
  · intro h γ hγ t
    have hd : ∀ s, HasDerivAt (fun s => B (γ s)) 0 s := fun s => by
      have := (hB (γ s)).comp_hasDerivAt s (hγ s)
      rwa [h] at this
    exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

omit [CompleteSpace F] in
/-- The zero field conserves everything: its flow curves are constant. -/
theorem zero_conserves (B : F → ℝ) : FlowConserved B 0 := by
  intro γ hγ t
  have hd : ∀ s, HasDerivAt γ 0 s := fun s => by simpa using hγ s
  rw [is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0]

omit [CompleteSpace F] in
/-- The infinitesimal condition is linear in the generator: it passes to the real span. -/
theorem infinitesimal_span (B' : F → F →L[ℝ] ℝ) (S : Set (F →L[ℝ] F))
    (hS : ∀ J ∈ S, ∀ x, B' x (J x) = 0) : ∀ J ∈ Submodule.span ℝ S, ∀ x, B' x (J x) = 0 := by
  intro J hJ
  induction hJ using Submodule.span_induction with
  | mem J h => exact hS J h
  | zero => intro x; simp
  | add J K _ _ hJ hK => intro x; simp [hJ x, hK x]
  | smul a J _ hJ => intro x; simp [hJ x]

/-- A differentiable burden conserved by every generator in `S` is conserved by every generator
in the span of `S`. -/
theorem conserved_span (B : F → ℝ) (B' : F → F →L[ℝ] ℝ) (hB : ∀ x, HasFDerivAt B (B' x) x)
    (S : Set (F →L[ℝ] F)) (hS : ∀ J ∈ S, FlowConserved B J) :
    ∀ J ∈ Submodule.span ℝ S, FlowConserved B J := fun J hJ =>
  (flowConserved_iff B B' hB J).2 <|
    infinitesimal_span B' S (fun K hK => (flowConserved_iff B B' hB K).1 (hS K hK)) J hJ

/-- A history visits registrations `hist k`; it realises the couplings `coupling (hist k)`. A
burden conserved along each realised coupling is conserved by every member of their span. -/
theorem history_conserved_span {R : Type*} (coupling : R → F →L[ℝ] F) (hist : ℕ → R)
    (B : F → ℝ) (B' : F → F →L[ℝ] ℝ) (hB : ∀ x, HasFDerivAt B (B' x) x)
    (hcons : ∀ k, FlowConserved B (coupling (hist k))) :
    ∀ J ∈ Submodule.span ℝ (Set.range fun k => coupling (hist k)), FlowConserved B J :=
  conserved_span B B' hB _ (by rintro _ ⟨k, rfl⟩; exact hcons k)

end Infinitesimal

/-! ## 2. Coverage: a realised family whose span contains every `J_pq` forces c‖x‖² + d -/

section Coverage

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The elementary skew generator `J_pq` as a continuous linear map. -/
noncomputable def skewGenL (p q : ι) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := skewGen p q
      map_add' := fun x y => by
        funext r; simp only [skewGen, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun a x => by
        funext r; simp only [skewGen, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

theorem skewGenL_apply (p q : ι) (y : ι → ℝ) : skewGenL p q y = skewGen p q y := rfl

/-- The derivative of an additive burden. -/
noncomputable def addDeriv (g : ι → ℝ → ℝ) (x : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ q, deriv (g q) (x q) • ContinuousLinearMap.proj q

omit [DecidableEq ι] in
theorem additive_hasFDerivAt (g : ι → ℝ → ℝ) (hg : ∀ q, Differentiable ℝ (g q)) (x : ι → ℝ) :
    HasFDerivAt (fun x : ι → ℝ => ∑ q, g q (x q)) (addDeriv g x) x := by
  unfold addDeriv
  exact HasFDerivAt.fun_sum (A := fun q (x : ι → ℝ) => g q (x q)) fun q _ =>
    ((hg q) (x q)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply q x)

/-- Coverage replaces τ-independence: an additive differentiable burden conserved by every
coupling in a family `S` whose real span contains every `J_pq` is c ‖x‖² + Σ g_q(0). -/
theorem coverage_quadratic [Nontrivial ι] (S : Set ((ι → ℝ) →L[ℝ] (ι → ℝ)))
    (g : ι → ℝ → ℝ) (hg : ∀ q, Differentiable ℝ (g q))
    (hcons : ∀ J ∈ S, FlowConserved (fun x : ι → ℝ => ∑ q, g q (x q)) J)
    (hcov : ∀ p q, p ≠ q → skewGenL p q ∈ Submodule.span ℝ S) :
    ∃ c : ℝ, ∀ x : ι → ℝ, ∑ r, g r (x r) = c * ∑ r, x r ^ 2 + ∑ r, g r 0 := by
  have hspan := conserved_span _ (addDeriv g) (additive_hasFDerivAt g hg) S hcons
  refine additive_invariant_quadratic g hg fun p q hpq θ x => ?_
  exact rot_invariant_of_flow_conserved (fun x : ι → ℝ => ∑ r, g r (x r)) hpq
    (fun γ hγ t => hspan _ (hcov p q hpq) γ hγ t) θ x

/-- The history form: conservation along every coupling the history realises, plus coverage
(the realised couplings span every `J_pq`), gives the quadratic burden. -/
theorem history_quadratic [Nontrivial ι] {R : Type*}
    (coupling : R → (ι → ℝ) →L[ℝ] (ι → ℝ)) (hist : ℕ → R)
    (g : ι → ℝ → ℝ) (hg : ∀ q, Differentiable ℝ (g q))
    (hcons : ∀ k, FlowConserved (fun x : ι → ℝ => ∑ q, g q (x q)) (coupling (hist k)))
    (hcov : ∀ p q, p ≠ q →
      skewGenL p q ∈ Submodule.span ℝ (Set.range fun k => coupling (hist k))) :
    ∃ c : ℝ, ∀ x : ι → ℝ, ∑ r, g r (x r) = c * ∑ r, x r ^ 2 + ∑ r, g r 0 :=
  coverage_quadratic _ g hg (by rintro _ ⟨k, rfl⟩; exact hcons k) hcov

end Coverage

/-! ## 3. The spine's realised couplings, and what they cannot force -/

section Spine

variable {n : Type} [Fintype n]

/-- κ's relabelling of possibility–mark pairs. -/
def relabel (σ : Equiv.Perm n) : Equiv.Perm (n × n) := σ.prodCongr σ

/-- The spine coupling τ σ = A − A⋆ in coordinates: `(τ x)_p = x(e⁻¹ p) − x(e p)`. -/
noncomputable def tauC (σ : Equiv.Perm n) : (n × n → ℝ) →L[ℝ] (n × n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x p => x ((relabel σ).symm p) - x (relabel σ p)
      map_add' := fun x y => by funext p; simp only [Pi.add_apply]; ring
      map_smul' := fun a x => by
        funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

theorem tauC_apply (σ : Equiv.Perm n) (x : n × n → ℝ) (p : n × n) :
    tauC σ x p = x ((relabel σ).symm p) - x (relabel σ p) := rfl

/-- `tauC` is exactly `SpineJoin.tau` read in coordinates. -/
theorem tau_eq_tauC (σ : Equiv.Perm n) (y : ToE.SpineJoin.E n) (p : n × n) :
    ToE.SpineJoin.tau σ y p = tauC σ (WithLp.ofLp y) p := by
  simp [ToE.SpineJoin.tau, ToE.SpineJoin.selfAction, tauC_apply, relabel,
    LinearIsometryEquiv.piLpCongrLeft_apply]

/-- An involutive registration (σ² = 1, e.g. any transposition) realises the zero coupling. -/
theorem tauC_involution (σ : Equiv.Perm n) (h : σ * σ = 1) : tauC σ = 0 := by
  have hσ : ∀ a, σ (σ a) = a := fun a => by
    have := congrArg (fun f : Equiv.Perm n => f a) h
    simpa [Equiv.Perm.mul_apply] using this
  ext x p
  have hp : (relabel σ).symm p = relabel σ p := by
    rw [Equiv.symm_apply_eq]
    obtain ⟨a, b⟩ := p
    simp [relabel, hσ]
  simp [tauC_apply, hp]

/-- On two possibilities every realised coupling is zero: every history realises only τ = 0. -/
theorem tauC_fin_two (σ : Equiv.Perm (Fin 2)) : tauC σ = 0 :=
  tauC_involution σ (by revert σ; decide)

/-- So on two possibilities every burden whatever is conserved along every history: the
realised family carries no information about the burden. -/
theorem fin_two_all_conserved (B : (Fin 2 × Fin 2 → ℝ) → ℝ) (σ : Equiv.Perm (Fin 2)) :
    FlowConserved B (tauC σ) := by
  rw [tauC_fin_two]; exact zero_conserves B

/-- The class of generators that keep the weighted burden `Σ w_p x_p² + v_p x_p`: skew,
commuting with the weight `w`, annihilating `v`. -/
structure Keeps {ι : Type} [Fintype ι] (w v : ι → ℝ) (J : (ι → ℝ) →L[ℝ] (ι → ℝ)) : Prop where
  skew : ∀ x y, ∑ p, J x p * y p = -∑ p, x p * J y p
  comm : ∀ x, J (w * x) = w * J x
  kill : J v = 0

section Keeps

variable {ι : Type} [Fintype ι] {w v : ι → ℝ}

theorem keeps_zero : Keeps w v 0 := ⟨fun x y => by simp, fun x => by simp, by simp⟩

theorem keeps_add {J K : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hJ : Keeps w v J) (hK : Keeps w v K) :
    Keeps w v (J + K) := by
  refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
  · show ∑ p, (J x + K x) p * y p = -∑ p, x p * (J y + K y) p
    simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, hJ.skew x y,
      hK.skew x y]; ring
  · show J (w * x) + K (w * x) = w * (J x + K x)
    rw [hJ.comm x, hK.comm x, mul_add]
  · simp [hJ.kill, hK.kill]

theorem keeps_smul (a : ℝ) {J : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hJ : Keeps w v J) :
    Keeps w v (a • J) := by
  refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
  · show ∑ p, (a • J x) p * y p = -∑ p, x p * (a • J y) p
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm _ a,
      hJ.skew x y]; ring
  · show a • J (w * x) = w * (a • J x)
    rw [hJ.comm x]
    funext p; simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  · simp [hJ.kill]

/-- The class is closed under the Lie bracket: it is a Lie subalgebra. -/
theorem keeps_bracket {J K : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hJ : Keeps w v J) (hK : Keeps w v K) :
    Keeps w v (J * K - K * J) := by
  refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
  · show ∑ p, (J (K x) - K (J x)) p * y p = -∑ p, x p * (J (K y) - K (J y)) p
    have a1 := hJ.skew (K x) y
    have a2 := hK.skew x (J y)
    have a3 := hK.skew (J x) y
    have a4 := hJ.skew x (K y)
    simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    linarith
  · show J (K (w * x)) - K (J (w * x)) = w * (J (K x) - K (J x))
    rw [hK.comm, hJ.comm, hJ.comm, hK.comm, mul_sub]
  · show J (K v) - K (J v) = 0
    simp [hJ.kill, hK.kill]

/-- The class is a real subspace, so it contains the span of any subfamily. -/
theorem keeps_span (S : Set ((ι → ℝ) →L[ℝ] (ι → ℝ))) (hS : ∀ J ∈ S, Keeps w v J) :
    ∀ J ∈ Submodule.span ℝ S, Keeps w v J := by
  intro J hJ
  induction hJ using Submodule.span_induction with
  | mem J h => exact hS J h
  | zero => exact keeps_zero
  | add J K _ _ hJ hK => exact keeps_add hJ hK
  | smul a J _ hJ => exact keeps_smul a hJ

/-- The weighted burden `Σ w_p x_p² + v_p x_p`. -/
def wBurden (w v : ι → ℝ) (x : ι → ℝ) : ℝ := ∑ p, (w p * x p ^ 2 + v p * x p)

/-- Its derivative. -/
noncomputable def wDeriv (w v : ι → ℝ) (x : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ p, (2 * w p * x p + v p) • ContinuousLinearMap.proj p

theorem wBurden_hasFDerivAt (x : ι → ℝ) : HasFDerivAt (wBurden w v) (wDeriv w v x) x := by
  unfold wBurden wDeriv
  refine HasFDerivAt.fun_sum (A := fun p (x : ι → ℝ) => w p * x p ^ 2 + v p * x p)
    fun p _ => ?_
  have h : HasDerivAt (fun a : ℝ => w p * a ^ 2 + v p * a) (2 * w p * x p + v p) (x p) := by
    exact (((hasDerivAt_pow (𝕜 := ℝ) 2 (x p)).const_mul (w p)).add
      ((hasDerivAt_id' (x p)).const_mul (v p))).congr_deriv (by simp; ring)
  exact h.comp_hasFDerivAt (f := fun y : ι → ℝ => y p) x (hasFDerivAt_apply p x)

theorem wDeriv_apply (x y : ι → ℝ) : wDeriv w v x y = ∑ p, (2 * w p * x p + v p) * y p := by
  simp [wDeriv]

/-- Every generator in the class conserves the weighted burden (infinitesimally). -/
theorem keeps_infinitesimal {J : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hJ : Keeps w v J) (x : ι → ℝ) :
    wDeriv w v x (J x) = 0 := by
  rw [wDeriv_apply]
  have h1 := hJ.skew x (w * x)
  rw [hJ.comm x] at h1
  have h2 := hJ.skew x v
  rw [hJ.kill] at h2
  simp only [Pi.mul_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero] at h1 h2
  have e : ∑ p, (2 * w p * x p + v p) * J x p =
      2 * ∑ p, J x p * (w p * x p) + ∑ p, J x p * v p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h1' : ∑ p, x p * (w p * J x p) = ∑ p, J x p * (w p * x p) :=
    Finset.sum_congr rfl fun p _ => by ring
  rw [e, h2]
  linarith

/-- … and so conserves it along every flow curve. -/
theorem keeps_conserved {J : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hJ : Keeps w v J) :
    FlowConserved (wBurden w v) J :=
  (flowConserved_iff _ _ wBurden_hasFDerivAt J).2 (keeps_infinitesimal hJ)

end Keeps

/-- Weights invariant under κ's relabelling. -/
def RelabelInvariant (u : n × n → ℝ) : Prop := ∀ σ : Equiv.Perm n, ∀ p, u (relabel σ p) = u p

/-- Every realised spine coupling lies in the class for relabel-invariant weights. -/
theorem tauC_keeps {w v : n × n → ℝ} (hw : RelabelInvariant w) (hv : RelabelInvariant v)
    (σ : Equiv.Perm n) : Keeps w v (tauC σ) := by
  have hinv : ∀ u : n × n → ℝ, RelabelInvariant u → ∀ p, u ((relabel σ).symm p) = u p :=
    fun u hu p => by
      have := hu σ ((relabel σ).symm p); rw [Equiv.apply_symm_apply] at this; exact this.symm
  refine ⟨fun x y => ?_, fun x => ?_, ?_⟩
  · simp only [tauC_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    have a1 : ∑ p, x ((relabel σ).symm p) * y p = ∑ p, x p * y (relabel σ p) := by
      rw [← Equiv.sum_comp (relabel σ)]; simp
    have a2 : ∑ p, x (relabel σ p) * y p = ∑ p, x p * y ((relabel σ).symm p) := by
      rw [← Equiv.sum_comp (relabel σ).symm]; simp
    rw [a1, a2]; ring
  · funext p
    rw [tauC_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, tauC_apply, hinv w hw p,
      hw σ p]; ring
  · funext p
    rw [tauC_apply, Pi.zero_apply, hinv v hv p, hv σ p, sub_self]

/-- The diagonal indicator (possibility = mark) is relabel-invariant. -/
def diagW [DecidableEq n] (p : n × n) : ℝ := if p.1 = p.2 then 1 else 0

omit [Fintype n] in
theorem diagW_invariant [DecidableEq n] : RelabelInvariant (diagW (n := n)) := fun σ p => by
  simp [diagW, relabel]

omit [Fintype n] in
theorem const_invariant (a : ℝ) : RelabelInvariant (fun _ : n × n => a) := fun _ _ => rfl

/-- Whatever registrations a history visits, and whatever is formed from the realised couplings
by span or Lie bracket, every such generator conserves every relabel-invariant weighted burden. -/
theorem spine_span_conserves {w v : n × n → ℝ} (hw : RelabelInvariant w)
    (hv : RelabelInvariant v) :
    ∀ J ∈ Submodule.span ℝ (Set.range (tauC (n := n))), FlowConserved (wBurden w v) J :=
  fun J hJ => keeps_conserved
    (keeps_span _ (by rintro _ ⟨σ, rfl⟩; exact tauC_keeps hw hv σ) J hJ)

/-- Countermodel (quadratic): the diagonal burden `Σ_i x_ii²` is conserved along every history
of the spine, yet it is not `c ‖x‖² + d` once there are two possibilities. -/
theorem diag_burden_counter [DecidableEq n] [Nontrivial n] :
    (∀ J ∈ Submodule.span ℝ (Set.range (tauC (n := n))),
      FlowConserved (wBurden diagW (fun _ => 0)) J) ∧
    ¬ ∃ c d : ℝ, ∀ x : n × n → ℝ,
      wBurden diagW (fun _ => 0) x = c * ∑ r, x r ^ 2 + d := by
  refine ⟨spine_span_conserves diagW_invariant (const_invariant 0), ?_⟩
  rintro ⟨c, d, h⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  have h0 := h (fun _ => 0)
  have h1 := h (fun r => if r = (i, i) then 1 else 0)
  have h2 := h (fun r => if r = (i, j) then 1 else 0)
  simp [wBurden, diagW, ite_pow, hij] at h0 h1 h2
  linarith

/-- Countermodel (linear): the total registration mass `Σ_p x_p` is additive and conserved along
every history of the spine, and is not `c ‖x‖² + d`. -/
theorem mass_burden_counter [Nonempty n] :
    (∀ J ∈ Submodule.span ℝ (Set.range (tauC (n := n))),
      FlowConserved (wBurden (fun _ => 0) (fun _ => 1)) J) ∧
    ¬ ∃ c d : ℝ, ∀ x : n × n → ℝ,
      wBurden (fun _ => 0) (fun _ => 1) x = c * ∑ r, x r ^ 2 + d := by
  refine ⟨spine_span_conserves (const_invariant 0) (const_invariant 1), ?_⟩
  classical
  rintro ⟨c, d, h⟩
  obtain ⟨i⟩ := ‹Nonempty n›
  have h0 := h (fun _ => 0)
  have h1 := h (fun r => if r = (i, i) then 1 else 0)
  have h2 := h (fun r => if r = (i, i) then 2 else 0)
  simp [wBurden, ite_pow] at h0 h1 h2
  linarith

/-- So the spine's realised couplings never cover: for two or more possibilities their span does
not contain every elementary `J_pq` (no history, however long, supplies coverage). -/
theorem spine_not_covering [DecidableEq n] [Nontrivial n] :
    ¬ ∀ p q : n × n, p ≠ q → skewGenL p q ∈ Submodule.span ℝ (Set.range (tauC (n := n))) := by
  intro hcov
  obtain ⟨hcons, hnot⟩ := diag_burden_counter (n := n)
  have hg : ∀ q : n × n, Differentiable ℝ (fun a : ℝ => diagW q * a ^ 2 + 0 * a) := fun q => by
    fun_prop
  obtain ⟨c, hc⟩ := coverage_quadratic (Set.range (tauC (n := n)))
    (fun q a => diagW q * a ^ 2 + 0 * a) hg
    (fun J hJ => hcons J (Submodule.subset_span hJ)) hcov
  exact hnot ⟨c, _, fun x => hc x⟩

end Spine

end ToE.TauHistory
