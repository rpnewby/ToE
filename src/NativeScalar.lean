import Mathlib
import YukawaScalar
import ScalarPotential

/-!
# The Yukawa scalar under the native symmetry (owner's question 4, L8)

`ScalarPotential` and `YukawaScalar` treated the scalar, one complex 5, with the symmetry
`S(U(3) × U(2))`. `ParticleHole` and `CompatibilityLevels` showed that the symmetry the native
structure actually supplies is smaller: the compatibility algebra on the five modes
`E, R, A, C, F` is `u(2) ⊕ u(1)³` (an arbitrary block on the support modes `E, A`, a phase only
on each of `R`, `C`, `F`), with the extra conserved charge `N_R − N_C`. This file redoes the scalar
sector with that native group.

The scalar is written as a support doublet `(φ_E, φ_A)` and three dynamical components
`(φ_R, φ_C, φ_F)` (`NScalar`). The native group `U(2) × U(1)³` acts by a unitary on the doublet and
a phase on each dynamical component (`NatElt`); its determinant-one subgroup
`S(U(2) × U(1)³)` is `NatElt.Special`. In the Yukawa section the block ordering of
`ParitySector` is used (modes 0, 1, 2 = R, C, F; 3, 4 = E, A; `DegenerateGenerator.blockToRole`).

## (a) Invariants, potential, vacuum

* `nat_transitive`: two scalars with the same four norms `‖φ_supp‖², |φ_R|², |φ_C|², |φ_F|²`
  are related by an element of `S(U(2) × U(1)³)` (explicit `SU(2)` matrices `Uof` with a
  determinant correction `diag(1, p)`, `doublet_transitive`).
  `invNat1_iff_norms`, `invNat_iff_norms`: **a function of the scalar, of any type, is
  invariant under the native group (with or without the determinant condition) iff it is a
  function of the four norms.** Four invariants instead of the two of `S(U(3) × U(2))`;
  `native_invariants_finer`: `|φ_R|²` is native-invariant and not a function of the two
  `S(U(3) × U(2))` norms. (As in `ScalarPotential`, the last step, that a polynomial of degree
  ≤ 4 in the real coordinates depending only on the norms is a polynomial of degree ≤ 2 in
  them, is the standard evenness argument and is not formalised.)
* The general renormalisable invariant potential is `V4 m L n = Σ m_k n_k + Σ L_kl n_k n_l`
  in `n = (n_s, n_R, n_C, n_F)`: four masses, a symmetric 4 × 4 quartic matrix
  (`Vsc_invariant`: every choice is native-invariant).
* (i) Doublet condensation with all three dynamical components zero.
  `V4_vac_identity`: exact expansion about `(u, 0, 0, 0)` with effective masses
  `μ_k = m_k + 2 L_k0 u` (`effMass`). `doublet_condensation` (sufficient): `m_s < 0 < L_ss`,
  `L` positive semidefinite and `μ_R, μ_C, μ_F ≥ 0` at `u* = −m_s/(2 L_ss)` make `(u*, 0, 0, 0)`
  a global minimum, the unique one when the three `μ_k > 0`. `doublet_vacuum_necessary`: a
  global minimum `(u, 0, 0, 0)`, `u > 0`, forces `μ_s = 0`, `L_ss ≥ 0` and all `μ_k ≥ 0`;
  `doublet_vacuum_value`: with `m_s < 0`, `L_ss > 0` and `u = −m_s/(2 L_ss)`. So the exact
  conditions are the `ScalarPotential` ones with one effective-mass condition per dynamical mode
  instead of one for the triplet.
* (ii) Doublet–triplet splitting. `masses_independent`: the four masses `m_s, m_R, m_C, m_F` are
  independent parameters; every value is native-admissible. `colour_invariance_forces_equal`:
  invariance under one `SU(3)` colour rotation (in `S(U(3) × U(2))`, not native) forces
  `m_R = m_C` (and `L_RR = L_CC`). Equality of the triplet masses is exactly the enlarged-symmetry
  locus, so their splitting, from each other and from `m_s`, is natural in 't Hooft's sense:
  no native relation ties them. The same freedom means that nothing native makes `R, C, F` a
  colour triplet in the scalar sector either.
* (iii) Signs. `relabel_invariant_masses_equal`: a record-level (relabelling-invariant) mass term
  on the five modes has one common mass. `nonneg_quadratic_masses`: a nonnegative mass term
  (the burden is nonnegative, `BurdenSign.count_sign`) has all masses ≥ 0.
  `nonneg_support_mass_no_doublet`: with `m_s ≥ 0` a doublet vacuum `(u, 0, 0, 0)`, `u > 0`, needs
  `m_s = L_ss = 0` (a flat direction, not condensation). `burden_forbids_doublet`: with the
  burden `α‖φ‖²`, `α > 0`, as quadratic part (`burdenMass`) no doublet vacuum exists for any
  quartic; `burden_vacuum_origin`: with a quartic nonnegative on norms the symmetric point is the
  unique vacuum. **The burden gives the opposite sign on the support modes and no split.** The
  lasting dynamics gives no sign either: it is a descent of `‖·‖²` (`LastingDynamics.burden_step`)
  whose limit is the projection onto `ker τσ` (`LastingDynamics.replay_tendsto_projection`):
  positive curvature on moved directions, zero on `ker τσ`, never negative.

## (b) Mode independence and the signs

* `Additive`, `Additive.mixed`: additivity over parts kills every mixed second difference.
* `blockAdditive_iff`: additivity over the parts {support block}, R, C, F holds iff the quartic
  matrix is diagonal (all portal couplings vanish); `join_additive_iff`: additivity under the
  join of two systems holds iff the cross couplings between them vanish. Neither touches the
  masses: the signs stay free.
* `modeAdditive_iff`: additivity over the five individual modes (the Fock reading of mode
  independence, `FockJoin`) holds iff the quartic matrix is diagonal **and** `L_ss = 0`: by `U(2)`
  invariance the support quartic is `L_ss (n_E + n_A)²`, whose cross term couples E and A.
  `modeAdditive_no_vacuum`: then a negative support mass makes the potential unbounded below
  (no vacuum at all); `modeAdditive_doublet_flat`: any doublet vacuum has `m_s = 0`.
  So strict mode independence carried to the potential **excludes** doublet condensation.
* Independence of the premises: `modelA` (block-additive, burden signs, no doublet vacuum) and
  `modelB` (right signs, `m = (−2, 1, 1, 1)`, unique vacuum `(1, 0, 0, 0)`, with an `s–R` portal
  coupling, so not additive). Neither premise implies the other.

## (c) Yukawa terms

* `untraced_forbids_yukawa`: under `U(2) × U(1)³` without the determinant condition, no term with
  a scalar is invariant (only ν^c ν^c survives); the Yukawa sector needs `S(U(2) × U(1)³)`.
* With the determinant condition the native maximal torus is the traceless diagonal torus, the
  same as that of `S(U(3) × U(2))`; the monomial selection rules (`YukawaScalar.Neutral3`) are
  identical, and `nRC_automatic`: `N_R − N_C` is part of them (no new selection rule).
  `mass_pairs_doublet`: the mass pairs still select the support (doublet) components.
* `class_counts`: under the native group each colour content is an independent coupling:
  up 3, down 3, charged lepton 1, neutrino Dirac 1; diquark `QQT` 3, `u^c e^c T` 3, leptoquark
  `Q L T̄` 3, `u^c d^c T̄` 6, `ν^c d^c T` 3. `monomial_counts`: 6, 6, 2, 2, 12 (ordered), 3, 6,
  6, 3 monomials. `colour_classes_one_orbit`: colour permutations (signed ones lie in `SU(3)`)
  act transitively on each type's classes, so under `S(U(3) × U(2))` each type is one coupling.
  The number of `SU(2)`-invariant combinations per class (one, the `ε` contraction where the
  class has two monomials) is computed, not proved.

## Verdict

(a) Under the native group the scalar is not one irreducible field but a doublet plus three
singlets with independent masses; doublet condensation with `R, C, F` at zero has the exact
conditions above; doublet–triplet splitting is natural (no relation to tune against); no native
principle fixes the signs, and the burden, the one native candidate, gives `m_s = α > 0` and so
forbids doublet condensation. (b) Partially one mechanism: additivity (joins or modes) constrains
only the quartic couplings, never the signs; at the level of individual modes it even removes the
doublet self-coupling and with it every doublet vacuum. The two premises are independent
(`modelA`, `modelB`). (c) L8 keeps the doublet selection of the mass pairs and the monomial lists,
needs the determinant-one native group, gains no selection rule from `N_R − N_C`, and loses colour
universality: G_nat allows colour-dependent couplings (3 up, 3 down, and so on) that
`S(U(3) × U(2))` forbids; nothing `S(U(3) × U(2))` allows is forbidden by `S(U(2) × U(1)³)`, which
is a subgroup of it. Physical truth is not proved.
-/

open Matrix Complex

namespace ToE.NativeScalar

/-! ## 0. Phases and the doublet -/


def IsPhase (u : ℂ) : Prop := star u * u = 1

theorem normSq_phase {u : ℂ} (h : IsPhase u) : normSq u = 1 := by
  have : ((normSq u : ℝ) : ℂ) = 1 := by rw [normSq_eq_conj_mul_self]; exact h
  exact_mod_cast this

def dn (s : Fin 2 → ℂ) : ℝ := normSq (s 0) + normSq (s 1)

theorem dn_complex (s : Fin 2 → ℂ) : ((dn s : ℝ) : ℂ) = star s ⬝ᵥ s := by
  simp [dn, dotProduct, Fin.sum_univ_two, normSq_eq_conj_mul_self]

theorem dn_unitary {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ unitaryGroup (Fin 2) ℂ)
    (s : Fin 2 → ℂ) : dn (W *ᵥ s) = dn s := by
  have h1 : Wᴴ * W = 1 := by
    have := (mem_unitaryGroup_iff' (A := W)).1 hW
    rwa [star_eq_conjTranspose] at this
  have : ((dn (W *ᵥ s) : ℝ) : ℂ) = (dn s : ℂ) := by
    rw [dn_complex, dn_complex, star_mulVec, dotProduct_mulVec, vecMul_vecMul, h1, vecMul_one]
  exact_mod_cast this

def Mof (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, -star b; b, star a]

theorem ct_mul_Mof (a b : ℂ) :
    (Mof a b)ᴴ * Mof a b = ((normSq a + normSq b : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mof, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      normSq_eq_conj_mul_self] <;> ring

theorem Mof_det (a b : ℂ) : (Mof a b).det = ((normSq a + normSq b : ℝ) : ℂ) := by
  rw [Mof, det_fin_two_of]; push_cast; rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
  simp; ring

noncomputable def rt (a b : ℂ) : ℂ := ((Real.sqrt (normSq a + normSq b) : ℝ) : ℂ)

theorem rt_sq (a b : ℂ) : rt a b * rt a b = ((normSq a + normSq b : ℝ) : ℂ) := by
  rw [rt, ← ofReal_mul, Real.mul_self_sqrt (add_nonneg (normSq_nonneg _) (normSq_nonneg _))]

theorem rt_ne (a b : ℂ) (h : 0 < normSq a + normSq b) : rt a b ≠ 0 := by
  rw [rt, ofReal_ne_zero]; exact (Real.sqrt_pos.2 h).ne'

theorem star_rt (a b : ℂ) : star (rt a b) = rt a b := by
  rw [rt]; exact conj_ofReal _

noncomputable def Uof (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (rt a b)⁻¹ • Mof a b

theorem Uof_mem (a b : ℂ) (h : 0 < normSq a + normSq b) : Uof a b ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, Uof, conjTranspose_smul, smul_mul_smul_comm,
    ct_mul_Mof, smul_smul, star_inv₀, star_rt, ← rt_sq]
  have := rt_ne a b h
  rw [show (rt a b)⁻¹ * (rt a b)⁻¹ * (rt a b * rt a b) = 1 by field_simp, one_smul]

theorem Uof_det (a b : ℂ) (h : 0 < normSq a + normSq b) : (Uof a b).det = 1 := by
  rw [Uof, det_smul, Mof_det, ← rt_sq]
  have := rt_ne a b h
  simp only [Fintype.card_fin]
  field_simp

theorem Uof_apply (a b : ℂ) (h : 0 < normSq a + normSq b) :
    Uof a b *ᵥ ![rt a b, 0] = ![a, b] := by
  have := rt_ne a b h
  ext i; fin_cases i <;> simp [Uof, Mof, mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp

theorem Uof_ct_apply (a b : ℂ) (h : 0 < normSq a + normSq b) :
    (Uof a b)ᴴ *ᵥ ![a, b] = ![rt a b, 0] := by
  have hr := rt_ne a b h
  have hs := rt_sq a b
  push_cast at hs
  rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self] at hs
  rw [Uof, conjTranspose_smul, star_inv₀, star_rt]
  ext i; fin_cases i <;> simp [Mof, mulVec, dotProduct, Fin.sum_univ_two, conjTranspose_apply]
  · field_simp; linear_combination -hs
  · ring

theorem diag_mem (p : ℂ) (hp : IsPhase p) : diagonal ![1, p] ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [one_apply]
  exact hp

theorem vec2 (v : Fin 2 → ℂ) : v = ![v 0, v 1] := by
  funext i; fin_cases i <;> rfl

/-- Doublet transitivity with prescribed determinant. -/
theorem doublet_transitive (v w : Fin 2 → ℂ) (h : dn v = dn w) (p : ℂ) (hp : IsPhase p) :
    ∃ W ∈ unitaryGroup (Fin 2) ℂ, W.det = p ∧ W *ᵥ v = w := by
  by_cases h0 : dn v = 0
  · have hv : v = 0 := by
      have h1 := normSq_nonneg (v 0); have h2 := normSq_nonneg (v 1)
      have a0 : v 0 = 0 := normSq_eq_zero.1 (by unfold dn at h0; linarith)
      have a1 : v 1 = 0 := normSq_eq_zero.1 (by unfold dn at h0; linarith)
      funext i; fin_cases i <;> simp [a0, a1]
    have hw : w = 0 := by
      rw [h] at h0
      have h1 := normSq_nonneg (w 0); have h2 := normSq_nonneg (w 1)
      have a0 : w 0 = 0 := normSq_eq_zero.1 (by unfold dn at h0; linarith)
      have a1 : w 1 = 0 := normSq_eq_zero.1 (by unfold dn at h0; linarith)
      funext i; fin_cases i <;> simp [a0, a1]
    refine ⟨diagonal ![1, p], diag_mem p hp, by simp [det_diagonal], by rw [hv, hw, mulVec_zero]⟩
  · have hpos : 0 < dn v := lt_of_le_of_ne (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) (Ne.symm h0)
    have hposw : 0 < dn w := h ▸ hpos
    have hrt : rt (v 0) (v 1) = rt (w 0) (w 1) := by unfold rt; rw [show normSq (v 0) + normSq (v 1) = dn v from rfl, h]; rfl
    refine ⟨Uof (w 0) (w 1) * diagonal ![1, p] * (Uof (v 0) (v 1))ᴴ, ?_, ?_, ?_⟩
    · refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (Uof_mem _ _ hposw) (diag_mem p hp)) ?_
      have hU := Uof_mem _ _ hpos
      rw [mem_unitaryGroup_iff] at hU
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]
      rwa [star_eq_conjTranspose] at hU
    · rw [det_mul, det_mul, det_conjTranspose, Uof_det _ _ hposw, Uof_det _ _ hpos]
      simp [det_diagonal]
    · rw [← mulVec_mulVec, ← mulVec_mulVec]
      have hct := Uof_ct_apply (v 0) (v 1) hpos
      rw [← vec2 v] at hct
      rw [hct, hrt]
      have : diagonal ![1, p] *ᵥ ![rt (w 0) (w 1), 0] = ![rt (w 0) (w 1), 0] := by
        ext i; fin_cases i <;> simp [mulVec_diagonal]
      rw [this, Uof_apply _ _ hposw, ← vec2]

theorem phase_exists {x y : ℂ} (h : normSq x = normSq y) : ∃ u, IsPhase u ∧ u * x = y := by
  by_cases hx : x = 0
  · have : normSq y = 0 := by rw [← h, hx, map_zero]
    refine ⟨1, by simp [IsPhase], ?_⟩
    rw [normSq_eq_zero.1 this, hx, mul_zero]
  · refine ⟨y / x, ?_, div_mul_cancel₀ y hx⟩
    have hn : ((normSq x : ℝ) : ℂ) ≠ 0 := by
      rw [ofReal_ne_zero]; exact (normSq_pos.2 hx).ne'
    have e : star (y / x) * (y / x) = ((normSq y : ℝ) : ℂ) / ((normSq x : ℝ) : ℂ) := by
      rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self, star_div₀]
      simp only [RCLike.star_def]
      ring
    rw [IsPhase, e, h, div_self (h ▸ hn)]

theorem phase_mul {u v : ℂ} (hu : IsPhase u) (hv : IsPhase v) : IsPhase (u * v) := by
  unfold IsPhase at *
  rw [star_mul']
  linear_combination (star v * v) * hu + hv

theorem phase_star {u : ℂ} (hu : IsPhase u) : IsPhase (star u) := by
  unfold IsPhase at *
  rw [star_star, mul_comm]; exact hu

/-! ## 1. The native scalar and its symmetry -/

/-- The scalar on the five modes under the native typing: a support doublet `(φ_E, φ_A)` and the
three dynamical components `(φ_R, φ_C, φ_F)`. -/
abbrev NScalar := (Fin 2 → ℂ) × (Fin 3 → ℂ)

/-- An element of the native group `U(2) × U(1)³`: a unitary on the support block and a phase on
each dynamical mode. -/
structure NatElt where
  W : Matrix (Fin 2) (Fin 2) ℂ
  u : Fin 3 → ℂ
  hW : W ∈ unitaryGroup (Fin 2) ℂ
  hu : ∀ k, IsPhase (u k)

/-- Its action on the scalar. -/
def NatElt.act (g : NatElt) (φ : NScalar) : NScalar := (g.W *ᵥ φ.1, fun k => g.u k * φ.2 k)

/-- Total determinant one: the element lies in `S(U(2) × U(1)³)`. -/
def NatElt.Special (g : NatElt) : Prop := g.W.det * (g.u 0 * g.u 1 * g.u 2) = 1

/-- Invariance under the whole native group `U(2) × U(1)³`. -/
def InvNat {X : Type*} (V : NScalar → X) : Prop := ∀ g : NatElt, ∀ φ, V (g.act φ) = V φ

/-- Invariance under the determinant-one subgroup `S(U(2) × U(1)³)`. -/
def InvNat1 {X : Type*} (V : NScalar → X) : Prop :=
  ∀ g : NatElt, g.Special → ∀ φ, V (g.act φ) = V φ

/-- The four native norms: `‖φ_supp‖²`, `|φ_R|²`, `|φ_C|²`, `|φ_F|²`. -/
noncomputable def norms (φ : NScalar) : Fin 4 → ℝ :=
  ![dn φ.1, normSq (φ.2 0), normSq (φ.2 1), normSq (φ.2 2)]

theorem norms_act (g : NatElt) (φ : NScalar) : norms (g.act φ) = norms φ := by
  have hp : ∀ k, normSq (g.u k * φ.2 k) = normSq (φ.2 k) := fun k => by
    rw [map_mul, normSq_phase (g.hu k), one_mul]
  funext i
  fin_cases i
  · show dn (g.W *ᵥ φ.1) = dn φ.1
    exact dn_unitary g.hW _
  all_goals simp [norms, NatElt.act, hp]

/-- **Native transitivity.** Two scalars with the same four norms are related by an element of
`S(U(2) × U(1)³)`. -/
theorem nat_transitive (φ ψ : NScalar) (h : norms φ = norms ψ) :
    ∃ g : NatElt, g.Special ∧ g.act φ = ψ := by
  have hs : dn φ.1 = dn ψ.1 := congrFun h 0
  have hk : ∀ k, normSq (φ.2 k) = normSq (ψ.2 k) := by
    intro k; fin_cases k
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 3
  choose u hu hux using fun k => phase_exists (hk k)
  have hp : IsPhase (u 0 * u 1 * u 2) := phase_mul (phase_mul (hu 0) (hu 1)) (hu 2)
  obtain ⟨W, hW, hdet, hWv⟩ := doublet_transitive φ.1 ψ.1 hs _ (phase_star hp)
  refine ⟨⟨W, u, hW, hu⟩, ?_, ?_⟩
  · show W.det * (u 0 * u 1 * u 2) = 1
    rw [hdet]; exact hp
  · show (W *ᵥ φ.1, fun k => u k * φ.2 k) = ψ
    rw [hWv]; ext k <;> simp [hux]

/-- **Invariant classification (native).** A function of the scalar, of any type, is invariant
under `S(U(2) × U(1)³)` exactly when it is a function of the four norms. -/
theorem invNat1_iff_norms {X : Type*} (V : NScalar → X) :
    InvNat1 V ↔ ∃ G : (Fin 4 → ℝ) → X, ∀ φ, V φ = G (norms φ) := by
  constructor
  · intro hV
    refine ⟨fun a => V (Classical.epsilon fun ψ : NScalar => norms ψ = a), fun φ => ?_⟩
    have hk := Classical.epsilon_spec (p := fun ψ : NScalar => norms ψ = norms φ) ⟨φ, rfl⟩
    set ψ₀ := Classical.epsilon fun ψ : NScalar => norms ψ = norms φ
    obtain ⟨g, hg, hgφ⟩ := nat_transitive ψ₀ φ hk
    show V φ = V ψ₀
    calc V φ = V (g.act ψ₀) := by rw [hgφ]
      _ = V ψ₀ := hV g hg ψ₀
  · rintro ⟨G, hG⟩ g _ φ
    rw [hG, hG, norms_act]

/-- The same classification for the whole native group `U(2) × U(1)³` (no trace condition):
at the level of the scalar's invariants the trace condition makes no difference. -/
theorem invNat_iff_norms {X : Type*} (V : NScalar → X) :
    InvNat V ↔ ∃ G : (Fin 4 → ℝ) → X, ∀ φ, V φ = G (norms φ) := by
  constructor
  · intro hV; exact (invNat1_iff_norms V).1 fun g _ => hV g
  · rintro ⟨G, hG⟩ g φ
    rw [hG, hG, norms_act]

/-- **Four norms, not two.** `|φ_R|²` is a native invariant but not a function of the two
`S(U(3) × U(2))` norms `‖φ_supp‖²` and `‖φ_dyn‖²`. -/
theorem native_invariants_finer :
    InvNat (fun φ : NScalar => normSq (φ.2 0)) ∧
      ¬ ∃ G : ℝ → ℝ → ℝ, ∀ φ : NScalar,
        normSq (φ.2 0) = G (dn φ.1) (normSq (φ.2 0) + normSq (φ.2 1) + normSq (φ.2 2)) := by
  refine ⟨(invNat_iff_norms _).2 ⟨fun a => a 1, fun φ => by simp [norms]⟩, ?_⟩
  rintro ⟨G, hG⟩
  have h1 := hG (0, ![1, 0, 0])
  have h2 := hG (0, ![0, 1, 0])
  simp at h1 h2
  rw [← h2] at h1
  norm_num at h1

/-! ## 2. The general renormalisable native potential and its vacua -/

/-- The quartic form `Σ_kl L_kl x_k x_l` in the four norms. -/
def quad (L : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ := ∑ k, ∑ l, L k l * x k * x l

/-- The general native potential in the norms `n = (n_s, n_R, n_C, n_F)` (constant dropped):
four masses `m` and a quartic matrix `L`. -/
def V4 (m : Fin 4 → ℝ) (L : Fin 4 → Fin 4 → ℝ) (n : Fin 4 → ℝ) : ℝ := ∑ k, m k * n k + quad L n

/-- The potential on the scalar. -/
noncomputable def Vsc (m : Fin 4 → ℝ) (L : Fin 4 → Fin 4 → ℝ) (φ : NScalar) : ℝ :=
  V4 m L (norms φ)

/-- Every choice of the four masses and the quartic matrix gives a native-invariant potential. -/
theorem Vsc_invariant (m : Fin 4 → ℝ) (L : Fin 4 → Fin 4 → ℝ) : InvNat (Vsc m L) :=
  (invNat_iff_norms _).2 ⟨V4 m L, fun _ => rfl⟩

/-- A symmetric quartic matrix (no loss: only `L + Lᵀ` enters). -/
def Sym (L : Fin 4 → Fin 4 → ℝ) : Prop := ∀ k l, L k l = L l k

/-- The doublet vacuum `(u, 0, 0, 0)`. -/
def vac (u : ℝ) : Fin 4 → ℝ := ![u, 0, 0, 0]

/-- The effective mass of direction `k` at the doublet vacuum: `m_k + 2 L_k0 u`. -/
def effMass (m : Fin 4 → ℝ) (L : Fin 4 → Fin 4 → ℝ) (u : ℝ) (k : Fin 4) : ℝ :=
  m k + 2 * L k 0 * u

/-- **Exact expansion about the doublet vacuum.** -/
theorem V4_vac_identity {L : Fin 4 → Fin 4 → ℝ} (hS : Sym L) (m : Fin 4 → ℝ) (u : ℝ)
    (n : Fin 4 → ℝ) :
    V4 m L n - V4 m L (vac u) =
      ∑ k, effMass m L u k * (n k - vac u k) + quad L (n - vac u) := by
  simp only [V4, quad, vac, effMass, Fin.sum_univ_four, Pi.sub_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [hS 1 0, hS 2 0, hS 3 0, hS 2 1, hS 3 1, hS 3 2]
  ring

theorem quad_single (L : Fin 4 → Fin 4 → ℝ) (k : Fin 4) (t : ℝ) :
    quad L (Pi.single k t) = L k k * t ^ 2 := by
  unfold quad
  rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
  · simp; ring
  · intro l _ hl; simp [hl]
  · simp
  · intro l _ hl; simp [hl]
  · simp

/-- Moving from the doublet vacuum by `t` along direction `k`. -/
theorem V4_dir {L : Fin 4 → Fin 4 → ℝ} (hS : Sym L) (m : Fin 4 → ℝ) (u t : ℝ) (k : Fin 4) :
    V4 m L (vac u + Pi.single k t) - V4 m L (vac u) = effMass m L u k * t + L k k * t ^ 2 := by
  rw [V4_vac_identity hS, add_sub_cancel_left, quad_single]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl; simp [hl]
  · simp

theorem vac_add_nonneg (u t : ℝ) (k : Fin 4) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    ∀ i, 0 ≤ (vac u + Pi.single k t : Fin 4 → ℝ) i := by
  intro i
  have h1 : 0 ≤ vac u i := by fin_cases i <;> simp [vac, hu]
  have h2 : 0 ≤ (Pi.single k t : Fin 4 → ℝ) i := by
    by_cases h : i = k
    · subst h; simp [ht]
    · simp [h]
  simp only [Pi.add_apply]; linarith

/-- **(a)(i) Doublet condensation, sufficient conditions.** If `m_s < 0 < L_ss`, the quartic
matrix is positive semidefinite and each dynamical effective mass `m_k + 2 L_k0 u*` at
`u* = -m_s/(2 L_ss)` is nonnegative, then `(u*, 0, 0, 0)` is a global minimum over all norms;
if the three effective masses are strictly positive it is the only one. -/
theorem doublet_condensation {m : Fin 4 → ℝ} {L : Fin 4 → Fin 4 → ℝ} (hS : Sym L)
    (hm : m 0 < 0) (hL : 0 < L 0 0) (hpsd : ∀ x, 0 ≤ quad L x)
    (heff : ∀ k, k ≠ 0 → 0 ≤ effMass m L (-m 0 / (2 * L 0 0)) k) :
    0 < -m 0 / (2 * L 0 0) ∧
    (∀ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → V4 m L (vac (-m 0 / (2 * L 0 0))) ≤ V4 m L n) ∧
    ((∀ k, k ≠ 0 → 0 < effMass m L (-m 0 / (2 * L 0 0)) k) →
      ∀ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → V4 m L n = V4 m L (vac (-m 0 / (2 * L 0 0))) →
        n = vac (-m 0 / (2 * L 0 0))) := by
  set u := -m 0 / (2 * L 0 0) with hu
  have hu0 : effMass m L u 0 = 0 := by
    simp only [effMass, hu]; field_simp; ring
  have hexp : ∀ n : Fin 4 → ℝ, V4 m L n - V4 m L (vac u) =
      effMass m L u 1 * n 1 + effMass m L u 2 * n 2 + effMass m L u 3 * n 3 +
        quad L (n - vac u) := by
    intro n
    rw [V4_vac_identity hS, Fin.sum_univ_four, hu0]
    simp [vac]
  refine ⟨div_pos (by linarith) (by linarith), fun n hn => ?_, fun hstr n hn heq => ?_⟩
  · have := hexp n
    have := hpsd (n - vac u)
    have := mul_nonneg (heff 1 (by decide)) (hn 1)
    have := mul_nonneg (heff 2 (by decide)) (hn 2)
    have := mul_nonneg (heff 3 (by decide)) (hn 3)
    linarith
  · have he := hexp n
    rw [heq, sub_self] at he
    have hq := hpsd (n - vac u)
    have a1 := mul_nonneg (hstr 1 (by decide)).le (hn 1)
    have a2 := mul_nonneg (hstr 2 (by decide)).le (hn 2)
    have a3 := mul_nonneg (hstr 3 (by decide)).le (hn 3)
    have z1 : n 1 = 0 := by
      have : effMass m L u 1 * n 1 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (hstr 1 (by decide)).ne'
    have z2 : n 2 = 0 := by
      have : effMass m L u 2 * n 2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (hstr 2 (by decide)).ne'
    have z3 : n 3 = 0 := by
      have : effMass m L u 3 * n 3 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (hstr 3 (by decide)).ne'
    have hd : n - vac u = Pi.single 0 (n 0 - u) := by
      funext i; fin_cases i <;> simp [vac, z1, z2, z3]
    have hq0 : quad L (n - vac u) = 0 := by linarith
    rw [hd, quad_single] at hq0
    have : (n 0 - u) ^ 2 = 0 := (mul_eq_zero.1 hq0).resolve_left hL.ne'
    have : n 0 = u := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this]
    funext i; fin_cases i <;> simp [vac, z1, z2, z3, this]

/-- **(a)(i) Doublet condensation, necessary conditions.** If `(u, 0, 0, 0)` with `u > 0` is a
global minimum, then it is stationary (`m_s + 2 L_ss u = 0`), `L_ss ≥ 0`, and every effective
mass `m_k + 2 L_k0 u` is nonnegative. -/
theorem doublet_vacuum_necessary {m : Fin 4 → ℝ} {L : Fin 4 → Fin 4 → ℝ} (hS : Sym L) {u : ℝ}
    (hu : 0 < u) (hmin : ∀ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → V4 m L (vac u) ≤ V4 m L n) :
    effMass m L u 0 = 0 ∧ 0 ≤ L 0 0 ∧ ∀ k, 0 ≤ effMass m L u k := by
  have up : ∀ k, ∀ t, 0 ≤ t → 0 ≤ effMass m L u k * t + L k k * t ^ 2 := by
    intro k t ht
    rw [← V4_dir hS]
    have := hmin _ (vac_add_nonneg u t k hu.le ht)
    linarith
  have hk : ∀ k, 0 ≤ effMass m L u k := by
    intro k
    by_contra hneg
    obtain ⟨t, ht, hlt⟩ := ToE.ScalarPotential.exists_neg_dir (L k k) (not_le.1 hneg)
    linarith [up k t ht.le]
  have down : ∀ t, 0 ≤ t → t ≤ u → 0 ≤ -(effMass m L u 0 * t) + L 0 0 * t ^ 2 := by
    intro t ht htu
    have e := V4_dir hS m u (-t) 0
    have hv : vac u + Pi.single 0 (-t) = vac (u - t) := by
      funext i; fin_cases i <;> simp [vac]; ring
    have := hmin (vac (u - t)) (by intro i; fin_cases i <;> simp [vac]; linarith)
    rw [hv] at e
    nlinarith
  have h0 : effMass m L u 0 = 0 := by
    by_contra hne
    have hpos : 0 < effMass m L u 0 := lt_of_le_of_ne (hk 0) (Ne.symm hne)
    set g := effMass m L u 0
    set t := min u (g / (2 * (|L 0 0| + 1))) with ht
    have htpos : 0 < t := lt_min hu (by positivity)
    have htu : t ≤ u := min_le_left _ _
    have htg : t ≤ g / (2 * (|L 0 0| + 1)) := min_le_right _ _
    have h1 := down t htpos.le htu
    have hA : L 0 0 * t ≤ |L 0 0| * t := mul_le_mul_of_nonneg_right (le_abs_self _) htpos.le
    have hB : |L 0 0| * t ≤ g / 2 := by
      have : (|L 0 0| + 1) * t ≤ g / 2 := by
        rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * (|L 0 0| + 1))] at htg
        nlinarith [abs_nonneg (L 0 0)]
      nlinarith
    nlinarith
  refine ⟨h0, ?_, hk⟩
  by_contra hneg
  have := up 0 1 zero_le_one
  rw [h0] at this
  push Not at hneg
  nlinarith

/-- With a negative support mass the doublet vacuum is where the elementary formula says. -/
theorem doublet_vacuum_value {m : Fin 4 → ℝ} {L : Fin 4 → Fin 4 → ℝ} (hS : Sym L) {u : ℝ}
    (hu : 0 < u) (hmin : ∀ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → V4 m L (vac u) ≤ V4 m L n)
    (hm : m 0 < 0) : 0 < L 0 0 ∧ u = -m 0 / (2 * L 0 0) := by
  obtain ⟨h0, hL, -⟩ := doublet_vacuum_necessary hS hu hmin
  simp only [effMass] at h0
  have hLp : 0 < L 0 0 := by
    rcases hL.lt_or_eq with h | h
    · exact h
    · rw [← h] at h0; linarith
  exact ⟨hLp, by field_simp; linarith⟩

/-! ### (a)(ii) Doublet–triplet splitting -/

/-- A colour rotation in `SU(3)` that is not in the native group: `(φ_R, φ_C, φ_F) ↦ (−φ_C, φ_R, φ_F)`. -/
def colourTurn (φ : NScalar) : NScalar := (φ.1, ![-(φ.2 1), φ.2 0, φ.2 2])

/-- **Splitting is natural.** Every mass assignment is native-invariant (`Vsc_invariant`), while
invariance under the colour rotation `colourTurn` (an element of `S(U(3) × U(2))`) forces
`m_R = m_C` and `L_RR = L_CC`. Equal triplet masses are exactly what the larger symmetry would
impose; the native symmetry imposes nothing. -/
theorem colour_invariance_forces_equal (m : Fin 4 → ℝ) (L : Fin 4 → Fin 4 → ℝ)
    (h : ∀ φ, Vsc m L (colourTurn φ) = Vsc m L φ) : m 1 = m 2 ∧ L 1 1 = L 2 2 := by
  have h1 := h (0, ![1, 0, 0])
  have h2 := h (0, ![1 + I, 0, 0])
  simp [Vsc, V4, quad, colourTurn, norms, dn, Fin.sum_univ_four, normSq_apply] at h1 h2
  constructor <;> nlinarith

/-- The four masses are independent parameters: any values, in particular all three dynamical
masses different from each other and from the support mass, are native-admissible. -/
theorem masses_independent : ∀ m : Fin 4 → ℝ, ∀ L, InvNat (Vsc m L) := Vsc_invariant

/-! ### (a)(iii) Does a native principle fix the signs? The burden as the quadratic part -/

/-- The burden quadratic `α ‖φ‖²` read in the four norms: all four masses equal `α`. -/
def burdenMass (α : ℝ) : Fin 4 → ℝ := fun _ => α

theorem burden_is_norm (α : ℝ) (φ : NScalar) :
    ∑ k, burdenMass α k * norms φ k =
      α * (normSq (φ.1 0) + normSq (φ.1 1) + normSq (φ.2 0) + normSq (φ.2 1) + normSq (φ.2 2)) := by
  simp [burdenMass, norms, dn, Fin.sum_univ_four]; ring

/-- A record-level (relabelling-invariant) mass term on the five modes has one common mass: the
burden cannot tell support modes from dynamical ones. -/
theorem relabel_invariant_masses_equal (m : Fin 5 → ℝ)
    (h : ∀ σ : Equiv.Perm (Fin 5), ∀ n : Fin 5 → ℝ, ∑ i, m i * n (σ i) = ∑ i, m i * n i) :
    ∀ i j, m i = m j := by
  intro i j
  by_cases hij : i = j
  · rw [hij]
  have := h (Equiv.swap i j) (Pi.single j 1)
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j] at this
  · simpa using this
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb
    have : Equiv.swap i j b ≠ j := by
      intro e; apply hb; rw [← Equiv.swap_apply_self i j b, e, Equiv.swap_apply_right]
    simp [this]
  · simp

/-- A mass term that is nonnegative on all norms (as a burden is, `BurdenSign.count_sign`) has
nonnegative masses. -/
theorem nonneg_quadratic_masses (m : Fin 4 → ℝ)
    (h : ∀ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → 0 ≤ ∑ k, m k * n k) : ∀ k, 0 ≤ m k := by
  intro k
  have := h (Pi.single k 1) (fun i => by by_cases hi : i = k <;> simp [hi])
  rwa [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same,
    mul_one] at this

/-- **A nonnegative support mass forbids a genuine doublet vacuum.** If `m_s ≥ 0` and
`(u, 0, 0, 0)`, `u > 0`, is a global minimum, then `m_s = 0` and `L_ss = 0`: the would-be vacuum
is only a point of a flat direction. -/
theorem nonneg_support_mass_no_doublet {m : Fin 4 → ℝ} {L : Fin 4 → Fin 4 → ℝ} (hS : Sym L)
    (hm : 0 ≤ m 0) {u : ℝ} (hu : 0 < u)
    (hmin : ∀ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → V4 m L (vac u) ≤ V4 m L n) :
    m 0 = 0 ∧ L 0 0 = 0 := by
  obtain ⟨h0, hL, -⟩ := doublet_vacuum_necessary hS hu hmin
  simp only [effMass] at h0
  constructor <;> nlinarith

/-- **The burden gives the wrong sign.** With the burden `α ‖φ‖²`, `α > 0`, as quadratic part,
no doublet vacuum `(u, 0, 0, 0)` with `u > 0` exists, whatever the quartic. -/
theorem burden_forbids_doublet {α : ℝ} (hα : 0 < α) {L : Fin 4 → Fin 4 → ℝ} (hS : Sym L)
    {u : ℝ} (hu : 0 < u) :
    ¬ ∀ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → V4 (burdenMass α) L (vac u) ≤ V4 (burdenMass α) L n := by
  intro hmin
  have := (nonneg_support_mass_no_doublet hS hα.le hu hmin).1
  simp [burdenMass] at this; linarith

/-- With the burden as quadratic part and a quartic nonnegative on norms, the symmetric point is
the unique vacuum: no condensation in any direction. -/
theorem burden_vacuum_origin {α : ℝ} (hα : 0 < α) {L : Fin 4 → Fin 4 → ℝ}
    (hq : ∀ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → 0 ≤ quad L n) (n : Fin 4 → ℝ) (hn : ∀ k, 0 ≤ n k) :
    V4 (burdenMass α) L 0 ≤ V4 (burdenMass α) L n ∧
      (V4 (burdenMass α) L n = V4 (burdenMass α) L 0 → n = 0) := by
  have h0 : V4 (burdenMass α) L 0 = 0 := by simp [V4, quad]
  have hs : V4 (burdenMass α) L n = α * (n 0 + n 1 + n 2 + n 3) + quad L n := by
    simp [V4, burdenMass, Fin.sum_univ_four]; ring
  have hqn := hq n hn
  have := hn 0; have := hn 1; have := hn 2; have := hn 3
  refine ⟨by rw [h0, hs]; positivity, fun he => ?_⟩
  rw [h0, hs] at he
  have hsum : n 0 + n 1 + n 2 + n 3 = 0 := by
    have : α * (n 0 + n 1 + n 2 + n 3) = 0 := by nlinarith
    exact (mul_eq_zero.1 this).resolve_left hα.ne'
  funext i; fin_cases i <;> simp <;> linarith

/-! ## 3. Mode independence, join additivity and the signs -/

/-- A function of `N` nonnegative quantities is additive over them: a sum of one function of each. -/
def Additive {N : ℕ} (F : (Fin N → ℝ) → ℝ) : Prop :=
  ∃ f : Fin N → ℝ → ℝ, ∀ x, (∀ i, 0 ≤ x i) → F x = ∑ i, f i (x i)

theorem single_nonneg {N : ℕ} (i : Fin N) : ∀ k, (0 : ℝ) ≤ (Pi.single i (1 : ℝ) : Fin N → ℝ) k := by
  intro k; by_cases hk : k = i <;> simp [hk]

/-- Additivity kills every mixed second difference. -/
theorem Additive.mixed {N : ℕ} {F : (Fin N → ℝ) → ℝ} (hF : Additive F) (i j : Fin N)
    (hij : i ≠ j) :
    F (Pi.single i 1 + Pi.single j 1) - F (Pi.single i 1) - F (Pi.single j 1) + F 0 = 0 := by
  obtain ⟨f, hf⟩ := hF
  rw [hf (Pi.single i 1 + Pi.single j 1) (fun k => add_nonneg (single_nonneg i k) (single_nonneg j k)), hf _ (single_nonneg i),
    hf _ (single_nonneg j), hf (0 : Fin N → ℝ) (fun _ => le_rfl), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

/-- The potential on the five individual mode norms `(n_E, n_A, n_R, n_C, n_F)`. -/
def V5 (m : Fin 4 → ℝ) (L : Fin 4 → Fin 4 → ℝ) (x : Fin 5 → ℝ) : ℝ :=
  V4 m L ![x 0 + x 1, x 2, x 3, x 4]

theorem offdiag_of {L : Fin 4 → Fin 4 → ℝ} (hS : Sym L) (h01 : L 0 1 = 0) (h02 : L 0 2 = 0)
    (h03 : L 0 3 = 0) (h12 : L 1 2 = 0) (h13 : L 1 3 = 0) (h23 : L 2 3 = 0) :
    ∀ k l, k ≠ l → L k l = 0 := by
  intro k l hkl
  fin_cases k <;> fin_cases l <;> simp_all [hS 1 0, hS 2 0, hS 3 0, hS 2 1, hS 3 1, hS 3 2]

/-- **Block additivity** (the support block one part, `R`, `C`, `F` one part each) holds exactly
when the quartic matrix is diagonal: all portal couplings between parts vanish. -/
theorem blockAdditive_iff {L : Fin 4 → Fin 4 → ℝ} (hS : Sym L) (m : Fin 4 → ℝ) :
    Additive (V4 m L) ↔ ∀ k l, k ≠ l → L k l = 0 := by
  constructor
  · intro hA
    have e : ∀ i j : Fin 4, i ≠ j → L i j = 0 := by
      intro i j hij
      have := hA.mixed i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [V4, quad, Fin.sum_univ_four, Pi.single_apply, hS 1 0, hS 2 0, hS 3 0, hS 2 1,
          hS 3 1, hS 3 2] <;> linarith
    exact e
  · intro h
    refine ⟨fun k t => m k * t + L k k * t ^ 2, fun x _ => ?_⟩
    simp [V4, quad, Fin.sum_univ_four, h 0 1, h 0 2, h 0 3, h 1 0, h 1 2, h 1 3, h 2 0, h 2 1,
      h 2 3, h 3 0, h 3 1, h 3 2]
    ring

/-- **Mode additivity** (every one of the five modes a part, as in the Fock carrier) holds
exactly when the quartic matrix is diagonal **and** the doublet self-coupling `L_ss` vanishes:
`U(2)` invariance makes the support quartic `L_ss (n_E + n_A)²`, whose cross term `2 L_ss n_E n_A`
couples the two support modes. -/
theorem modeAdditive_iff {L : Fin 4 → Fin 4 → ℝ} (hS : Sym L) (m : Fin 4 → ℝ) :
    Additive (V5 m L) ↔ L 0 0 = 0 ∧ ∀ k l, k ≠ l → L k l = 0 := by
  constructor
  · intro hA
    have hEA := hA.mixed 0 1 (by decide)
    have hER := hA.mixed 0 2 (by decide)
    have hEC := hA.mixed 0 3 (by decide)
    have hEF := hA.mixed 0 4 (by decide)
    have hRC := hA.mixed 2 3 (by decide)
    have hRF := hA.mixed 2 4 (by decide)
    have hCF := hA.mixed 3 4 (by decide)
    simp [V5, V4, quad, Fin.sum_univ_four, hS 1 0, hS 2 0, hS 3 0, hS 2 1,
      hS 3 1, hS 3 2] at hEA hER hEC hEF hRC hRF hCF
    refine ⟨by linarith, offdiag_of hS (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)⟩
  · rintro ⟨h0, h⟩
    refine ⟨![fun t => m 0 * t, fun t => m 0 * t, fun t => m 1 * t + L 1 1 * t ^ 2,
      fun t => m 2 * t + L 2 2 * t ^ 2, fun t => m 3 * t + L 3 3 * t ^ 2], fun x _ => ?_⟩
    simp [V5, V4, quad, Fin.sum_univ_four, Fin.sum_univ_five, h0, h 0 1, h 0 2, h 0 3, h 1 0,
      h 1 2, h 1 3, h 2 0, h 2 1, h 2 3, h 3 0, h 3 1, h 3 2]
    ring

/-- **Mode independence excludes doublet condensation.** If the potential is additive over the
five modes and the support mass is negative, the potential is unbounded below: there is no
vacuum at all. -/
theorem modeAdditive_no_vacuum {m : Fin 4 → ℝ} {L : Fin 4 → Fin 4 → ℝ} (hS : Sym L)
    (hA : Additive (V5 m L)) (hm : m 0 < 0) (n₀ : Fin 4 → ℝ) :
    ∃ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) ∧ V4 m L n < V4 m L n₀ := by
  obtain ⟨h0, -⟩ := (modeAdditive_iff hS m).1 hA
  set t := (|V4 m L n₀| + 1) / (-m 0) with ht
  have htp : 0 < t := div_pos (by positivity) (by linarith)
  refine ⟨vac t, fun k => by fin_cases k <;> simp [vac, htp.le], ?_⟩
  have hv : V4 m L (vac t) = m 0 * t := by
    simp [V4, quad, vac, Fin.sum_univ_four, h0]
  rw [hv, ht, mul_div_assoc', div_lt_iff₀ (by linarith)]
  nlinarith [neg_abs_le (V4 m L n₀)]

/-- And with mode additivity any doublet vacuum is flat: `m_s = 0`. -/
theorem modeAdditive_doublet_flat {m : Fin 4 → ℝ} {L : Fin 4 → Fin 4 → ℝ} (hS : Sym L)
    (hA : Additive (V5 m L)) {u : ℝ} (hu : 0 < u)
    (hmin : ∀ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → V4 m L (vac u) ≤ V4 m L n) : m 0 = 0 := by
  obtain ⟨h0, -⟩ := (modeAdditive_iff hS m).1 hA
  have := (doublet_vacuum_necessary hS hu hmin).1
  simpa [effMass, h0] using this

/-- **Join additivity of two systems** forces the cross couplings between them to vanish, and
nothing else. -/
theorem join_additive_iff (V V' : (Fin 4 → ℝ) → ℝ) (K : Fin 4 → Fin 4 → ℝ) :
    (∃ f g : (Fin 4 → ℝ) → ℝ, ∀ n n' : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → (∀ k, 0 ≤ n' k) →
        V n + V' n' + ∑ k, ∑ l, K k l * n k * n' l = f n + g n') ↔ K = 0 := by
  constructor
  · rintro ⟨f, g, hfg⟩
    funext k l
    have e1 := hfg (Pi.single k 1) (Pi.single l 1) (single_nonneg k) (single_nonneg l)
    have e2 := hfg (Pi.single k 1) 0 (single_nonneg k) (fun _ => le_rfl)
    have e3 := hfg 0 (Pi.single l 1) (fun _ => le_rfl) (single_nonneg l)
    have e4 := hfg 0 0 (fun _ => le_rfl) (fun _ => le_rfl)
    have hc : ∑ a, ∑ b, K a b * (Pi.single k (1 : ℝ) : Fin 4 → ℝ) a *
        (Pi.single l (1 : ℝ) : Fin 4 → ℝ) b = K k l := by
      rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
      · simp
      · intro b _ hb; simp [hb]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at e2 e3 e4
    rw [hc] at e1
    simp only [Pi.zero_apply]
    linarith
  · rintro rfl
    exact ⟨V, V', fun n n' _ _ => by simp⟩

/-! ### Two explicit models: the premises are independent -/

/-- Model A: block-independent (diagonal quartic), burden-sign masses. -/
def mA : Fin 4 → ℝ := burdenMass 1
def LA : Fin 4 → Fin 4 → ℝ := fun k l => if k = l then 1 else 0

theorem LA_sym : Sym LA := fun k l => by unfold LA; by_cases h : k = l <;> simp [h, eq_comm]

/-- Model A is additive over the parts and has no doublet vacuum: independence with the wrong
sign. -/
theorem modelA : Additive (V4 mA LA) ∧ ∀ u : ℝ, 0 < u →
    ¬ ∀ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → V4 mA LA (vac u) ≤ V4 mA LA n :=
  ⟨(blockAdditive_iff LA_sym mA).2 fun k l h => by simp [LA, h],
    fun _ hu => burden_forbids_doublet one_pos LA_sym hu⟩

/-- Model B: the right signs, a portal coupling between the doublet and `R`. -/
def mB : Fin 4 → ℝ := ![-2, 1, 1, 1]
noncomputable def LB : Fin 4 → Fin 4 → ℝ := ![![1, 1/2, 0, 0], ![1/2, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem LB_sym : Sym LB := by intro k l; fin_cases k <;> fin_cases l <;> rfl

theorem LB_psd (x : Fin 4 → ℝ) : 0 ≤ quad LB x := by
  simp [quad, LB, Fin.sum_univ_four]
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
    sq_nonneg (x 3)]

/-- Model B condenses in the doublet with every dynamical component zero (the unique vacuum is
`(1, 0, 0, 0)`), yet it is not additive over the parts: the right signs with dependence. -/
theorem modelB : (∀ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → V4 mB LB (vac 1) ≤ V4 mB LB n) ∧
    (∀ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → V4 mB LB n = V4 mB LB (vac 1) → n = vac 1) ∧
    ¬ Additive (V4 mB LB) := by
  have hm : mB 0 < 0 := by simp [mB]
  have hL : 0 < LB 0 0 := by simp [LB]
  have hu : -mB 0 / (2 * LB 0 0) = 1 := by simp [mB, LB]
  have heff : ∀ k, k ≠ 0 → 0 < effMass mB LB (-mB 0 / (2 * LB 0 0)) k := by
    rw [hu]; intro k hk; fin_cases k <;> simp_all [effMass, mB, LB]
  obtain ⟨-, hmin, huniq⟩ := doublet_condensation LB_sym hm hL LB_psd fun k hk => (heff k hk).le
  rw [hu] at hmin huniq
  refine ⟨hmin, huniq fun k hk => by have := heff k hk; rwa [hu] at this, fun hA => ?_⟩
  have := (blockAdditive_iff LB_sym mB).1 hA 0 1 (by decide)
  simp [LB] at this

/-! ## 4. Yukawa couplings on the 16 family states under the native group

Block ordering of `ParitySector` / `YukawaScalar`: modes 0, 1, 2 are R, C, F (dynamical) and
modes 3, 4 are E, A (support), via `DegenerateGenerator.blockToRole`. -/

section Yukawa

open ToE.ParitySector ToE.YukawaScalar

/-- Neutrality under the whole diagonal torus including the overall phase (the native group
`U(2) × U(1)³` without a trace condition). -/
def FullNeutral (n : Fin 5 → ℤ) : Prop := ∀ θ : Fin 5 → ℝ, ∑ i, θ i * (n i : ℝ) = 0

theorem fullNeutral_iff (n : Fin 5 → ℤ) : FullNeutral n ↔ n = 0 := by
  constructor
  · intro h; funext i
    have := h (Pi.single i 1)
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)] at this
    simpa using this
  · rintro rfl θ; simp

theorem weight_eq_zero_iff : ∀ S T H : State, weight S T H = 0 ↔ S = ∅ ∧ T = ∅ ∧ H = ∅ := by
  decide +kernel

/-- **The trace condition matters for Yukawas.** Under the untraced native group no term with a
scalar survives: the only invariant trilinear monomial is the empty one (ν^c ν^c with no
scalar). Yukawa couplings need the determinant-one group `S(U(2) × U(1)³)`. -/
theorem untraced_forbids_yukawa (S T H : State) :
    FullNeutral (weight S T H) ↔ S = ∅ ∧ T = ∅ ∧ H = ∅ := by
  rw [fullNeutral_iff, weight_eq_zero_iff]

/-- The extra native charge `N_R − N_C` is a traceless diagonal generator, so it is already part
of the torus condition: every torus-neutral term conserves it. It adds no selection rule. -/
theorem nRC_automatic (S T H : State) (h : Neutral3 S T H) : weight S T H 0 - weight S T H 1 = 0 := by
  rw [h 1]; ring

/-- The colour content of a coupling type: the ordered pairs `(S ∩ colour, T ∩ colour)` of the
torus-neutral couplings `S T H` with `P S T`. Under the native group, whose colour part is three
independent phases, each colour content is an independent coupling. -/
def classes (P : State → State → Prop) [DecidableRel P] : Finset (State × State) :=
  ((Finset.univ ×ˢ Finset.univ).filter
    fun p : State × State => P p.1 p.2 ∧ ∃ H : State, Neutral3 p.1 p.2 H).image
      fun p => (p.1 ∩ colour, p.2 ∩ colour)

/-- The same for a symmetric type (two fields of the same kind): unordered colour contents. -/
def classesU (P : State → State → Prop) [DecidableRel P] : Finset (Finset State) :=
  ((Finset.univ ×ˢ Finset.univ).filter
    fun p : State × State => P p.1 p.2 ∧ ∃ H : State, Neutral3 p.1 p.2 H).image
      fun p => ({p.1 ∩ colour, p.2 ∩ colour} : Finset State)

/-- The torus-neutral monomials of a type. -/
def monos (P : State → State → Prop) [DecidableRel P] : Finset (State × State × State) :=
  (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter
    fun p : State × State × State => P p.1 p.2.1 ∧ Neutral3 p.1 p.2.1 p.2.2

/-- **Native colour classes of the nine coupling types.** Mass terms: up `Q u^c h` 3, down
`Q d^c h̄` 3, charged lepton `e^c L h̄` 1, neutrino Dirac `ν^c L h` 1. Colour-triplet terms:
diquark `Q Q T` 3, `u^c e^c T` 3, leptoquark `Q L T̄` 3, `u^c d^c T̄` 6, `ν^c d^c T` 3. -/
theorem class_counts :
    (classes fun S T => isQ S ∧ isU T).card = 3 ∧
    (classes fun S T => isQ S ∧ isD T).card = 3 ∧
    (classes fun S T => isE S ∧ isL T).card = 1 ∧
    (classes fun S T => S = ∅ ∧ isL T).card = 1 ∧
    (classesU fun S T => isQ S ∧ isQ T).card = 3 ∧
    (classes fun S T => isU S ∧ isE T).card = 3 ∧
    (classes fun S T => isQ S ∧ isL T).card = 3 ∧
    (classes fun S T => isU S ∧ isD T).card = 6 ∧
    (classes fun S T => S = ∅ ∧ isD T).card = 3 := by
  decide +kernel

/-- Monomial counts (ordered `S, T`): the same lists under both groups, since both have the same
maximal torus (the traceless diagonal one). -/
theorem monomial_counts :
    (monos fun S T => isQ S ∧ isU T).card = 6 ∧
    (monos fun S T => isQ S ∧ isD T).card = 6 ∧
    (monos fun S T => isE S ∧ isL T).card = 2 ∧
    (monos fun S T => S = ∅ ∧ isL T).card = 2 ∧
    (monos fun S T => isQ S ∧ isQ T).card = 12 ∧
    (monos fun S T => isU S ∧ isE T).card = 3 ∧
    (monos fun S T => isQ S ∧ isL T).card = 6 ∧
    (monos fun S T => isU S ∧ isD T).card = 6 ∧
    (monos fun S T => S = ∅ ∧ isD T).card = 3 := by
  decide +kernel

/-- The six permutations of the colour modes (fixing the support modes). -/
def colourPerms : List (Fin 5 → Fin 5) :=
  [![0, 1, 2, 3, 4], ![1, 0, 2, 3, 4], ![0, 2, 1, 3, 4], ![2, 1, 0, 3, 4], ![1, 2, 0, 3, 4],
    ![2, 0, 1, 3, 4]]

/-- A set of colour classes is one orbit of the colour permutations. -/
def OneOrbit (C : Finset (State × State)) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, c' ∈ colourPerms.map fun σ => (c.1.image σ, c.2.image σ)

instance (C : Finset (State × State)) : Decidable (OneOrbit C) := by
  unfold OneOrbit; infer_instance

/-- Colour permutations act transitively on the colour classes of each type. Signed permutation
matrices of the colour block lie in `SU(3) ⊂ S(U(3) × U(2))` (not in the native group), so under
`S(U(3) × U(2))` all classes of one type are tied to a single coupling. -/
theorem colour_classes_one_orbit :
    OneOrbit (classes fun S T => isQ S ∧ isU T) ∧ OneOrbit (classes fun S T => isQ S ∧ isD T) ∧
    OneOrbit (classes fun S T => isU S ∧ isE T) ∧ OneOrbit (classes fun S T => isQ S ∧ isL T) ∧
    OneOrbit (classes fun S T => isU S ∧ isD T) ∧ OneOrbit (classes fun S T => S = ∅ ∧ isD T) ∧
    OneOrbit (classes fun S T => isQ S ∧ isQ T) := by
  decide +kernel

/-- The mass pairs still select the doublet (`YukawaScalar`, unchanged: it uses only the torus). -/
theorem mass_pairs_doublet :
    (∀ S T H : State, isQ S → isU T → Neutral3 S T H → H.card = 1 ∧ H ⊆ weak) ∧
    (∀ S T H : State, isQ S → isD T → Neutral3 S T H → H.card = 4 ∧ Hᶜ ⊆ weak) ∧
    (∀ S T H : State, isE S → isL T → Neutral3 S T H → H.card = 4 ∧ Hᶜ ⊆ weak) :=
  ⟨fun S T H a b c => ⟨(up_mass_doublet S T H a b c).1, (up_mass_doublet S T H a b c).2.1⟩,
   fun S T H a b c => ⟨(down_mass_doublet S T H a b c).1, (down_mass_doublet S T H a b c).2.1⟩,
   fun S T H a b c => ⟨(lepton_mass_doublet S T H a b c).1, (lepton_mass_doublet S T H a b c).2.1⟩⟩

end Yukawa


end ToE.NativeScalar
