import Mathlib

/-!
# The admissible scalar potential and when the scalar condenses

The Yukawa scalar is one complex 5, split as a colour (dynamical) triplet `h_d` and a support
(weak) doublet `h_s`. The admissible symmetry is `S(U(3) × U(2))`: block-diagonal unitaries of
total determinant one. Here the blocks are any two finite-dimensional complex inner product
spaces of dimension at least two (the case of interest is `ℂ³ ⊕ ℂ²`).

What is proved:

* **Invariants.** The special unitary group of a complex space of dimension at least two moves
  any vector to any other vector of the same length (`exists_special_unitary_map`, built from
  complex Householder reflections with a determinant correction). Hence an arbitrary function of
  the scalar — of any type, no continuity or polynomial assumption — is invariant under
  `S(U(3) × U(2))` exactly when it is a function of `|h_d|²` and `|h_s|²` alone
  (`invariant_iff_norms`, `five_invariant_iff_norms`). In particular the general invariant
  quartic is `a|h_d|² + b|h_s|² + c|h_d|⁴ + d|h_s|⁴ + e|h_d|²|h_s|²` plus a constant. (The last
  step — that a degree ≤ 4 polynomial in the real coordinates which depends only on the two
  norms is of this form — is the standard evenness argument and is not formalised here.)
* **Condensation.** For that quartic, with `t = |h_d|²` and `u = |h_s|²`:
  (a) if `a, b ≥ 0` and the quartic part is nonnegative, `h = 0` is a global minimum, and
  conversely `h = 0` is a minimum only if `a, b ≥ 0` (`no_condensation`, `origin_min_iff`);
  (b) if `b < 0 < d`, `e² ≤ 4cd` and the *effective* triplet mass `a + e u*` is nonnegative,
  where `u* = -b/(2d) > 0`, then the global minimum is `h_d = 0`, `|h_s|² = u*`: the doublet
  condenses and colour is unbroken; it is the only kind of minimum when `a + e u* > 0`
  (`doublet_condensation`, `h_doublet_condensation`); conversely a doublet vacuum needs
  `a + e u* ≥ 0` (`doublet_needs_eff_mass`);
  (c) if `a < 0`, the symmetric point is unstable, and with `b, d ≥ 0` every vacuum breaks
  colour (`triplet_condensation`, `h_triplet_condensation`).
* **Verdict.** The form of the potential, the condensation criterion and the fact that a
  colour-invariant vacuum is a pure doublet vacuum are derived. Whether condensation happens is
  not: it is reduced to sign premises on two parameters, `b < 0` (doublet mass negative) and
  `a + e u* ≥ 0` (effective triplet mass nonnegative; `a ≥ 0, e ≥ 0` is a sufficient special
  case). Doublet–triplet splitting appears as this sign split. Nothing in the native burden
  (`BurdenSign`: burden quadratic with positive coefficient) fixes the sign of `a` or `b`; a
  burden-inherited positive dynamical mass would be an additional identification premise.
-/

namespace ToE.ScalarPotential

open Module Submodule

section Transitivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- The complex determinant of a unitary map. -/
noncomputable def udet (U : E ≃ₗᵢ[ℂ] E) : ℂ := LinearMap.det U.toLinearMap

theorem udet_trans (U V : E ≃ₗᵢ[ℂ] E) : udet (U.trans V) = udet V * udet U := by
  unfold udet
  rw [← LinearMap.det_comp]
  rfl

theorem udet_refl : udet (LinearIsometryEquiv.refl ℂ E) = 1 := by
  unfold udet
  exact LinearMap.det_id

theorem householder_apply {v w : E} (hn : ‖v‖ = ‖w‖) (hr : ⟪v, w⟫ = ⟪w, v⟫) :
    reflection (ℂ ∙ (v - w))ᗮ v = w := by
  set R := reflection (ℂ ∙ (v - w))ᗮ
  have h₁ : R (v - w) = -(v - w) := reflection_orthogonalComplement_singleton_eq_neg (v - w)
  have h₂ : R (v + w) = v + w := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_left, inner_add_right,
      inner_add_right, hr, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w, hn]
    ring
  calc R v = R ((2⁻¹ : ℂ) • ((v + w) + (v - w))) := by congr 1; module
    _ = (2⁻¹ : ℂ) • (R (v + w) + R (v - w)) := by rw [map_smul, map_add]
    _ = w := by rw [h₁, h₂]; module

variable [FiniteDimensional ℂ E]

theorem udet_reflection_sq (u : E) : udet (reflection (ℂ ∙ u)ᗮ) ^ 2 = 1 := by
  unfold udet
  rw [det_reflection, ← pow_mul, mul_comm, pow_mul]
  simp

theorem udet_reflection_ne (u : E) (hu : u ≠ 0) : udet (reflection (ℂ ∙ u)ᗮ) = -1 := by
  unfold udet
  rw [det_reflection, orthogonal_orthogonal, finrank_span_singleton hu, pow_one]

theorem exists_orth (hE : 2 ≤ finrank ℂ E) (x : E) : ∃ e : E, e ≠ 0 ∧ ⟪x, e⟫ = 0 := by
  have hle : finrank ℂ (ℂ ∙ x) ≤ 1 := by
    by_cases hx : x = 0
    · rw [hx, (Submodule.span_singleton_eq_bot).mpr rfl, finrank_bot]; omega
    · rw [finrank_span_singleton hx]
  have hsum := finrank_add_finrank_orthogonal (ℂ ∙ x)
  have hne : (ℂ ∙ x)ᗮ ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hsum
    omega
  obtain ⟨e, he, he0⟩ := exists_mem_ne_zero_of_ne_bot hne
  exact ⟨e, he0, mem_orthogonal_singleton_iff_inner_right.mp he⟩

theorem exists_real_orth (hE : 2 ≤ finrank ℂ E) (v w : E) :
    ∃ f : E, f ≠ 0 ∧ ⟪v, f⟫ = 0 ∧ ⟪w, f⟫ = ⟪f, w⟫ := by
  obtain ⟨e, he, hve⟩ := exists_orth hE v
  by_cases hz : ⟪e, w⟫ = 0
  · refine ⟨e, he, hve, ?_⟩
    rw [hz, inner_eq_zero_symm.mp hz]
  · refine ⟨⟪e, w⟫ • e, smul_ne_zero hz he, ?_, ?_⟩
    · rw [inner_smul_right, hve, mul_zero]
    · rw [inner_smul_right, inner_smul_left, ← inner_conj_symm e w]
      simp [mul_comm]

/-- The special unitary group of a complex inner product space of dimension at least two acts
transitively on each sphere. -/
theorem exists_special_unitary_map (hE : 2 ≤ finrank ℂ E) {v w : E} (h : ‖v‖ = ‖w‖) :
    ∃ U : E ≃ₗᵢ[ℂ] E, U v = w ∧ udet U = 1 := by
  obtain ⟨f, hf, hvf, hwf⟩ := exists_real_orth hE v w
  have hfn : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  set m : E := ((‖v‖ / ‖f‖ : ℝ) : ℂ) • f with hm
  have hmn : ‖v‖ = ‖m‖ := by
    rw [hm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), div_mul_cancel₀ _ hfn]
  have hvm : ⟪v, m⟫ = ⟪m, v⟫ := by
    rw [hm, inner_smul_right, inner_smul_left, hvf, inner_eq_zero_symm.mp hvf]; simp
  have hmw : ⟪m, w⟫ = ⟪w, m⟫ := by
    rw [hm, inner_smul_right, inner_smul_left, hwf]; simp
  set U₀ := (reflection (ℂ ∙ (v - m))ᗮ).trans (reflection (ℂ ∙ (m - w))ᗮ) with hU₀
  have hU₀v : U₀ v = w := by
    rw [hU₀, LinearIsometryEquiv.trans_apply, householder_apply hmn hvm,
      householder_apply (hmn.symm.trans h) hmw]
  have hsq : udet U₀ * udet U₀ = 1 := by
    rw [hU₀, udet_trans]
    have h1 := udet_reflection_sq (v - m)
    have h2 := udet_reflection_sq (m - w)
    linear_combination (udet (reflection (ℂ ∙ (m - w))ᗮ)) ^ 2 * h1 + h2
  rcases mul_self_eq_one_iff.mp hsq with h1 | h1
  · exact ⟨U₀, hU₀v, h1⟩
  · obtain ⟨g, hg, hwg⟩ := exists_orth hE w
    refine ⟨U₀.trans (reflection (ℂ ∙ g)ᗮ), ?_, ?_⟩
    · rw [LinearIsometryEquiv.trans_apply, hU₀v]
      apply reflection_mem_subspace_eq_self
      exact mem_orthogonal_singleton_iff_inner_right.mpr (inner_eq_zero_symm.mp hwg)
    · rw [udet_trans, udet_reflection_ne g hg, h1]; norm_num

end Transitivity

section Invariants

variable {E₃ E₂ : Type*} [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃] [FiniteDimensional ℂ E₃]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]

/-- An admissible transformation: a block-diagonal unitary with total determinant one. -/
def Admissible (U : E₃ ≃ₗᵢ[ℂ] E₃) (W : E₂ ≃ₗᵢ[ℂ] E₂) : Prop := udet U * udet W = 1

/-- The block action on the scalar `h = (h_d, h_s)`. -/
def act (U : E₃ ≃ₗᵢ[ℂ] E₃) (W : E₂ ≃ₗᵢ[ℂ] E₂) (h : E₃ × E₂) : E₃ × E₂ := (U h.1, W h.2)

/-- A function on the scalar is admissibly invariant. -/
def Invariant {X : Type*} (V : E₃ × E₂ → X) : Prop :=
  ∀ U W, Admissible U W → ∀ h, V (act U W h) = V h

theorem invariant_eq_of_norms (h₃ : 2 ≤ finrank ℂ E₃) (h₂ : 2 ≤ finrank ℂ E₂) {X : Type*}
    {V : E₃ × E₂ → X} (hV : Invariant V) {h k : E₃ × E₂} (hd : ‖h.1‖ = ‖k.1‖)
    (hs : ‖h.2‖ = ‖k.2‖) : V h = V k := by
  obtain ⟨U, hU, hUd⟩ := exists_special_unitary_map h₃ hd
  obtain ⟨W, hW, hWd⟩ := exists_special_unitary_map h₂ hs
  have e1 := hV U (LinearIsometryEquiv.refl ℂ E₂) (by simp [Admissible, hUd, udet_refl]) h
  have e2 := hV (LinearIsometryEquiv.refl ℂ E₃) W (by simp [Admissible, hWd, udet_refl])
    (k.1, h.2)
  simp only [act, hU, hW] at e1 e2
  exact e1.symm.trans e2.symm

/-- **Invariant classification.** A function of the scalar is invariant under the admissible
group `S(U(3) × U(2))` exactly when it depends only on `|h_d|²` and `|h_s|²`. -/
theorem invariant_iff_norms (h₃ : 2 ≤ finrank ℂ E₃) (h₂ : 2 ≤ finrank ℂ E₂) {X : Type*}
    (V : E₃ × E₂ → X) :
    Invariant V ↔ ∃ g : ℝ → ℝ → X, ∀ h, V h = g (‖h.1‖ ^ 2) (‖h.2‖ ^ 2) := by
  constructor
  · intro hV
    refine ⟨fun t u => V (Classical.epsilon fun k : E₃ × E₂ => ‖k.1‖ ^ 2 = t ∧ ‖k.2‖ ^ 2 = u),
      fun h => ?_⟩
    have hk := Classical.epsilon_spec (p := fun k : E₃ × E₂ =>
      ‖k.1‖ ^ 2 = ‖h.1‖ ^ 2 ∧ ‖k.2‖ ^ 2 = ‖h.2‖ ^ 2) ⟨h, rfl, rfl⟩
    apply invariant_eq_of_norms h₃ h₂ hV
    · exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hk.1).symm
    · exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hk.2).symm
  · rintro ⟨g, hg⟩ U W _ h
    simp [hg, act]

end Invariants

section Condensation

/-- The general admissible renormalisable potential in `t = |h_d|²`, `u = |h_s|²`
(constant dropped). -/
def Vq (a b c d e t u : ℝ) : ℝ := a * t + b * u + c * t ^ 2 + d * u ^ 2 + e * t * u

/-- A negative linear coefficient always wins near zero. -/
theorem exists_neg_dir {a : ℝ} (c : ℝ) (ha : a < 0) : ∃ t : ℝ, 0 < t ∧ a * t + c * t ^ 2 < 0 := by
  set s := |c| + 1 with hs
  have hs0 : 0 < s := by positivity
  refine ⟨-a / (2 * s), by apply div_pos <;> linarith, ?_⟩
  set t := -a / (2 * s) with ht
  have htp : 0 < t := by apply div_pos <;> linarith
  have hst : s * t = -a / 2 := by rw [ht]; field_simp
  have hcs : c * t ^ 2 ≤ s * t ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
    have := le_abs_self c; linarith
  nlinarith

/-- (a) Positive mass parameters and a nonnegative quartic: `h = 0` is a global minimum. -/
theorem no_condensation {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → 0 ≤ c * t ^ 2 + d * u ^ 2 + e * t * u)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) : Vq a b c d e 0 0 ≤ Vq a b c d e t u := by
  have := hq t u ht hu
  simp only [Vq]
  nlinarith [mul_nonneg ha ht, mul_nonneg hb hu]

/-- Conversely, `h = 0` is a global minimum only if both mass parameters are nonnegative. -/
theorem origin_min_iff {a b c d e : ℝ}
    (hq : ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → 0 ≤ c * t ^ 2 + d * u ^ 2 + e * t * u) :
    (∀ t u : ℝ, 0 ≤ t → 0 ≤ u → Vq a b c d e 0 0 ≤ Vq a b c d e t u) ↔ 0 ≤ a ∧ 0 ≤ b := by
  constructor
  · intro hmin
    constructor
    · by_contra ha
      obtain ⟨t, ht, hneg⟩ := exists_neg_dir c (not_le.mp ha)
      have := hmin t 0 ht.le le_rfl
      simp only [Vq] at this; nlinarith
    · by_contra hb
      obtain ⟨u, hu, hneg⟩ := exists_neg_dir d (not_le.mp hb)
      have := hmin 0 u le_rfl hu.le
      simp only [Vq] at this; nlinarith
  · rintro ⟨ha, hb⟩ t u ht hu
    exact no_condensation ha hb hq ht hu

/-- The key identity behind the doublet vacuum. -/
theorem doublet_identity (a b c d e t u : ℝ) (hd : d ≠ 0) :
    4 * d * (Vq a b c d e t u - Vq a b c d e 0 (-b / (2 * d))) =
      4 * d * t * (a + e * (-b / (2 * d))) + t ^ 2 * (4 * c * d - e ^ 2)
        + (2 * d * u + b + e * t) ^ 2 := by
  simp only [Vq]; field_simp; ring

/-- (b) **Doublet condensation.** If `b < 0 < d`, the effective triplet mass `a + e u*` is
nonnegative and `e² ≤ 4cd`, the global minimum sits at `t = 0`, `u = u* = -b/(2d) > 0`. If the
effective triplet mass is strictly positive, this is the only minimum. -/
theorem doublet_condensation {a b c d e : ℝ} (hb : b < 0) (hd : 0 < d)
    (heff : 0 ≤ a + e * (-b / (2 * d))) (hce : e ^ 2 ≤ 4 * c * d) :
    0 < -b / (2 * d) ∧
    (∀ t u : ℝ, 0 ≤ t → Vq a b c d e 0 (-b / (2 * d)) ≤ Vq a b c d e t u) ∧
    (0 < a + e * (-b / (2 * d)) → ∀ t u : ℝ, 0 ≤ t →
      Vq a b c d e t u = Vq a b c d e 0 (-b / (2 * d)) → t = 0 ∧ u = -b / (2 * d)) := by
  refine ⟨div_pos (by linarith) (by linarith), fun t u ht => ?_, fun hpos t u ht heq => ?_⟩
  · have hid := doublet_identity a b c d e t u hd.ne'
    have h1 : 0 ≤ 4 * d * t * (a + e * (-b / (2 * d))) := by positivity
    have h2 : 0 ≤ t ^ 2 * (4 * c * d - e ^ 2) := mul_nonneg (sq_nonneg t) (by linarith)
    have h3 := sq_nonneg (2 * d * u + b + e * t)
    have : 0 ≤ 4 * d * (Vq a b c d e t u - Vq a b c d e 0 (-b / (2 * d))) := by linarith
    have := (mul_nonneg_iff_of_pos_left (by linarith : (0:ℝ) < 4 * d)).mp this
    linarith
  · have hid := doublet_identity a b c d e t u hd.ne'
    rw [heq, sub_self, mul_zero] at hid
    have h1 : 0 ≤ 4 * d * t * (a + e * (-b / (2 * d))) := by positivity
    have h2 : 0 ≤ t ^ 2 * (4 * c * d - e ^ 2) := mul_nonneg (sq_nonneg t) (by linarith)
    have h3 := sq_nonneg (2 * d * u + b + e * t)
    have hz1 : 4 * d * t * (a + e * (-b / (2 * d))) = 0 := by linarith
    have ht0 : t = 0 := by
      rcases mul_eq_zero.mp hz1 with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · linarith
        · exact h'
      · linarith
    subst ht0
    have hz3 : (2 * d * u + b + e * 0) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz3
    refine ⟨rfl, ?_⟩
    field_simp
    linarith

/-- The doublet vacuum is a global minimum only if the effective triplet mass is nonnegative. -/
theorem doublet_needs_eff_mass {a b c d e : ℝ}
    (hmin : ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → Vq a b c d e 0 (-b / (2 * d)) ≤ Vq a b c d e t u)
    (hu : 0 ≤ -b / (2 * d)) : 0 ≤ a + e * (-b / (2 * d)) := by
  by_contra hn
  obtain ⟨t, ht, hneg⟩ := exists_neg_dir c (not_le.mp hn)
  have := hmin t (-b / (2 * d)) ht.le hu
  simp only [Vq] at this
  nlinarith

/-- (b, simple form) With `a ≥ 0`, `c ≥ 0`, `e ≥ 0`, `b < 0 < d` the doublet vacuum is a global
minimum (for any `b`; it is a nontrivial vacuum when `b < 0`). -/
theorem doublet_condensation_simple {a b c d e : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hd : 0 < d) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Vq a b c d e 0 (-b / (2 * d)) ≤ Vq a b c d e t u := by
  have key : Vq a b c d e 0 (-b / (2 * d)) = -b ^ 2 / (4 * d) := by
    simp only [Vq]; field_simp; ring
  rw [key]
  have hsq : -b ^ 2 / (4 * d) ≤ b * u + d * u ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (2 * d * u + b)]
  simp only [Vq]
  nlinarith [mul_nonneg ha ht, mul_nonneg hc (sq_nonneg t), mul_nonneg (mul_nonneg he ht) hu]

/-- (c) **Triplet condensation.** If `a < 0` the symmetric point is not a minimum; if moreover
`b ≥ 0` and `d ≥ 0`, no point with `t = 0` is a global minimum, so every vacuum breaks colour. -/
theorem triplet_condensation {a b c d e : ℝ} (ha : a < 0) :
    (∃ t : ℝ, 0 < t ∧ Vq a b c d e t 0 < Vq a b c d e 0 0) ∧
    (0 ≤ b → 0 ≤ d → ∀ u : ℝ, 0 ≤ u →
      ¬ ∀ t' u' : ℝ, 0 ≤ t' → 0 ≤ u' → Vq a b c d e 0 u ≤ Vq a b c d e t' u') := by
  obtain ⟨t, ht, hneg⟩ := exists_neg_dir c ha
  refine ⟨⟨t, ht, by simp only [Vq]; nlinarith⟩, fun hb hd u hu hmin => ?_⟩
  have := hmin t 0 ht.le le_rfl
  simp only [Vq] at this
  nlinarith [mul_nonneg hb hu, mul_nonneg hd (sq_nonneg u)]

end Condensation

section Lift

variable {E₃ E₂ : Type*} [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]

/-- The quartic potential on the scalar `h = (h_d, h_s)`. -/
def Vh (a b c d e : ℝ) (h : E₃ × E₂) : ℝ := Vq a b c d e (‖h.1‖ ^ 2) (‖h.2‖ ^ 2)

theorem Vh_invariant [FiniteDimensional ℂ E₃] [FiniteDimensional ℂ E₂] (h₃ : 2 ≤ finrank ℂ E₃) (h₂ : 2 ≤ finrank ℂ E₂) (a b c d e : ℝ) :
    Invariant (Vh (E₃ := E₃) (E₂ := E₂) a b c d e) :=
  (invariant_iff_norms h₃ h₂ _).mpr ⟨Vq a b c d e, fun _ => rfl⟩

theorem exists_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    {t : ℝ} (ht : 0 ≤ t) : ∃ x : E, ‖x‖ ^ 2 = t := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  refine ⟨((Real.sqrt t / ‖y‖ : ℝ) : ℂ) • y, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), div_mul_cancel₀ _ hyn,
    Real.sq_sqrt ht]

omit [InnerProductSpace ℂ E₃] [InnerProductSpace ℂ E₂] in
/-- (a) on the scalar: no condensation. -/
theorem h_no_condensation {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (h : E₃ × E₂) : Vh a b c d e (0 : E₃ × E₂) ≤ Vh a b c d e h := by
  have := no_condensation (c := c) (d := d) (e := e) ha hb
    (fun t u ht hu => by positivity) (sq_nonneg ‖h.1‖) (sq_nonneg ‖h.2‖)
  simpa [Vh] using this

/-- (b) on the scalar: the doublet condenses, colour is unbroken. There is a vacuum
`h₀ = (0, s)` with `|s|² = -b/(2d) > 0`; it is a global minimum, fixed by every colour unitary;
and when the effective triplet mass is positive every vacuum has `h_d = 0`. -/
theorem h_doublet_condensation [Nontrivial E₂] {a b c d e : ℝ} (hb : b < 0) (hd : 0 < d)
    (heff : 0 ≤ a + e * (-b / (2 * d))) (hce : e ^ 2 ≤ 4 * c * d) :
    ∃ h₀ : E₃ × E₂, h₀.1 = 0 ∧ ‖h₀.2‖ ^ 2 = -b / (2 * d) ∧ 0 < ‖h₀.2‖ ∧
      (∀ h : E₃ × E₂, Vh a b c d e h₀ ≤ Vh a b c d e h) ∧
      (∀ U : E₃ ≃ₗᵢ[ℂ] E₃, act U (LinearIsometryEquiv.refl ℂ E₂) h₀ = h₀) ∧
      (0 < a + e * (-b / (2 * d)) → ∀ h : E₃ × E₂, Vh a b c d e h = Vh a b c d e h₀ →
        h.1 = 0 ∧ ‖h.2‖ ^ 2 = -b / (2 * d)) := by
  obtain ⟨hpos, hmin, huniq⟩ := doublet_condensation hb hd heff hce
  obtain ⟨s, hs⟩ := exists_norm_sq (E := E₂) hpos.le
  have hV0 : Vh a b c d e ((0 : E₃), s) = Vq a b c d e 0 (-b / (2 * d)) := by
    simp [Vh, hs]
  refine ⟨((0 : E₃), s), rfl, hs, ?_, fun h => ?_, fun U => ?_, fun hp h heq => ?_⟩
  · have : 0 < ‖s‖ ^ 2 := by rw [hs]; exact hpos
    by_contra hn
    have hn := not_lt.mp hn
    nlinarith [norm_nonneg s]
  · rw [hV0]; exact hmin _ _ (sq_nonneg _)
  · simp [act]
  · rw [hV0] at heq
    obtain ⟨h1, h2⟩ := huniq hp _ _ (sq_nonneg _) heq
    exact ⟨by simpa using h1, h2⟩

/-- (c) on the scalar: a negative triplet mass with `b, d ≥ 0` forces every vacuum to break
colour (`h_d ≠ 0`). -/
theorem h_triplet_condensation [Nontrivial E₃] [Nontrivial E₂] {a b c d e : ℝ} (ha : a < 0) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (h : E₃ × E₂) (hmin : ∀ k : E₃ × E₂, Vh a b c d e h ≤ Vh a b c d e k) :
    h.1 ≠ 0 := by
  intro h0
  apply (triplet_condensation (b := b) (c := c) (d := d) (e := e) ha).2 hb hd (‖h.2‖ ^ 2)
    (sq_nonneg _)
  intro t' u' ht hu
  obtain ⟨x, hx⟩ := exists_norm_sq (E := E₃) ht
  obtain ⟨y, hy⟩ := exists_norm_sq (E := E₂) hu
  have := hmin (x, y)
  simpa [Vh, h0, hx, hy] using this

end Lift

/-- The concrete Yukawa scalar: a complex 5 split as colour triplet ⊕ support doublet. -/
abbrev Triplet := EuclideanSpace ℂ (Fin 3)
/-- The support doublet. -/
abbrev Doublet := EuclideanSpace ℂ (Fin 2)

/-- Invariant classification for the concrete `ℂ³ ⊕ ℂ²` scalar. -/
theorem five_invariant_iff_norms {X : Type*} (V : Triplet × Doublet → X) :
    Invariant V ↔ ∃ g : ℝ → ℝ → X, ∀ h, V h = g (‖h.1‖ ^ 2) (‖h.2‖ ^ 2) :=
  invariant_iff_norms (by simp) (by simp) V

end ToE.ScalarPotential
