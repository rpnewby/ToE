import Mathlib
import YukawaScalar

/-!
# Electric charge as the unbroken colour-singlet generator

`YukawaScalar.electric_charge_unbroken` checks that Y + diag(0,0,0,½,−½) annihilates the
vacuum direction e₄ and cites Q = T₃ + Y. This file derives it: Q is the only Hermitian
generator of the admissible algebra that commutes with colour and leaves a doublet vacuum
unbroken, up to a real factor. The family's charges then follow, and the factor is set by
the electron.

Conventions (from `ParitySector` and `YukawaScalar`): modes 0–2 are colour (the dynamical
block), modes 3–4 are weak (the support block). Y = diag(−1/3, −1/3, −1/3, 1/2, 1/2) and
T₃ = diag(0, 0, 0, 1/2, −1/2), so Q := Y + T₃ = diag(−1/3, −1/3, −1/3, 1, 0)
= −(1/3)·diag(1, 1, 1, −3, 0) (`Q_eq`, `Q_eq_smul`).

A *generator* (`Gen`) is a Hermitian, traceless matrix that preserves the block types. These
are exactly the X for which i·X is admissible in `DegenerateGenerator` and traceless
(`gen_iff_admissible`): the algebra s(u(3) ⊕ u(2)). A *colour singlet* (`ColourSinglet`) commutes
with every colour su(3) generator (`YukawaScalar.BlockGen colour`).

## What is proved

1. **Unbroken subalgebra.** For any vacuum h with no colour part, a type-preserving X
   annihilates h iff its weak block B annihilates the doublet s = (h₃, h₄); its colour block
   is unconstrained (`annihilates_iff_weak_block`). For h = v·e₄ this means X₃₄ = X₄₄ = 0
   (`unbroken_e4_iff`), and for a generator the weak block is diag(b, 0)
   (`unbroken_weak_block`). Colour su(3) is unbroken (`colour_unbroken`).
2. **Uniqueness of the charge** (`unbroken_singlet_iff`). Let X be a generator that is a
   colour singlet and annihilates e₄. Then X is a real multiple of Q, and every real multiple
   of Q is such a generator. In the proof the colour block becomes a·I₃ (Cartan and real
   rotation generators of su(3), `colourSinglet_block`), the weak block becomes diag(b, 0), and
   the trace gives b = −3a. So X = a·diag(1, 1, 1, −3, 0) = −3a·Q, with a real because X is
   Hermitian.
3. **Any doublet vacuum** (`unbroken_singlet_general`). For any nonzero vacuum h with no colour
   part there is an explicit U = blockEmb 1 W, with W ∈ SU(2) (`rotW`, `rotW_mem`), such that
   U ∈ SU(5), U commutes with Y and with colour, and U·h = ‖s‖·e₄. Being a generator, being a
   colour singlet and annihilating the vacuum are all preserved under conjugation by U
   (`gen_conj`, `colourSinglet_conj`). So the unbroken colour-singlet generators for h are
   exactly the real multiples of U†QU = Y + U†T₃U (`conj_Q`). Y is unchanged; only the weak
   isospin axis turns to line up with the vacuum.
4. **Sign convention.** T₃·e₄ = −½·e₄ and Y·e₄ = ½·e₄ (`T3_e4`, `Y_e4`), so the vacuum is
   neutral. If the vacuum were e₃, Y − T₃ would be unbroken and Y + T₃ would not
   (`sign_convention`): the sign of T₃ depends on which component condenses.
5. **Charges of the family.** These are in units of 1/3, with q3 = (−1, −1, −1, 3, 0) and Q
   acting as a derivation on Λ•ℂ⁵:
   - Degree 1 (`degree_one_charges`): the values are {−1/3 (three times), 1, 0}.
   - The 16 family states (`family_charge_values`): Q ∈ {0, ±1/3, ±2/3, ±1}.
   - Integer charges (`integer_iff_colour_singlet`): Q is an integer iff 3 divides the number
     of colour modes.
   - Colour singlets (`singlet_charges`): Q ∈ {−1, 0, 1}.
   - Species (`species_charges`, `quark_doublet`, `lepton_doublet`): Q ⊃ {u = 2/3, d = −1/3},
     u^c = −2/3, e^c = +1, d^c = +1/3, L ⊃ {ν = 0, e = −1}, ν^c = 0.
6. **Normalisation.** Take c·Q as the charge. Giving the electron charge −1 forces c = 1
   (`scale_by_electron`). Requiring every nonzero colour-singlet charge to have magnitude 1
   forces |c| = 1 (`scale_by_singlets`). Integer colour-singlet charges hold iff c is an
   integer (`integer_singlets_iff`).

## Verdict

Q = T₃ + Y is derived, given a doublet vacuum. Among the generators of the admissible algebra
s(u(3) ⊕ u(2)), it is the only colour-singlet direction left unbroken, up to scale. The scale
is set by the electron's charge −1, or up to sign by requiring unit minimal colour-singlet
charge. The observed fractional quark charges and integer lepton charges follow. Two things
stay premise. First, condensation itself: that the doublet, not the origin or the triplet, is
the vacuum, which `ScalarPotential` gets from sign conditions on the potential. Second, the
convention that labels the condensing component e₄. Physical truth is not proved.
-/

open Matrix Finset

namespace ToE.ElectricCharge

open ToE.ParitySector ToE.YukawaScalar ToE.DegenerateGenerator

noncomputable def T3 : Matrix (Fin 5) (Fin 5) ℂ := diagonal ![0, 0, 0, 1/2, -1/2]

noncomputable def Q : Matrix (Fin 5) (Fin 5) ℂ := CarrierSymmetry.Y + T3

def qv : Fin 5 → ℚ := ![-1/3, -1/3, -1/3, 1, 0]

theorem Q_eq : Q = diagonal (fun i => ((qv i : ℚ) : ℂ)) := by
  rw [Q, T3, CarrierSymmetry.Y_twoValued, diagonal_add]
  congr 1; funext i; fin_cases i <;> norm_num [qv]

theorem Q_eq_smul : Q = (-1/3 : ℂ) • diagonal ![1, 1, 1, -3, 0] := by
  rw [Q_eq, ← diagonal_smul]
  congr 1; funext i; fin_cases i <;> norm_num [qv]

def Gen (X : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  Xᴴ = X ∧ X.trace = 0 ∧ PresType tBlock X

theorem gen_iff_admissible (X : Matrix (Fin 5) (Fin 5) ℂ) :
    Gen X ↔ Admissible tBlock (Complex.I • X) ∧ X.trace = 0 := by
  unfold Gen Admissible PresType
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, fun i j hij => by simp [h3 i j hij]⟩, h2⟩
    rw [conjTranspose_smul, h1]; simp
  · rintro ⟨⟨h1, h3⟩, h2⟩
    refine ⟨?_, h2, fun i j hij => ?_⟩
    · rw [conjTranspose_smul] at h1
      have := congrArg (fun M => Complex.I • M) h1
      simp only [smul_neg, smul_smul, Complex.star_def, Complex.conj_I] at this
      simpa using this
    · have := h3 i j hij
      simpa [Complex.I_ne_zero] using this

def ColourSinglet (X : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  ∀ A, BlockGen colour A → X * A = A * X

def e4 : Fin 5 → ℂ := Pi.single 4 1

def wk : Fin 2 → Fin 5 := ![3, 4]

theorem annihilates_iff_weak_block (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : PresType tBlock X)
    (h : Fin 5 → ℂ) (hc : ∀ i ∈ colour, h i = 0) :
    X *ᵥ h = 0 ↔ X.submatrix wk wk *ᵥ (h ∘ wk) = 0 := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have key : ∀ i, (X *ᵥ h) i = X i 3 * h 3 + X i 4 * h 4 := by
    intro i; simp [mulVec, dotProduct, Fin.sum_univ_five, h0, h1, h2]
  have key2 : ∀ k, (X.submatrix wk wk *ᵥ (h ∘ wk)) k = X (wk k) 3 * h 3 + X (wk k) 4 * h 4 := by
    intro k; simp [mulVec, dotProduct, Fin.sum_univ_two, wk]
  constructor
  · intro H; funext k; rw [key2, ← key, H]; rfl
  · intro H; funext i; rw [key]
    fin_cases i
    · simp [hX 0 3 (by decide), hX 0 4 (by decide)]
    · simp [hX 1 3 (by decide), hX 1 4 (by decide)]
    · simp [hX 2 3 (by decide), hX 2 4 (by decide)]
    · have := congrFun H 0; rw [key2] at this; simpa [wk] using this
    · have := congrFun H 1; rw [key2] at this; simpa [wk] using this

theorem unbroken_e4_iff (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : PresType tBlock X) (v : ℂ)
    (hv : v ≠ 0) : X *ᵥ (v • e4) = 0 ↔ X 3 4 = 0 ∧ X 4 4 = 0 := by
  have key : ∀ i, (X *ᵥ (v • e4)) i = X i 4 * v := by
    intro i; simp [e4, mulVec, dotProduct, Fin.sum_univ_five]
  constructor
  · intro H
    have a := congrFun H 3; have b := congrFun H 4
    rw [key] at a b
    exact ⟨(mul_eq_zero.1 a).resolve_right hv, (mul_eq_zero.1 b).resolve_right hv⟩
  · rintro ⟨a, b⟩; funext i; rw [key]
    fin_cases i
    · simp [hX 0 4 (by decide)]
    · simp [hX 1 4 (by decide)]
    · simp [hX 2 4 (by decide)]
    · simp [a]
    · simp [b]

noncomputable def swapGen (p q : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ :=
  of fun i j => if i = p ∧ j = q then 1 else if i = q ∧ j = p then -1 else 0

theorem swapGen_gen (K : Finset (Fin 5)) (p q : Fin 5) (hp : p ∈ K) (hq : q ∈ K)
    (hpq : p ≠ q) : BlockGen K (swapGen p q) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [conjTranspose_apply, Matrix.neg_apply]
    simp only [swapGen, of_apply]
    split_ifs <;> simp_all
  · rw [trace]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : ¬ (i = p ∧ i = q) := fun h => hpq (h.1.symm.trans h.2)
    have h2 : ¬ (i = q ∧ i = p) := fun h => hpq (h.2.symm.trans h.1)
    simp only [diag_apply, swapGen, of_apply, h1, h2, ↓reduceIte]
  · intro i j hij
    have h1 : ¬ (i = p ∧ j = q) := by
      rintro ⟨rfl, rfl⟩; rcases hij with h | h <;> contradiction
    have h2 : ¬ (i = q ∧ j = p) := by
      rintro ⟨rfl, rfl⟩; rcases hij with h | h <;> contradiction
    simp only [swapGen, of_apply, h1, h2, ↓reduceIte]

theorem comm_cartan (X : Matrix (Fin 5) (Fin 5) ℂ) (p q : Fin 5) (hpq : q ≠ p)
    (h : X * cartanPair p q = cartanPair p q * X) : X p q = 0 ∧ X q p = 0 := by
  have a := congrFun (congrFun h p) q
  have b := congrFun (congrFun h q) p
  simp only [cartanPair] at a b
  rw [mul_diagonal, diagonal_mul] at a b
  simp only [hpq, ↓reduceIte] at a b
  constructor
  · have : (2 * Complex.I) * X p q = 0 := by linear_combination -a
    exact (mul_eq_zero.1 this).resolve_left (by simp [Complex.I_ne_zero])
  · have : (2 * Complex.I) * X q p = 0 := by linear_combination b
    exact (mul_eq_zero.1 this).resolve_left (by simp [Complex.I_ne_zero])

theorem comm_swap (X : Matrix (Fin 5) (Fin 5) ℂ) (p q : Fin 5) (hpq : p ≠ q)
    (h : X * swapGen p q = swapGen p q * X) : X p p = X q q := by
  have a := congrFun (congrFun h p) q
  rw [mul_apply, mul_apply] at a
  rw [Finset.sum_eq_single p, Finset.sum_eq_single q] at a
  · simpa [swapGen, hpq] using a
  all_goals first
    | (intro k _ hk; simp only [swapGen, of_apply]; split_ifs <;> simp_all)
    | simp

/-- The colour block of a type-preserving colour singlet is scalar. -/
theorem colourSinglet_block (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : ColourSinglet X) :
    X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 0 2 = 0 ∧ X 2 0 = 0 ∧ X 1 2 = 0 ∧ X 2 1 = 0 ∧
      X 1 1 = X 0 0 ∧ X 2 2 = X 0 0 := by
  have c01 := comm_cartan X 0 1 (by decide) (hX _ (cartanPair_gen colour 0 1 (by decide)
    (by decide) (by decide)))
  have c02 := comm_cartan X 0 2 (by decide) (hX _ (cartanPair_gen colour 0 2 (by decide)
    (by decide) (by decide)))
  have c12 := comm_cartan X 1 2 (by decide) (hX _ (cartanPair_gen colour 1 2 (by decide)
    (by decide) (by decide)))
  have s01 := comm_swap X 0 1 (by decide) (hX _ (swapGen_gen colour 0 1 (by decide)
    (by decide) (by decide)))
  have s02 := comm_swap X 0 2 (by decide) (hX _ (swapGen_gen colour 0 2 (by decide)
    (by decide) (by decide)))
  exact ⟨c01.1, c01.2, c02.1, c02.2, c12.1, c12.2, s01.symm, s02.symm⟩

theorem gen_smul (c : ℝ) {X : Matrix (Fin 5) (Fin 5) ℂ} (hX : Gen X) : Gen ((c : ℂ) • X) := by
  refine ⟨?_, ?_, fun i j hij => ?_⟩
  · rw [conjTranspose_smul, hX.1]; simp
  · rw [trace_smul, hX.2.1, smul_zero]
  · rw [Matrix.smul_apply, hX.2.2 i j hij, smul_zero]

theorem Q_gen : Gen Q := by
  refine ⟨?_, ?_, fun i j hij => ?_⟩
  · rw [Q_eq, diagonal_conjTranspose]
    congr 1; funext i; simp
  · rw [Q_eq, trace_diagonal]; simp [Fin.sum_univ_five, qv]; norm_num
  · rw [Q_eq, diagonal_apply_ne]
    rintro rfl; exact hij rfl

theorem Q_colourSinglet : ColourSinglet Q := by
  intro A hA
  ext i j
  rw [Q_eq, mul_diagonal, diagonal_mul]
  by_cases h : i ∈ colour ∧ j ∈ colour
  · have hi : qv i = -1/3 := by
      obtain ⟨hi, -⟩ := h
      fin_cases i <;> first | (norm_num [qv]; done) | (exact absurd hi (by simp [colour]))
    have hj : qv j = -1/3 := by
      obtain ⟨-, hj⟩ := h
      fin_cases j <;> first | (norm_num [qv]; done) | (exact absurd hj (by simp [colour]))
    rw [hi, hj, mul_comm]
  · have : A i j = 0 := hA.2.2 i j (by tauto)
    simp [this]

theorem colourSinglet_smul (c : ℂ) {X : Matrix (Fin 5) (Fin 5) ℂ} (hX : ColourSinglet X) :
    ColourSinglet (c • X) := by
  intro A hA
  rw [smul_mul_assoc, hX A hA, mul_smul_comm]

theorem Q_unbroken : Q *ᵥ e4 = 0 := by
  funext i
  rw [Q_eq, e4, mulVec_diagonal]
  fin_cases i <;> simp [qv]

/-- **The unbroken colour-singlet charge is unique.** With the doublet vacuum along e₄, a
Hermitian admissible generator that commutes with colour su(3) and annihilates the vacuum is a
real multiple of Q = Y + T₃, and every such multiple qualifies. -/
theorem unbroken_singlet_iff (X : Matrix (Fin 5) (Fin 5) ℂ) :
    (Gen X ∧ ColourSinglet X ∧ X *ᵥ e4 = 0) ↔ ∃ c : ℝ, X = (c : ℂ) • Q := by
  constructor
  · rintro ⟨⟨hH, htr, hP⟩, hS, hv⟩
    obtain ⟨c01, c10, c02, c20, c12, c21, d1, d2⟩ := colourSinglet_block X hS
    have col : ∀ i, X i 4 = 0 := by
      intro i; have := congrFun hv i
      simpa [e4, mulVec, dotProduct, Fin.sum_univ_five] using this
    have row : ∀ j, X 4 j = 0 := by
      intro j
      have := congrFun (congrFun hH 4) j
      rw [conjTranspose_apply, col j] at this
      rw [← this]; simp
    have hherm : star (X 0 0) = X 0 0 := by
      have := congrFun (congrFun hH 0) 0
      rwa [conjTranspose_apply] at this
    have hre : X 0 0 = ((X 0 0).re : ℂ) := (Complex.conj_eq_iff_re.1 hherm).symm
    have htr' : X 3 3 = -3 * X 0 0 := by
      rw [trace, Fin.sum_univ_five] at htr
      simp only [diag_apply] at htr
      rw [d1, d2, col 4] at htr
      linear_combination htr
    obtain ⟨a, ha⟩ : ∃ a : ℝ, X 0 0 = a := ⟨_, hre⟩
    refine ⟨-3 * a, ?_⟩
    have o : ∀ i j, tBlock i ≠ tBlock j → X i j = 0 := hP
    have o03 := o 0 3 (by decide)
    have o13 := o 1 3 (by decide)
    have o23 := o 2 3 (by decide)
    have o30 := o 3 0 (by decide)
    have o31 := o 3 1 (by decide)
    have o32 := o 3 2 (by decide)
    ext i j
    rw [Matrix.smul_apply, Q_eq]
    fin_cases i <;> fin_cases j <;>
      simp [qv, col, row, c01, c10, c02, c20, c12, c21, d1, d2, htr', ha, o03, o13, o23,
        o30, o31, o32]
    all_goals ring
  · rintro ⟨c, rfl⟩
    refine ⟨gen_smul c Q_gen, colourSinglet_smul _ Q_colourSinglet, ?_⟩
    rw [smul_mulVec, Q_unbroken, smul_zero]

/-! ## Any doublet vacuum can be rotated to the e₄ direction -/

noncomputable def nrm (s : Fin 2 → ℂ) : ℝ :=
  Real.sqrt (Complex.normSq (s 0) + Complex.normSq (s 1))

theorem nrm_pos {s : Fin 2 → ℂ} (hs : s ≠ 0) : 0 < nrm s := by
  apply Real.sqrt_pos.2
  by_contra hle
  push Not at hle
  have h0 : Complex.normSq (s 0) = 0 := le_antisymm (by
    linarith [Complex.normSq_nonneg (s 1)]) (Complex.normSq_nonneg _)
  have h1 : Complex.normSq (s 1) = 0 := le_antisymm (by
    linarith [Complex.normSq_nonneg (s 0)]) (Complex.normSq_nonneg _)
  apply hs; funext k
  fin_cases k
  · exact Complex.normSq_eq_zero.1 h0
  · exact Complex.normSq_eq_zero.1 h1

theorem nrm_sq (s : Fin 2 → ℂ) :
    (nrm s : ℂ) ^ 2 = s 0 * starRingEnd ℂ (s 0) + s 1 * starRingEnd ℂ (s 1) := by
  have h := Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg (s 0))
    (Complex.normSq_nonneg (s 1)))
  rw [← nrm] at h
  rw [← Complex.ofReal_pow, h]
  simp [Complex.mul_conj]

/-- The SU(2) element sending a nonzero doublet s to ‖s‖·e₁ (`rotW_mulVec`). -/
noncomputable def rotW (s : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((nrm s : ℂ)⁻¹) • !![s 1, -s 0; starRingEnd ℂ (s 0), starRingEnd ℂ (s 1)]

theorem rotW_mem {s : Fin 2 → ℂ} (hs : s ≠ 0) : rotW s ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hr : (nrm s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (nrm_pos hs).ne'
  have hsq := nrm_sq s
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotW, mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
      field_simp <;>
      first | ring1 | linear_combination hsq | linear_combination (-1 : ℂ) * hsq
  · rw [rotW, det_smul, det_fin_two_of]
    simp only [Fintype.card_fin]
    field_simp
    first | ring1 | linear_combination hsq | linear_combination (-1 : ℂ) * hsq

theorem rotW_mulVec (s : Fin 2 → ℂ) (hs : s ≠ 0) :
    rotW s *ᵥ s = ![0, (nrm s : ℂ)] := by
  have hr : (nrm s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (nrm_pos hs).ne'
  have hsq := nrm_sq s
  funext k
  fin_cases k
  · simp [rotW, mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [rotW, mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    first | ring1 | linear_combination hsq | linear_combination (-1 : ℂ) * hsq

/-! ## Covariance: rotating the vacuum inside the weak block -/

theorem presType_iff_comm_Y (X : Matrix (Fin 5) (Fin 5) ℂ) :
    PresType tBlock X ↔ X * CarrierSymmetry.Y = CarrierSymmetry.Y * X := by
  rw [CarrierSymmetry.Y_twoValued, comm_diagonal_iff']
  unfold PresType
  refine forall₂_congr fun i j => imp_congr_left ?_
  fin_cases i <;> fin_cases j <;> norm_num [tBlock]

/-- Embed a weak-block matrix, acting trivially on colour. -/
noncomputable def lift (W : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  CarrierSymmetry.blockEmb 1 W

theorem lift_unitary {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ unitaryGroup (Fin 2) ℂ) :
    lift W ∈ unitaryGroup (Fin 5) ℂ :=
  (CarrierSymmetry.blockEmb_unitary_iff 1 W).2 ⟨one_mem _, hW⟩

theorem lift_conjTranspose (W : Matrix (Fin 2) (Fin 2) ℂ) : (lift W)ᴴ = lift Wᴴ := by
  rw [lift, lift, CarrierSymmetry.blockEmb_conjTranspose, conjTranspose_one]

theorem lift_comm_Y (W : Matrix (Fin 2) (Fin 2) ℂ) :
    lift W * CarrierSymmetry.Y = CarrierSymmetry.Y * lift W :=
  (CarrierSymmetry.comm_Y_iff _).2 ((CarrierSymmetry.blockDiag_iff_exists _).2 ⟨1, W, rfl⟩)

theorem lift_comm_colour (W : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Fin 5) (Fin 5) ℂ)
    (hA : BlockGen colour A) : lift W * A = A * lift W := by
  have hbd : CarrierSymmetry.BlockDiag A := by
    intro i j hi hj
    have hj' : j ∉ colour := by
      intro hc; have : j.val < 3 := by revert hc; revert j; decide
      omega
    exact ⟨hA.2.2 i j (Or.inr hj'), hA.2.2 j i (Or.inl hj')⟩
  obtain ⟨A', B', rfl⟩ := (CarrierSymmetry.blockDiag_iff_exists _).1 hbd
  have hB : B' = 0 := by
    have hz : ∀ k l : Fin 2, CarrierSymmetry.blockEmb A' B' (wk k) (wk l) = 0 := by
      intro k l; exact hA.2.2 _ _ (Or.inl (by fin_cases k <;> decide))
    ext k l
    have := hz k l
    fin_cases k <;> fin_cases l <;> exact this
  subst hB
  rw [lift, CarrierSymmetry.blockEmb_mul, CarrierSymmetry.blockEmb_mul]
  simp

theorem lift_mulVec (W : Matrix (Fin 2) (Fin 2) ℂ) (h : Fin 5 → ℂ)
    (hc : ∀ i ∈ colour, h i = 0) (r : ℂ) (hW : W *ᵥ (h ∘ wk) = ![0, r]) :
    lift W *ᵥ h = r • e4 := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have w0 := congrFun hW 0
  have w1 := congrFun hW 1
  simp [mulVec, dotProduct, Fin.sum_univ_two, wk] at w0 w1
  have e : ∀ i, (lift W *ᵥ h) i = lift W i 3 * h 3 + lift W i 4 * h 4 := by
    intro i; simp [mulVec, dotProduct, Fin.sum_univ_five, h0, h1, h2]
  funext i
  rw [e]
  fin_cases i
  · show (0 : ℂ) * h 3 + 0 * h 4 = _; simp [e4]
  · show (0 : ℂ) * h 3 + 0 * h 4 = _; simp [e4]
  · show (0 : ℂ) * h 3 + 0 * h 4 = _; simp [e4]
  · show W 0 0 * h 3 + W 0 1 * h 4 = _; simp [e4, w0]
  · show W 1 0 * h 3 + W 1 1 * h 4 = _; simp [e4, w1]

theorem gen_conj {U X : Matrix (Fin 5) (Fin 5) ℂ} (hU : U ∈ unitaryGroup (Fin 5) ℂ)
    (hY : U * CarrierSymmetry.Y = CarrierSymmetry.Y * U)
    (hY' : Uᴴ * CarrierSymmetry.Y = CarrierSymmetry.Y * Uᴴ) (hX : Gen X) :
    Gen (U * X * Uᴴ) := by
  have hUU : Uᴴ * U = 1 := by
    have := (mem_unitaryGroup_iff' (A := U)).1 hU; rwa [star_eq_conjTranspose] at this
  refine ⟨?_, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX.1,
      Matrix.mul_assoc]
  · rw [trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, hX.2.1]
  · rw [presType_iff_comm_Y]
    have hXY := (presType_iff_comm_Y X).1 hX.2.2
    calc U * X * Uᴴ * CarrierSymmetry.Y = U * X * (Uᴴ * CarrierSymmetry.Y) := by
          rw [Matrix.mul_assoc]
      _ = U * (X * CarrierSymmetry.Y) * Uᴴ := by
          rw [hY', ← Matrix.mul_assoc, Matrix.mul_assoc U]
      _ = (U * CarrierSymmetry.Y) * X * Uᴴ := by
          rw [hXY]; simp only [Matrix.mul_assoc]
      _ = CarrierSymmetry.Y * (U * X * Uᴴ) := by
          rw [hY]; simp only [Matrix.mul_assoc]

theorem colourSinglet_conj {U X : Matrix (Fin 5) (Fin 5) ℂ}
    (hC : ∀ A, BlockGen colour A → U * A = A * U)
    (hC' : ∀ A, BlockGen colour A → Uᴴ * A = A * Uᴴ) (hX : ColourSinglet X) :
    ColourSinglet (U * X * Uᴴ) := by
  intro A hA
  calc U * X * Uᴴ * A = U * X * (Uᴴ * A) := by rw [Matrix.mul_assoc]
    _ = U * (X * A) * Uᴴ := by rw [hC' A hA]; simp only [Matrix.mul_assoc]
    _ = (U * A) * X * Uᴴ := by rw [hX A hA]; simp only [Matrix.mul_assoc]
    _ = A * (U * X * Uᴴ) := by rw [hC A hA]; simp only [Matrix.mul_assoc]

/-- **Unbroken charge for an arbitrary doublet vacuum.** For any nonzero colour-free vacuum h,
there is an admissible rotation U ∈ SU(5) — trivial on colour, commuting with Y — such that the
Hermitian admissible colour-singlet generators annihilating h are exactly the real multiples of
U†·Q·U = Y + U†·T₃·U (`conj_Q`): the weak isospin axis is the one aligned with the vacuum. -/
theorem unbroken_singlet_general (h : Fin 5 → ℂ) (hc : ∀ i ∈ colour, h i = 0) (hh : h ≠ 0) :
    ∃ U ∈ specialUnitaryGroup (Fin 5) ℂ,
      U * CarrierSymmetry.Y = CarrierSymmetry.Y * U ∧
      (∀ A, BlockGen colour A → U * A = A * U) ∧
      (∃ r : ℝ, 0 < r ∧ U *ᵥ h = (r : ℂ) • e4) ∧
      ∀ X, (Gen X ∧ ColourSinglet X ∧ X *ᵥ h = 0) ↔ ∃ c : ℝ, X = (c : ℂ) • (Uᴴ * Q * U) := by
  set s := h ∘ wk with hs_def
  have hs : s ≠ 0 := by
    intro h0; apply hh; funext i
    fin_cases i
    · exact hc 0 (by decide)
    · exact hc 1 (by decide)
    · exact hc 2 (by decide)
    · exact congrFun h0 0
    · exact congrFun h0 1
  have hWsu := rotW_mem hs
  have hW : rotW s ∈ unitaryGroup (Fin 2) ℂ := (mem_specialUnitaryGroup_iff.1 hWsu).1
  have hWs : (rotW s)ᴴ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    have := (mem_unitaryGroup_iff' (A := rotW s)).1 hW
    rwa [star_eq_conjTranspose] at this
  set U := lift (rotW s) with hU_def
  have hU := lift_unitary hW
  have hUs : Uᴴ ∈ unitaryGroup (Fin 5) ℂ := by
    rw [hU_def, lift_conjTranspose]; exact lift_unitary hWs
  have hUU : Uᴴ * U = 1 := by
    have := (mem_unitaryGroup_iff' (A := U)).1 hU; rwa [star_eq_conjTranspose] at this
  have hUU' : U * Uᴴ = 1 := by
    have := (mem_unitaryGroup_iff (A := U)).1 hU; rwa [star_eq_conjTranspose] at this
  have hY : U * CarrierSymmetry.Y = CarrierSymmetry.Y * U := lift_comm_Y _
  have hY' : Uᴴ * CarrierSymmetry.Y = CarrierSymmetry.Y * Uᴴ := by
    rw [hU_def, lift_conjTranspose]; exact lift_comm_Y _
  have hC : ∀ A, BlockGen colour A → U * A = A * U := lift_comm_colour _
  have hC' : ∀ A, BlockGen colour A → Uᴴ * A = A * Uᴴ := by
    rw [hU_def, lift_conjTranspose]; exact lift_comm_colour _
  have hr := nrm_pos hs
  have hrc : (nrm s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hUh : U *ᵥ h = (nrm s : ℂ) • e4 := lift_mulVec _ h hc _ (rotW_mulVec s hs)
  have back : ∀ X : Matrix (Fin 5) (Fin 5) ℂ, Uᴴ * (U * X * Uᴴ) * Uᴴᴴ = X := by
    intro X
    rw [conjTranspose_conjTranspose]
    simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hUsY : Uᴴᴴ * CarrierSymmetry.Y = CarrierSymmetry.Y * Uᴴᴴ := by
    rw [conjTranspose_conjTranspose]; exact hY
  have hCs : ∀ A, BlockGen colour A → Uᴴᴴ * A = A * Uᴴᴴ := by
    rw [conjTranspose_conjTranspose]; exact hC
  have key : ∀ X : Matrix (Fin 5) (Fin 5) ℂ,
      (Gen X ∧ ColourSinglet X ∧ X *ᵥ h = 0) ↔
        (Gen (U * X * Uᴴ) ∧ ColourSinglet (U * X * Uᴴ) ∧ (U * X * Uᴴ) *ᵥ e4 = 0) := by
    intro X
    have kv : (U * X * Uᴴ) *ᵥ e4 = (nrm s : ℂ)⁻¹ • (U *ᵥ (X *ᵥ h)) := by
      have : e4 = (nrm s : ℂ)⁻¹ • (U *ᵥ h) := by
        rw [hUh, smul_smul, inv_mul_cancel₀ hrc, one_smul]
      rw [this, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUU,
        Matrix.mul_one, ← mulVec_mulVec]
    constructor
    · rintro ⟨g, cs, v⟩
      refine ⟨gen_conj hU hY hY' g, colourSinglet_conj hC hC' cs, ?_⟩
      rw [kv, v, mulVec_zero, smul_zero]
    · rintro ⟨g, cs, v⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [← back X]; exact gen_conj hUs hY' hUsY g
      · rw [← back X]; exact colourSinglet_conj hC' hCs cs
      · rw [kv] at v
        have v' := (smul_eq_zero.1 v).resolve_left (inv_ne_zero hrc)
        have := congrArg (fun w => Uᴴ *ᵥ w) v'
        simpa [mulVec_mulVec, ← Matrix.mul_assoc, hUU] using this
  refine ⟨U, ?_, hY, hC, ⟨nrm s, hr, hUh⟩, fun X => ?_⟩
  · rw [mem_specialUnitaryGroup_iff]
    refine ⟨hU, ?_⟩
    rw [hU_def, lift, CarrierSymmetry.blockEmb_det, det_one, one_mul]
    exact (mem_specialUnitaryGroup_iff.1 hWsu).2
  rw [key, unbroken_singlet_iff]
  refine exists_congr fun c => ⟨fun e => ?_, fun e => ?_⟩
  · rw [← back X, e, conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul]
  · rw [e, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [Matrix.mul_assoc, hUU', Matrix.mul_one]

/-- The rotated charge is Y plus the rotated isospin generator: Y itself is untouched. -/
theorem conj_Q (W : Matrix (Fin 2) (Fin 2) ℂ) (hW : W ∈ unitaryGroup (Fin 2) ℂ) :
    (lift W)ᴴ * Q * lift W = CarrierSymmetry.Y + (lift W)ᴴ * T3 * lift W := by
  have hUU : (lift W)ᴴ * lift W = 1 := by
    have := (mem_unitaryGroup_iff' (A := lift W)).1 (lift_unitary hW)
    rwa [star_eq_conjTranspose] at this
  rw [Q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc _ CarrierSymmetry.Y,
    ← lift_comm_Y, ← Matrix.mul_assoc, hUU, Matrix.one_mul]

/-! ## The unbroken algebra in full, and the sign convention -/

/-- With the vacuum along e₄, an admissible Hermitian generator is unbroken iff its weak block
is diag(b, 0); the colour block is unconstrained (beyond the overall trace). -/
theorem unbroken_weak_block (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : Gen X) (v : ℂ) (hv : v ≠ 0) :
    X *ᵥ (v • e4) = 0 ↔ X.submatrix wk wk = !![X 3 3, 0; 0, 0] := by
  rw [unbroken_e4_iff X hX.2.2 v hv]
  have h43 : X 4 3 = star (X 3 4) := by
    have := congrFun (congrFun hX.1 4) 3
    rw [conjTranspose_apply] at this; exact this.symm
  constructor
  · rintro ⟨a, b⟩
    ext k l; fin_cases k <;> fin_cases l <;> simp [wk, a, b, h43]
  · intro H
    have a := congrFun (congrFun H 0) 1
    have b := congrFun (congrFun H 1) 1
    simp [wk] at a b
    exact ⟨a, b⟩

/-- Colour su(3) is unbroken by the doublet vacuum. -/
theorem colour_unbroken (A : Matrix (Fin 5) (Fin 5) ℂ) (hA : BlockGen colour A) :
    A *ᵥ e4 = 0 :=
  (colour_fixed_iff e4).2 (fun i hi => by
    have : i ≠ 4 := by rintro rfl; exact absurd hi (by decide)
    simp [e4, this]) A hA

theorem T3_e4 : T3 *ᵥ e4 = (-1/2 : ℂ) • e4 := by
  funext i; rw [T3, e4, mulVec_diagonal]; fin_cases i <;> simp

theorem Y_e4 : CarrierSymmetry.Y *ᵥ e4 = (1/2 : ℂ) • e4 := by
  funext i; rw [CarrierSymmetry.Y_twoValued, e4, mulVec_diagonal]; fin_cases i <;> simp

/-- T₃ is defined relative to the condensing component: had the vacuum been e₃ (T₃ = +½),
the unbroken combination would be Y − T₃, and Y + T₃ would be broken. -/
theorem sign_convention :
    (CarrierSymmetry.Y - T3) *ᵥ Pi.single 3 1 = 0 ∧ Q *ᵥ Pi.single 3 1 ≠ 0 := by
  constructor
  · funext i
    rw [CarrierSymmetry.Y_twoValued, T3, sub_mulVec, Pi.sub_apply, mulVec_diagonal,
      mulVec_diagonal]
    fin_cases i <;> norm_num
  · intro h
    have := congrFun h 3
    rw [Q_eq, mulVec_diagonal] at this
    simp [qv] at this

/-! ## Charges of the family -/

/-- 3Q on the modes, in integer units. -/
def q3 : Fin 5 → ℤ := ![-1, -1, -1, 3, 0]

/-- 3Q of the monomial e_S (Q acts as a derivation on Λ•ℂ⁵). -/
def Q3 (S : State) : ℤ := ∑ i ∈ S, q3 i

theorem qv_eq (i : Fin 5) : qv i = (q3 i : ℚ) / 3 := by
  fin_cases i <;> norm_num [qv, q3]

theorem Q_apply (i : Fin 5) : Q i i = ((q3 i : ℚ) / 3 : ℚ) := by
  rw [Q_eq, diagonal_apply_eq, qv_eq]

/-- Degree 1 (the 5): Q = −1/3 three times, then 1 and 0. -/
theorem degree_one_charges :
    Finset.univ.val.map q3 = {-1, -1, -1, 3, 0} ∧ ∀ p : Fin 5, Q3 {p} = q3 p := by
  refine ⟨by decide, fun p => by simp [Q3]⟩

/-- On the sixteen family states Q takes values in {0, ±1/3, ±2/3, ±1}. -/
theorem family_charge_values :
    ∀ S ∈ evenStates, Q3 S ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) := by decide

/-- Integer charge exactly for colour-triality-zero states: 3 ∣ 3Q iff 3 ∣ (number of colour
modes). -/
theorem integer_iff_colour_singlet : ∀ S : State, 3 ∣ Q3 S ↔ 3 ∣ na S := by decide

/-- Colour-singlet family states carry Q ∈ {−1, 0, 1}. -/
theorem singlet_charges :
    ∀ S ∈ evenStates, 3 ∣ na S → Q3 S ∈ ({-3, 0, 3} : Finset ℤ) := by decide

/-- Species: Q ⊃ {u, d} = {2/3, −1/3}; u^c = −2/3; e^c = +1; d^c = +1/3; L ⊃ {ν, e} = {0, −1};
ν^c = 0. -/
theorem species_charges :
    (∀ S, isQ S → Q3 S = 2 ∨ Q3 S = -1) ∧ (∀ S, isU S → Q3 S = -2) ∧
    (∀ S, isE S → Q3 S = 3) ∧ (∀ S, isD S → Q3 S = 1) ∧
    (∀ S, isL S → Q3 S = 0 ∨ Q3 S = -3) ∧ Q3 ∅ = 0 := by
  unfold isQ isU isE isD isL
  decide

def electron : State := {0, 1, 2, 4}
def neutrino : State := {0, 1, 2, 3}

theorem lepton_doublet :
    isL electron ∧ isL neutrino ∧ Q3 electron = -3 ∧ Q3 neutrino = 0 := by
  unfold isL; decide

/-- Both members of the quark doublet occur: Q = 2/3 and Q = −1/3. -/
theorem quark_doublet : Q3 {0, 3} = 2 ∧ Q3 {0, 4} = -1 ∧ isQ {0, 3} ∧ isQ {0, 4} := by
  unfold isQ; decide

/-! ## Normalisation -/

/-- Requiring the electron to carry charge −1 fixes the scale of the unbroken U(1) generator
c·Q to c = 1. -/
theorem scale_by_electron (c : ℝ) : c * ((Q3 electron : ℝ) / 3) = -1 ↔ c = 1 := by
  rw [lepton_doublet.2.2.1]; constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-- Requiring every nonzero colour-singlet charge to have magnitude 1 fixes |c| = 1. -/
theorem scale_by_singlets (c : ℝ) :
    (∀ S ∈ evenStates, 3 ∣ na S → Q3 S ≠ 0 → |c * ((Q3 S : ℝ) / 3)| = 1) ↔ |c| = 1 := by
  constructor
  · intro h
    have := h electron (by decide) (by decide) (by decide)
    rw [lepton_doublet.2.2.1] at this
    norm_num at this
    exact this
  · intro hc S hS h3 hne
    have hv := singlet_charges S hS h3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h
    · rw [h]; norm_num; exact hc
    · exact absurd h hne
    · rw [h]; norm_num; exact hc

/-- Integer colour-singlet charges force c to be an integer; with `scale_by_singlets` the
minimal choice is c = ±1, and the electron convention selects c = 1. -/
theorem integer_singlets_iff (c : ℝ) :
    (∀ S ∈ evenStates, 3 ∣ na S → ∃ n : ℤ, c * ((Q3 S : ℝ) / 3) = n) ↔ ∃ n : ℤ, c = n := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h electron (by decide) (by decide)
    rw [lepton_doublet.2.2.1] at hn
    exact ⟨-n, by push_cast; linarith⟩
  · rintro ⟨n, rfl⟩ S hS h3
    have hv := singlet_charges S hS h3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h
    · exact ⟨-n, by rw [h]; push_cast; ring⟩
    · exact ⟨0, by rw [h]; simp⟩
    · exact ⟨n, by rw [h]; push_cast; ring⟩

end ToE.ElectricCharge
