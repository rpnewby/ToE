import Mathlib
import ParitySector
import CarrierSymmetry
import DegenerateGenerator

/-!
# The Yukawa scalar's quantum numbers, derived from the fermion sectors (L8)

L8 (`NewLaws`) postulates that chiral charged-fermion masses come from renormalisable couplings
Q ū h, Q d̄ h̄, L ē h̄ of one scalar, and formalises this as U(1) neutrality only, with the scalar
charge h an input (`NewLaws.yukawa_iff` then forces h = b, the support-block charge). This file
asks how much of the scalar is forced by the fermions themselves.

Setting (all from `ParitySector`): the family is the even sector of the Fock space Λ•(ℂ⁵), with
basis monomials e_S, S ⊆ Fin 5; modes 0, 1, 2 are the dynamical (colour) block, modes 3, 4 the
support (weak) block, as in `DegenerateGenerator.tBlock`. Left-handed convention: Λ⁰ = ν^c,
Λ² = 10 (Q, u^c, e^c), Λ⁴ = 5̄ (d^c, L). Hypercharge in 6Y units is y6 = (−2, −2, −2, 3, 3), so
Y = −1/3 on dynamical modes and +1/2 on support modes.

## What is proved

1. **Residual symmetry contains the whole SU(5) torus** (`torus_admissible`): every diagonal
   generator i·diag(θ), θ real, is admissible (type-preserving and skew-Hermitian), so lies in
   the symmetry algebra of admissible dynamics. Invariance of a monomial term under it is
   invariance of its occupation-weight vector (`torusNeutral_iff`): the total occupation of
   every mode must be equal. This is strictly stronger than Y-neutrality
   (`Y_neutral_not_torus_neutral`), which is all L8 currently imposes.
2. **Trilinear terms S·T·H** (`Neutral3`, the term e_S e_T e_H is torus-neutral):
   `ten_ten_iff` (10·10·H needs S, T disjoint and H = (S ∪ T)ᶜ, a single mode: the 5);
   `ten_fivebar_iff` (10·5̄·H needs H a four-mode state, i.e. the 5̄); `singlet_fivebar_iff`
   (ν^c·5̄·H needs H a single mode); `conj_component` (the four-mode state {p}ᶜ has charge
   −y_p: the 5̄ components are the conjugates of the 5 components, so one complex scalar in
   the degree-1 sector serves both, h and h̄). `neutral3_hypercharge`: Y(H) = −(Y(S) + Y(T)).
   `no_bare_mass`: within the family, no invariant bilinear exists except ν^c ν^c; every
   charged-fermion mass term needs a scalar, and it must sit in degree 1 (or its conjugate,
   degree 4).
3. **Mass pairs select the doublet** (`up_mass_doublet`, `down_mass_doublet`,
   `lepton_mass_doublet`, `nu_dirac_doublet`): for Q u^c, Q d^c, e^c L and ν^c L the scalar
   component is a support (weak) mode, of hypercharge +1/2 (Y6 = 3) or its conjugate −1/2, and
   `doublet_used` shows both support components occur. The colour (dynamical) components occur
   only in Q Q, u^c e^c, Q L, u^c d^c and ν^c d^c (`triplet_ten_ten`, `triplet_ten_fivebar`,
   `triplet_singlet`): the diquark and leptoquark couplings, never in a mass pair.
4. **Colour-invariant directions of the 5** (matrix level, `Matrix (Fin 5) (Fin 5) ℂ`):
   `block_fixed_iff`: a vector is annihilated by every traceless skew-Hermitian generator of a
   block K (with at least two modes) iff it vanishes on K. For K = colour (`colour_fixed_iff`)
   the colour-invariant directions of the degree-1 sector are exactly the support span, and
   (`colour_fixed_iff_Y_half`) exactly the Y = 1/2 eigenspace of the derived charge. For
   K = weak (`weak_fixed_iff`), no nonzero support vector is weak-invariant: a colour-preserving
   nonzero value necessarily breaks the weak block (`doublet_vev_breaks_weak`); a combination of
   Y and the weak Cartan generator still annihilates the vacuum component e₄
   (`electric_charge_unbroken`).
5. **24 versus 5** (`adjoint_vacuum_is_Y`, `adjoint_vacuum_centraliser`): a traceless adjoint
   direction invariant under all admissible dynamics is a multiple of Y, and its centraliser in
   SU(5) is S(U(3) × U(2)). That is exactly the role of a 24's vacuum value in SU(5) breaking,
   and Y already plays it as a conserved charge (`DegenerateGenerator`), with no field.
   `Y_injective`: Y annihilates no nonzero vector of the 5 (no eigenvalue 0), so the derived
   charge is not a vacuum of the degree-1 sector; the two jobs are distinct.
6. **Premise boundary.** `zero_vev_invariant`: the zero value is invariant under all admissible
   generators, so nothing here forces condensation (a potential is needed). `triplet_vev_moved`:
   a value on a colour mode is moved by a colour generator, so "the doublet condenses, not the
   triplet" is equivalent to "colour stays unbroken" (`colour_fixed_iff`), an input.
   `scalar_mass_block`, `split_masses_allowed`: the scalar mass matrices allowed by admissible
   symmetry are m_dyn·P_dyn + m_sup·P_sup, two free parameters; equal and unequal values are
   both admissible, so doublet–triplet splitting is allowed (not a tuning against an SU(5)
   relation) but not fixed.

## Verdict on L8

Derived (from the family = even sector, the 3 + 2 typing and admissibility): a charged-fermion
mass term needs a scalar; its components live in the degree-1 sector Λ¹ = 5 (with its conjugate
Λ⁴ = 5̄ in the down-type and lepton terms, so one complex 5 suffices); the scalar charge is
−(Y(S) + Y(T)) component by component; the mass pairs use exactly the support (weak) components,
Y = ±1/2, i.e. the electroweak doublet, while the colour components couple only to diquark and
leptoquark pairs; the colour-invariant directions of the 5 are exactly the doublet; the 24 is
not needed. Still premise: that a degree-1 boson sector exists at all and that fermions are
massive; that it condenses (a potential with nonzero minimum); that colour is unbroken (which,
given condensation, forces the doublet direction); the doublet–triplet mass splitting; and that
one scalar (not two) serves all three couplings. Physical truth is not proved.
-/

open Matrix Finset

namespace ToE.YukawaScalar

open ToE.ParitySector

/-! ## 0. Blocks -/

theorem colour_is_dynamical :
    ∀ i : Fin 5, i ∈ colour ↔ DegenerateGenerator.tBlock i = .dynamical := by decide

theorem weak_is_support :
    ∀ i : Fin 5, i ∈ weak ↔ DegenerateGenerator.tBlock i = .support := by decide

/-! ## 1. The torus inside the residual symmetry -/

/-- Occupation of mode `i` in the monomial e_S. -/
def occ (S : State) (i : Fin 5) : ℤ := if i ∈ S then 1 else 0

/-- An occupation-weight vector is neutral under the diagonal traceless generators (the maximal
torus of SU(5)). -/
def TorusNeutral (n : Fin 5 → ℤ) : Prop :=
  ∀ θ : Fin 5 → ℝ, ∑ i, θ i = 0 → ∑ i, θ i * (n i : ℝ) = 0

/-- Torus neutrality means equal total occupation of every mode. -/
theorem torusNeutral_iff (n : Fin 5 → ℤ) : TorusNeutral n ↔ ∀ i, n i = n 0 := by
  constructor
  · intro h i
    have hθ := h (fun j => (if j = i then 1 else 0) - (if j = 0 then 1 else 0))
      (by simp [Finset.sum_sub_distrib])
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hθ
    exact_mod_cast sub_eq_zero.1 hθ
  · intro h θ hθ
    have : ∀ i, θ i * (n i : ℝ) = θ i * (n 0 : ℝ) := fun i => by rw [h i]
    simp only [this, ← Finset.sum_mul, hθ, zero_mul]

/-- Every diagonal generator i·diag(θ), θ real, is admissible (skew-Hermitian, type-preserving);
traceless when Σθ = 0. So the whole maximal torus of SU(5) lies in the symmetry of admissible
dynamics, S(U(3) × U(2)). -/
theorem torus_admissible (θ : Fin 5 → ℝ) :
    DegenerateGenerator.Admissible DegenerateGenerator.tBlock
        (diagonal fun i => Complex.I * (θ i : ℂ)) ∧
      (∑ i, θ i = 0 → (diagonal fun i => Complex.I * (θ i : ℂ)).trace = 0) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j
    rcases eq_or_ne i j with rfl | h
    · simp [conjTranspose_apply, Complex.conj_ofReal]
    · simp [conjTranspose_apply, diagonal_apply_ne _ h, diagonal_apply_ne _ h.symm]
  · intro i j hij
    have : i ≠ j := fun e => hij (e ▸ rfl)
    exact diagonal_apply_ne _ this
  · intro h
    rw [trace_diagonal, ← Finset.mul_sum]
    have : (∑ i, (θ i : ℂ)) = 0 := by exact_mod_cast h
    rw [this, mul_zero]

/-! ## 2. Trilinear terms -/

/-- Occupation weight of the term e_S e_T e_H. -/
def weight (S T H : State) (i : Fin 5) : ℤ := occ S i + occ T i + occ H i

/-- The term e_S e_T e_H is invariant under the torus: every mode equally occupied. -/
def Neutral3 (S T H : State) : Prop := ∀ i : Fin 5, weight S T H i = weight S T H 0

instance (S T H : State) : Decidable (Neutral3 S T H) := by
  unfold Neutral3 weight occ; infer_instance

theorem neutral3_iff_torus (S T H : State) : Neutral3 S T H ↔ TorusNeutral (weight S T H) :=
  (torusNeutral_iff _).symm

theorem Y6_eq_sum (S : State) : Y6 S = ∑ i, y6 i * occ S i := by
  simp [Y6, occ, mul_ite, Finset.sum_ite_mem]

/-- Torus neutrality implies hypercharge neutrality: Y(H) = −(Y(S) + Y(T)). -/
theorem neutral3_hypercharge (S T H : State) (h : Neutral3 S T H) :
    Y6 S + Y6 T + Y6 H = 0 := by
  have hsum : ∑ i, y6 i = 0 := by decide
  have : Y6 S + Y6 T + Y6 H = ∑ i, y6 i * weight S T H i := by
    rw [Y6_eq_sum, Y6_eq_sum, Y6_eq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [weight]; congr 1; funext i; ring
  rw [this]
  have : ∀ i, y6 i * weight S T H i = y6 i * weight S T H 0 := fun i => by rw [h i]
  simp only [this, ← Finset.sum_mul, hsum, zero_mul]

/-- Y-neutrality (all that L8 imposes) is strictly weaker: Q Q h_colour with overlapping colour
is Y-neutral but not torus-neutral. -/
theorem Y_neutral_not_torus_neutral :
    Y6 {0, 3} + Y6 {0, 4} + Y6 {1} = 0 ∧ ¬ Neutral3 {0, 3} {0, 4} {1} := by decide

/-- **10·10·H.** Two Λ² states couple invariantly to H iff they are disjoint and H is the
remaining single mode: the scalar is in the 5 (degree 1). -/
theorem ten_ten_iff : ∀ S T : State, S.card = 2 → T.card = 2 → ∀ H : State,
    (Neutral3 S T H ↔ (Disjoint S T ∧ H = (S ∪ T)ᶜ)) := by decide +kernel

theorem ten_ten_degree : ∀ S T : State, S.card = 2 → T.card = 2 → ∀ H : State,
    Neutral3 S T H → H.card = 1 := by decide +kernel

/-- **10·5̄·H.** A Λ² and a Λ⁴ state couple invariantly to H iff the missing mode of T lies in
S and H misses the other mode of S: the scalar is a four-mode state, the 5̄. -/
theorem ten_fivebar_iff : ∀ S T : State, S.card = 2 → T.card = 4 → ∀ H : State,
    (Neutral3 S T H ↔ (Tᶜ ⊆ S ∧ H = (S \ Tᶜ)ᶜ)) := by decide +kernel

theorem ten_fivebar_degree : ∀ S T : State, S.card = 2 → T.card = 4 → ∀ H : State,
    Neutral3 S T H → H.card = 4 := by decide +kernel

/-- **1·5̄·H.** ν^c and a Λ⁴ state couple to H iff H is the missing mode (degree 1). -/
theorem singlet_fivebar_iff : ∀ T : State, T.card = 4 → ∀ H : State,
    (Neutral3 ∅ T H ↔ H = Tᶜ) := by decide +kernel

/-- The four-mode state missing p is the conjugate of the one-mode state p: degree 4 and
opposite hypercharge. One complex scalar in degree 1 supplies both h and h̄. -/
theorem conj_component : ∀ p : Fin 5, ({p}ᶜ : State).card = 4 ∧ Y6 {p}ᶜ = -Y6 {p} := by
  decide

/-- No bare mass: within the family, the only invariant bilinear (H = ∅) is ν^c ν^c. Every
charged-fermion mass term needs a scalar. -/
theorem no_bare_mass : ∀ S ∈ evenStates, ∀ T ∈ evenStates,
    Neutral3 S T ∅ → S = ∅ ∧ T = ∅ := by decide +kernel

/-! ## 3. Mass pairs select the doublet -/

def isQ (S : State) : Prop := S.card = 2 ∧ na S = 1
def isU (S : State) : Prop := S.card = 2 ∧ na S = 2
def isE (S : State) : Prop := S.card = 2 ∧ na S = 0
def isD (S : State) : Prop := S.card = 4 ∧ na S = 2
def isL (S : State) : Prop := S.card = 4 ∧ na S = 3

instance (S : State) : Decidable (isQ S) := by unfold isQ; infer_instance
instance (S : State) : Decidable (isU S) := by unfold isU; infer_instance
instance (S : State) : Decidable (isE S) := by unfold isE; infer_instance
instance (S : State) : Decidable (isD S) := by unfold isD; infer_instance
instance (S : State) : Decidable (isL S) := by unfold isL; infer_instance

/-- The labels match `ParitySector.label`: Q (3, 2, 1/6), u^c (3̄, 1, −2/3), e^c (1, 1, 1),
d^c (3̄, 1, 1/3), L (1, 2, −1/2) in 6Y units. -/
theorem labels : ∀ S : State,
    (isQ S → Y6 S = 1 ∧ nb S = 1) ∧ (isU S → Y6 S = -4) ∧ (isE S → Y6 S = 6) ∧
    (isD S → Y6 S = 2) ∧ (isL S → Y6 S = -3 ∧ nb S = 1) := by decide

/-- Up-type masses Q u^c h: the scalar component is a support mode, Y = +1/2. -/
theorem up_mass_doublet : ∀ S T H : State, isQ S → isU T → Neutral3 S T H →
    H.card = 1 ∧ H ⊆ weak ∧ Y6 H = 3 := by decide +kernel

/-- Down-type masses Q d^c h̄: the scalar component is the conjugate of a support mode,
Y = −1/2. -/
theorem down_mass_doublet : ∀ S T H : State, isQ S → isD T → Neutral3 S T H →
    H.card = 4 ∧ Hᶜ ⊆ weak ∧ Y6 H = -3 := by decide +kernel

/-- Charged-lepton masses e^c L h̄: the conjugate of a support mode, Y = −1/2. -/
theorem lepton_mass_doublet : ∀ S T H : State, isE S → isL T → Neutral3 S T H →
    H.card = 4 ∧ Hᶜ ⊆ weak ∧ Y6 H = -3 := by decide +kernel

/-- Neutrino Dirac masses ν^c L h: a support mode, Y = +1/2. -/
theorem nu_dirac_doublet : ∀ T H : State, isL T → Neutral3 ∅ T H →
    H.card = 1 ∧ H ⊆ weak ∧ Y6 H = 3 := by decide +kernel

/-- Both support components are used by the mass pairs. -/
theorem doublet_used : ∀ p ∈ weak, (∃ S T : State, isQ S ∧ isU T ∧ Neutral3 S T {p}) ∧
    (∃ S T : State, isQ S ∧ isD T ∧ Neutral3 S T {p}ᶜ) ∧
    (∃ S T : State, isE S ∧ isL T ∧ Neutral3 S T {p}ᶜ) := by decide +kernel

/-- The colour components of the 5 couple in 10·10 only to Q Q and u^c e^c. -/
theorem triplet_ten_ten : ∀ S T H : State, S.card = 2 → T.card = 2 → Neutral3 S T H →
    H ⊆ colour → (isQ S ∧ isQ T) ∨ (isU S ∧ isE T) ∨ (isE S ∧ isU T) := by decide +kernel

set_option synthInstance.maxSize 1024 in
/-- The colour components of the 5̄ couple in 10·5̄ only to Q L and u^c d^c. (The scalar
component H is a colour antitriplet component when it contains both weak modes, i.e.
Hᶜ ⊆ colour.) -/
theorem triplet_ten_fivebar : ∀ S T H : State, S.card = 2 → T.card = 4 → Neutral3 S T H →
    weak ⊆ H → (isQ S ∧ isL T) ∨ (isU S ∧ isD T) := by decide +kernel

/-- With ν^c, the colour components couple only to d^c. -/
theorem triplet_singlet : ∀ T H : State, T.card = 4 → Neutral3 ∅ T H → H ⊆ colour → isD T := by
  decide +kernel

/-! ## 4. Colour-invariant directions of the 5 -/

/-- A generator of the special unitary algebra of block K: skew-Hermitian, traceless, acting
only inside K. -/
def BlockGen (K : Finset (Fin 5)) (A : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  Aᴴ = -A ∧ A.trace = 0 ∧ ∀ i j, (i ∉ K ∨ j ∉ K) → A i j = 0

/-- The diagonal generator i(E_pp − E_qq). -/
noncomputable def cartanPair (p q : Fin 5) : Matrix (Fin 5) (Fin 5) ℂ :=
  diagonal fun i => if i = p then Complex.I else if i = q then -Complex.I else 0

theorem cartanPair_gen (K : Finset (Fin 5)) (p q : Fin 5) (hp : p ∈ K) (hq : q ∈ K)
    (hpq : q ≠ p) : BlockGen K (cartanPair p q) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rcases eq_or_ne i j with rfl | h
    · rw [cartanPair]
      by_cases h1 : i = p
      · simp [conjTranspose_apply, h1]
      · by_cases h2 : i = q
        · simp [conjTranspose_apply, h2, hpq]
        · simp [conjTranspose_apply, h1, h2]
    · simp [cartanPair, conjTranspose_apply, diagonal_apply_ne _ h, diagonal_apply_ne _ h.symm]
  · rw [cartanPair, trace_diagonal]
    rw [Finset.sum_ite, Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero]
    have e1 : (Finset.univ.filter fun i : Fin 5 => i = p) = {p} := by ext; simp
    have e2 : ((Finset.univ.filter fun i : Fin 5 => ¬ i = p).filter fun i => i = q) = {q} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨hpq, rfl⟩
    rw [e1, e2]; simp
  · intro i j hij
    by_cases h : i = j
    · subst h
      rw [cartanPair, diagonal_apply_eq]
      rcases hij with hi | hi
      · have h1 : i ≠ p := fun e => hi (e ▸ hp)
        have h2 : i ≠ q := fun e => hi (e ▸ hq)
        simp [h1, h2]
      · have h1 : i ≠ p := fun e => hi (e ▸ hp)
        have h2 : i ≠ q := fun e => hi (e ▸ hq)
        simp [h1, h2]
    · rw [cartanPair, diagonal_apply_ne _ h]

theorem cartanPair_mulVec (p q : Fin 5) (v : Fin 5 → ℂ) :
    (cartanPair p q *ᵥ v) p = Complex.I * v p := by
  rw [cartanPair, mulVec_diagonal]; simp

/-- **Block-invariant directions.** If every mode of K has a partner in K, a vector is
annihilated by every generator of su(K) iff it vanishes on K. -/
theorem block_fixed_iff (K : Finset (Fin 5)) (hK : ∀ p ∈ K, ∃ q ∈ K, q ≠ p)
    (v : Fin 5 → ℂ) : (∀ A, BlockGen K A → A *ᵥ v = 0) ↔ ∀ i ∈ K, v i = 0 := by
  constructor
  · intro h p hp
    obtain ⟨q, hq, hqp⟩ := hK p hp
    have := congrFun (h _ (cartanPair_gen K p q hp hq hqp)) p
    rw [cartanPair_mulVec] at this
    simpa [Complex.I_ne_zero] using this
  · rintro h A ⟨_, _, hA⟩
    funext i
    simp only [mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ K
    · rw [h j hj, mul_zero]
    · rw [hA i j (Or.inr hj), zero_mul]

theorem colour_partners : ∀ p ∈ colour, ∃ q ∈ colour, q ≠ p := by decide
theorem weak_partners : ∀ p ∈ weak, ∃ q ∈ weak, q ≠ p := by decide

/-- Colour generators are admissible: su(3) of the dynamical block lies in the admissible
algebra u(3) ⊕ u(2). -/
theorem colourGen_admissible (A : Matrix (Fin 5) (Fin 5) ℂ) (hA : BlockGen colour A) :
    DegenerateGenerator.Admissible DegenerateGenerator.tBlock A := by
  refine ⟨hA.1, fun i j hij => hA.2.2 i j ?_⟩
  by_contra hc
  push Not at hc
  exact hij (by rw [(colour_is_dynamical i).1 hc.1, (colour_is_dynamical j).1 hc.2])

/-- **The colour-invariant directions of the 5 are exactly the support span.** -/
theorem colour_fixed_iff (v : Fin 5 → ℂ) :
    (∀ A, BlockGen colour A → A *ᵥ v = 0) ↔ ∀ i ∈ colour, v i = 0 :=
  block_fixed_iff colour colour_partners v

/-- **The weak block moves every nonzero support vector.** -/
theorem weak_fixed_iff (v : Fin 5 → ℂ) :
    (∀ A, BlockGen weak A → A *ᵥ v = 0) ↔ ∀ i ∈ weak, v i = 0 :=
  block_fixed_iff weak weak_partners v

theorem colour_or_weak : ∀ i : Fin 5, i ∈ colour ∨ i ∈ weak := by decide

/-- The colour-invariant directions are exactly the Y = 1/2 eigenspace of the derived charge. -/
theorem colour_fixed_iff_Y_half (v : Fin 5 → ℂ) :
    (∀ A, BlockGen colour A → A *ᵥ v = 0) ↔ CarrierSymmetry.Y *ᵥ v = (1 / 2 : ℂ) • v := by
  rw [colour_fixed_iff, CarrierSymmetry.Y_twoValued]
  constructor
  · intro h; funext i
    rw [mulVec_diagonal]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.val < 3
    · have : i ∈ colour := by revert hi; revert i; decide
      rw [h i this]; simp
    · simp [hi]
  · intro h i hi
    have hlt : i.val < 3 := by revert hi; revert i; decide
    have := congrFun h i
    rw [mulVec_diagonal] at this
    simp only [hlt, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at this
    have : (-1/3 - 1/2 : ℂ) * v i = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_left (by norm_num)

/-- A nonzero colour-preserving value necessarily breaks the weak block. -/
theorem doublet_vev_breaks_weak (v : Fin 5 → ℂ) (hc : ∀ A, BlockGen colour A → A *ᵥ v = 0)
    (hv : v ≠ 0) : ∃ A, BlockGen weak A ∧ A *ᵥ v ≠ 0 := by
  by_contra hall
  push Not at hall
  have hw := (weak_fixed_iff v).1 hall
  have hcol := (colour_fixed_iff v).1 hc
  apply hv; funext i
  rcases colour_or_weak i with h | h
  · exact hcol i h
  · exact hw i h

/-- Electric charge: Y plus the weak Cartan generator diag(0,0,0,1/2,−1/2) annihilates the
vacuum component e₄ (cited identification Q = T₃ + Y). -/
theorem electric_charge_unbroken :
    (CarrierSymmetry.Y + diagonal ![0, 0, 0, 1/2, -1/2]) *ᵥ Pi.single 4 1 = 0 := by
  rw [CarrierSymmetry.Y_twoValued, diagonal_add]
  funext i
  rw [mulVec_diagonal]
  fin_cases i <;> norm_num

/-! ## 5. The 24 versus the 5 -/

/-- A traceless adjoint direction invariant under all admissible dynamics is a multiple of Y:
the would-be 24 vacuum direction is the derived conserved charge. -/
theorem adjoint_vacuum_is_Y (S24 : Matrix (Fin 5) (Fin 5) ℂ) :
    (DegenerateGenerator.Conserved DegenerateGenerator.tBlock S24 ∧ S24.trace = 0) ↔
      ∃ s : ℂ, S24 = s • CarrierSymmetry.Y :=
  DegenerateGenerator.conserved_traceless_iff S24

theorem Y_ne_zero : CarrierSymmetry.Y ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  rw [CarrierSymmetry.Y_twoValued, diagonal_apply_eq] at this
  norm_num at this

/-- Its centraliser in SU(5) is S(U(3) × U(2)), what a 24's vacuum would leave unbroken. -/
theorem adjoint_vacuum_centraliser (U : Matrix (Fin 5) (Fin 5) ℂ) :
    (U ∈ specialUnitaryGroup (Fin 5) ℂ ∧ U * CarrierSymmetry.Y = CarrierSymmetry.Y * U) ↔
      ∃ A ∈ unitaryGroup (Fin 3) ℂ, ∃ B ∈ unitaryGroup (Fin 2) ℂ,
        A.det * B.det = 1 ∧ U = CarrierSymmetry.blockEmb A B :=
  DegenerateGenerator.centraliser_conserved_special _ DegenerateGenerator.Y_conserved
    DegenerateGenerator.Y_trace Y_ne_zero U

/-- Y annihilates no nonzero vector of the 5: the derived charge is not a vacuum of the
degree-1 sector. -/
theorem Y_injective (v : Fin 5 → ℂ) (h : CarrierSymmetry.Y *ᵥ v = 0) : v = 0 := by
  rw [CarrierSymmetry.Y_twoValued] at h
  funext i
  have := congrFun h i
  rw [mulVec_diagonal] at this
  simp only [Pi.zero_apply] at this ⊢
  by_cases hi : i.val < 3
  · simp only [hi, ↓reduceIte] at this
    exact (mul_eq_zero.1 this).resolve_left (by norm_num)
  · simp only [hi, ↓reduceIte] at this
    exact (mul_eq_zero.1 this).resolve_left (by norm_num)

/-! ## 6. Premise boundary -/

/-- Condensation is not forced: the zero value is invariant under all admissible generators. -/
theorem zero_vev_invariant (τ : Matrix (Fin 5) (Fin 5) ℂ) : τ *ᵥ (0 : Fin 5 → ℂ) = 0 :=
  mulVec_zero τ

/-- A value on a colour mode is moved by a colour generator: "doublet, not triplet" is exactly
"colour unbroken". -/
theorem triplet_vev_moved :
    BlockGen colour (cartanPair 0 1) ∧ cartanPair 0 1 *ᵥ Pi.single 0 1 ≠ 0 := by
  refine ⟨cartanPair_gen colour 0 1 (by decide) (by decide) (by decide), fun h => ?_⟩
  have := congrFun h 0
  rw [cartanPair_mulVec] at this
  simp [Complex.I_ne_zero] at this

/-- Scalar mass matrices allowed by admissible symmetry: m_dyn·P_dyn + m_sup·P_sup. -/
theorem scalar_mass_block (M : Matrix (Fin 5) (Fin 5) ℂ) :
    DegenerateGenerator.Conserved DegenerateGenerator.tBlock M ↔
      ∃ a b : ℂ, M = a • DegenerateGenerator.typeProj DegenerateGenerator.tBlock .dynamical +
        b • DegenerateGenerator.typeProj DegenerateGenerator.tBlock .support :=
  DegenerateGenerator.conserved_block_iff M

/-- Both equal and split doublet/triplet masses are admissible: splitting is allowed, not
fixed. -/
theorem split_masses_allowed (a b : ℂ) :
    DegenerateGenerator.Conserved DegenerateGenerator.tBlock
      (a • DegenerateGenerator.typeProj DegenerateGenerator.tBlock .dynamical +
        b • DegenerateGenerator.typeProj DegenerateGenerator.tBlock .support) :=
  (scalar_mass_block _).2 ⟨a, b, rfl⟩

end ToE.YukawaScalar
