import Mathlib
import ChiralSector
import BilinearLift

/-!
# One parity sector of Λ•(ℂ³ ⊕ ℂ²) is one Standard Model family

The five-mode carrier with its 3 + 2 typing (`CarrierCount`) gives V = ℂ³ ⊕ ℂ², and the
second-quantised mode space is the exterior algebra Λ•V (dimension 32). This file connects
L3 (matter fills one parity sector, `ChiralSector`, `BilinearLift`) with the family content.

Proved:
* §1 `exterior_finrank`: dim Λᵏ(ℂ³ ⊕ ℂ²) = C(5,k) (Mathlib's `exteriorPower.finrank_eq`);
  `total_dim` 32; `even_odd_dims` 16 = 1 + 10 + 5 and 16 odd; `block_dims`
  C(5,k) = Σ_{a+b=k} C(3,a)C(2,b).
* §2 32-state model: monomials e_S, S ⊆ Fin 5, modes 0–2 the 3-block, 3–4 the 2-block.
  Y = diag(−1/3,−1/3,−1/3,1/2,1/2) (the repo's y = (−2,−2,−2,3,3) of `FamilyCharges`, in
  6Y units) acts on e_S by the sum of its mode charges; `Y6_blocks`: Y(e_A ∧ e_B) =
  −|A|/3 + |B|/2.
* §3 `block_count`: the (a,b) block has C(3,a)C(2,b) monomials; `even_blocks`: the even blocks
  are (0,0), (2,0), (1,1), (0,2), (3,1), (2,2); `even_sector_is_one_family`: the sixteen even
  states carry, state by state, (SU(3) rep, SU(2) dim, Y) exactly Q (3,2,1/6),
  u^c (3̄,1,−2/3), e^c (1,1,1), d^c (3̄,1,1/3), L (1,2,−1/2), ν^c (1,1,0). Convention:
  left-handed Weyl fields, Λ⁴V ≅ V* ⊗ det with det of charge 0 (Y traceless); this is the
  repo's Λ²F ⊕ F* inventory (−4, 1, 6, 2, −3 in `FamilyCharges.split_charges`) plus Λ⁰ = ν^c,
  with no sign flip. `odd_sector_is_conjugate`: the odd sixteen are exactly the conjugate
  content; `complement_swaps`: S ↦ Sᶜ exchanges the sectors and conjugates every label.
* §4 `anomaly_Y`, `anomaly_Yq`: Σ Y = Σ Y³ = 0 over the sixteen; `anomaly_mixed`: SU(3)²Y,
  SU(2)²Y vanish, SU(3)³ balances (6 triplet vs 6 antitriplet states), and there are 4 SU(2)
  doublets (even: no Witten anomaly).
* §5 P = (−1)^deg on Λ•V: `parity_shift` P T = (−1)^d T P for any operator changing degree by
  d; creation and annihilation operators (with arbitrary sign conventions) shift by ±1 and
  anticommute with P; `parity_commutes_dGamma`: every bilinear lift dΓ(τ) commutes with P
  (through `BilinearLift.commute_dGamma`); `preserves_evenSector`; `mem_evenSector`,
  `e_mem_evenSector`: the +1 eigenspace is spanned by the sixteen even monomials;
  `matter_one_sector`, `matter_one_sector_dGamma`: a P-stable matter space irreducible under
  the lifts lies wholly in the even or wholly in the odd sector.
* §6 `Y_unique`: a traceless matrix commuting with gl(3) ⊕ gl(2) (all in-block elementary
  matrices) is a multiple of Y. So the hypercharge direction is forced by the 3 + 2 typing up to
  scale; the scale (and sign) is fixed by the normalisation of `FamilyCharges`.

Derived versus assumed: given the five modes and their 3 + 2 typing, the content of each
sector, its anomaly freedom and the Y direction are derived. Assumed: matter is the mode Fock
space Λ•V (one copy); its irreducibility under the bilinear dynamics (premise (ii) of L3); the
identification of the SU(3) × SU(2) gauge group with the special unitaries of the two blocks;
which sector is called even is a labelling (`ChiralSector.relabel_sector`), and the two choices
give the family or its conjugate, i.e. the same physics with opposite chirality labels.
Representation theory is encoded combinatorially: Λᵃℂ³ is labelled 1, 3, 3̄, 1 and Λᵇℂ² is
taken of dimension C(2,b); the isomorphisms Λ²ℂ³ ≅ (ℂ³)* ⊗ det and Λᵏ(U ⊕ W) ≅
⊕ ΛᵃU ⊗ ΛᵇW are cited, with only their dimension counts proved. Not proved: the SU(5) or
Spin(10) structure (the even sixteen is the 16 of Spin(10) and 1 ⊕ 10 ⊕ 5̄ of SU(5)); only the
dimensions 1, 10, 5 are checked here.
-/

namespace ToE.ParitySector

open Finset

/-! ## 1. Dimensions -/

/-- Λᵏ of V = ℂ³ ⊕ ℂ² has dimension C(5, k). -/
theorem exterior_finrank (k : ℕ) :
    Module.finrank ℂ (⋀[ℂ]^k ((Fin 3 → ℂ) × (Fin 2 → ℂ))) = Nat.choose 5 k := by
  simp

theorem total_dim : ∑ k ∈ range 6, Nat.choose 5 k = 32 := by decide

theorem even_odd_dims :
    Nat.choose 5 0 + Nat.choose 5 2 + Nat.choose 5 4 = 16 ∧
    Nat.choose 5 1 + Nat.choose 5 3 + Nat.choose 5 5 = 16 ∧
    (Nat.choose 5 0, Nat.choose 5 2, Nat.choose 5 4) = (1, 10, 5) := by decide

/-- Λᵏ(ℂ³ ⊕ ℂ²) = ⊕_{a+b=k} Λᵃℂ³ ⊗ Λᵇℂ²: dimension count (Vandermonde). -/
theorem block_dims (k : ℕ) :
    Nat.choose 5 k = ∑ ab ∈ antidiagonal k, Nat.choose 3 ab.1 * Nat.choose 2 ab.2 :=
  (Nat.add_choose_eq 3 2 k)

/-! ## 2. The 32-state model: subsets of the five modes -/

/-- A basis monomial e_S of Λ•V, S ⊆ {0,…,4}; modes 0,1,2 are the 3-block, 3,4 the 2-block. -/
abbrev State := Finset (Fin 5)

def colour : Finset (Fin 5) := {0, 1, 2}
def weak : Finset (Fin 5) := {3, 4}

/-- |A|: number of 3-block modes in S. -/
def na (S : State) : ℕ := (S ∩ colour).card
/-- |B|: number of 2-block modes in S. -/
def nb (S : State) : ℕ := (S ∩ weak).card

/-- 6Y on the modes: Y = diag(−1/3,−1/3,−1/3,1/2,1/2), in the repo's integer units
(`FamilyCharges`: y = (−2,−2,−2,3,3)). -/
def y6 : Fin 5 → ℤ := ![-2, -2, -2, 3, 3]
def Y6 (S : State) : ℤ := ∑ i ∈ S, y6 i

def yq : Fin 5 → ℚ := ![-1/3, -1/3, -1/3, 1/2, 1/2]
/-- Hypercharge of e_S: the sum of the mode charges (Y acts as a derivation on Λ•V). -/
def Yq (S : State) : ℚ := ∑ i ∈ S, yq i

theorem Yq_eq (S : State) : Yq S = (Y6 S : ℚ) / 6 := by
  unfold Yq Y6
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases i <;> norm_num [yq, y6]

/-- Y(e_A ∧ e_B) = −|A|/3 + |B|/2 (in units of 1/6: −2|A| + 3|B|). -/
theorem Y6_blocks : ∀ S : State, Y6 S = -2 * (na S : ℤ) + 3 * nb S := by decide

def evenStates : Finset State := univ.filter (fun S => S.card % 2 = 0)
def oddStates : Finset State := univ.filter (fun S => S.card % 2 = 1)

theorem card_states : evenStates.card = 16 ∧ oddStates.card = 16 := by decide

/-! ## 3. Block content and the Standard Model family -/

/-- SU(3) representation of Λᵃℂ³: 1, 3, 3̄, 1. -/
inductive C3 | one | three | threeBar
  deriving DecidableEq, Repr

def c3 : ℕ → C3
  | 1 => .three
  | 2 => .threeBar
  | _ => .one

/-- Conjugation of SU(3) representations. -/
def C3.conj : C3 → C3
  | .one => .one
  | .three => .threeBar
  | .threeBar => .three

/-- Label of a state: (SU(3) rep of its Λᵃℂ³ factor, dim of its Λᵇℂ² factor as SU(2) rep, 6Y). -/
def label (S : State) : C3 × ℕ × ℤ := (c3 (na S), Nat.choose 2 (nb S), Y6 S)

/-- One Standard Model family with ν^c, left-handed convention, listed state by state
(6Y units): Q (3,2,1/6), u^c (3̄,1,−2/3), e^c (1,1,1), d^c (3̄,1,1/3), L (1,2,−1/2),
ν^c (1,1,0). -/
def smFamily : Multiset (C3 × ℕ × ℤ) :=
  Multiset.replicate 6 (.three, 2, 1) + Multiset.replicate 3 (.threeBar, 1, -4) +
  {(.one, 1, 6)} + Multiset.replicate 3 (.threeBar, 1, 2) +
  Multiset.replicate 2 (.one, 2, -3) + {(.one, 1, 0)}

/-- Number of monomials in the (a, b) block is C(3,a)·C(2,b). -/
theorem block_count : ∀ a ∈ range 4, ∀ b ∈ range 3,
    (univ.filter (fun S : State => na S = a ∧ nb S = b)).card =
      Nat.choose 3 a * Nat.choose 2 b := by decide

/-- The even blocks: every even monomial has (a, b) ∈ {(0,0), (2,0), (1,1), (0,2), (3,1), (2,2)}. -/
theorem even_blocks : ∀ S ∈ evenStates,
    (na S, nb S) ∈ ({(0,0), (2,0), (1,1), (0,2), (3,1), (2,2)} : Finset (ℕ × ℕ)) := by decide

/-- **Main content theorem.** The sixteen even monomials carry exactly the quantum numbers of
one Standard Model family with a right-handed neutrino. -/
theorem even_sector_is_one_family : evenStates.val.map label = smFamily := by decide

/-- Conjugate of a label. -/
def conjLabel (l : C3 × ℕ × ℤ) : C3 × ℕ × ℤ := (l.1.conj, l.2.1, -l.2.2)

/-- The odd sixteen carry exactly the conjugate content. -/
theorem odd_sector_is_conjugate : oddStates.val.map label = smFamily.map conjLabel := by decide

/-- The mechanism: complement S ↦ Sᶜ swaps the sectors (5 is odd) and negates Y (Y is
traceless). -/
theorem complement_swaps : ∀ S : State,
    (Sᶜ.card % 2 = 0 ↔ S.card % 2 = 1) ∧ Y6 Sᶜ = -Y6 S ∧ label Sᶜ = conjLabel (label S) := by
  decide

/-! ## 4. Anomalies of the even sixteen -/

/-- Gravitational (Σ Y) and cubic (Σ Y³) anomalies vanish (6Y units). -/
theorem anomaly_Y : ∑ S ∈ evenStates, Y6 S = 0 ∧ ∑ S ∈ evenStates, Y6 S ^ 3 = 0 := by decide

/-- Same, in Y itself. -/
theorem anomaly_Yq : ∑ S ∈ evenStates, Yq S = 0 ∧ ∑ S ∈ evenStates, Yq S ^ 3 = 0 := by
  obtain ⟨h1, h3⟩ := anomaly_Y
  simp only [Yq_eq, div_pow, ← Finset.sum_div]
  constructor
  · rw [← Int.cast_sum, h1]; simp
  · simp only [← Int.cast_pow, ← Int.cast_sum, h3]; simp

/-- Mixed SU(3)²Y: Σ Y over colour-triplet states (a = 1 or 2) vanishes; mixed SU(2)²Y:
Σ Y over doublet states (b = 1) vanishes; SU(3)³: triplet and antitriplet states balance;
SU(2) global (Witten): the number of doublets (doublet states / 2) is even. -/
theorem anomaly_mixed :
    ∑ S ∈ evenStates.filter (fun S => na S = 1 ∨ na S = 2), Y6 S = 0 ∧
    ∑ S ∈ evenStates.filter (fun S => nb S = 1), Y6 S = 0 ∧
    (evenStates.filter (fun S => na S = 1)).card = (evenStates.filter (fun S => na S = 2)).card ∧
    (evenStates.filter (fun S => nb S = 1)).card = 8 := by decide

/-! ## 5. Parity on the 32-dimensional model and the link to L3 -/

section Parity

variable {K : Type*} [Field K]

/-- Λ•V as functions on the 32 basis monomials. -/
abbrev Fock (K : Type*) := State → K

/-- The degree parity P = (−1)^deg. -/
def parity : Module.End K (Fock K) where
  toFun f S := (-1) ^ S.card * f S
  map_add' f g := by ext S; simp [mul_add]
  map_smul' c f := by ext S; simp; ring

@[simp] theorem parity_apply (f : Fock K) (S : State) : parity f S = (-1) ^ S.card * f S := rfl

theorem parity_sq : (parity : Module.End K (Fock K)) * parity = 1 := by
  ext f S; simp [← mul_assoc, ← pow_add, ← two_mul, pow_mul]

/-- Basis vector e_S (in the form used by `LinearMap.pi_apply_eq_sum_univ`). -/
def e (S : State) : Fock K := fun T => if S = T then 1 else 0

/-- T changes degree by d: its matrix entries vanish unless deg S' = deg S + d. -/
def ShiftsBy (T : Module.End K (Fock K)) (d : ℤ) : Prop :=
  ∀ S S' : State, T (e S) S' ≠ 0 → (S'.card : ℤ) = S.card + d

theorem neg_one_pow_shift (m n : ℕ) (d : ℤ) (h : (m : ℤ) = n + d) :
    (-1 : K) ^ m = (-1) ^ n * (-1) ^ d.natAbs := by
  rcases Int.natAbs_eq d with hd | hd
  · have : m = n + d.natAbs := by omega
    rw [this, pow_add]
  · have : n = m + d.natAbs := by omega
    rw [this, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

/-- A degree-d operator satisfies P T = (−1)^d T P. -/
theorem parity_shift (T : Module.End K (Fock K)) (d : ℤ) (hT : ShiftsBy T d) :
    parity * T = ((-1 : K) ^ d.natAbs) • (T * parity) := by
  refine LinearMap.ext fun f => funext fun S' => ?_
  simp only [Module.End.mul_apply, parity_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [LinearMap.pi_apply_eq_sum_univ T f, LinearMap.pi_apply_eq_sum_univ T (parity f)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, parity_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : T (e S) S' = 0
  · have h' : T (fun j => if S = j then (1 : K) else 0) S' = 0 := h
    simp [h']
  · have := neg_one_pow_shift (K := K) _ _ _ (hT S S' h)
    rw [this]; ring

/-- Degree-preserving operators commute with P. -/
theorem parity_comm_of_degree (T : Module.End K (Fock K)) (hT : ShiftsBy T 0) :
    parity * T = T * parity := by
  simpa using parity_shift T 0 hT

/-- Degree ±1 operators anticommute with P. -/
theorem parity_anti_of_odd (T : Module.End K (Fock K)) (d : ℤ) (hd : d = 1 ∨ d = -1)
    (hT : ShiftsBy T d) : parity * T = -(T * parity) := by
  rw [parity_shift T d hT]
  rcases hd with rfl | rfl <;> norm_num <;> exact neg_one_smul K (T * parity)

/-- Creation operator a_i† = e_i ∧ ·, with an arbitrary sign function σ (the CAR /
Jordan–Wigner sign is one choice; the parity statement does not depend on it). -/
def creation (σ : State → K) (i : Fin 5) : Module.End K (Fock K) where
  toFun f S := if i ∈ S then σ S * f (S.erase i) else 0
  map_add' f g := by ext S; split_ifs <;> simp [mul_add, *]
  map_smul' c f := by ext S; split_ifs <;> simp [*]; ring

/-- Annihilation operator a_i (contraction with e_i), arbitrary sign function σ. -/
def annihilation (σ : State → K) (i : Fin 5) : Module.End K (Fock K) where
  toFun f S := if i ∈ S then 0 else σ S * f (insert i S)
  map_add' f g := by ext S; split_ifs <;> simp [mul_add, *]
  map_smul' c f := by ext S; split_ifs <;> simp [*]; ring

theorem creation_shift (σ : State → K) (i : Fin 5) : ShiftsBy (creation σ i) 1 := by
  intro S S' h
  simp only [creation, e, LinearMap.coe_mk, AddHom.coe_mk] at h
  split_ifs at h with h1 h2 <;> simp at h
  subst h2
  have := Finset.card_erase_add_one h1
  omega

theorem annihilation_shift (σ : State → K) (i : Fin 5) : ShiftsBy (annihilation σ i) (-1) := by
  intro S S' h
  simp only [annihilation, e, LinearMap.coe_mk, AddHom.coe_mk] at h
  split_ifs at h with h1 h2 <;> simp at h
  subst h2
  have := Finset.card_insert_of_notMem h1
  omega

/-- Every second-quantised bilinear lift dΓ(τ) = Σ τ_pq a_p† a_q commutes with P
(via `BilinearLift.commute_dGamma`). -/
theorem parity_commutes_dGamma (σc σa : State → K) (τ : Fin 5 → Fin 5 → K) :
    Commute parity
      (BilinearLift.dGamma (fun p => annihilation σa p) (fun p => creation σc p) τ) :=
  BilinearLift.commute_dGamma parity _ _
    (fun p => parity_anti_of_odd _ _ (Or.inr rfl) (annihilation_shift σa p))
    (fun p => parity_anti_of_odd _ _ (Or.inl rfl) (creation_shift σc p)) τ

/-- Even sector: the +1 eigenspace of P. -/
def evenSector : Submodule K (Fock K) := LinearMap.ker (parity - 1)
/-- Odd sector: the −1 eigenspace of P. -/
def oddSector : Submodule K (Fock K) := LinearMap.ker (parity + 1)

/-- In characteristic ≠ 2, the even sector is exactly the functions supported on even
monomials (Λ⁰ ⊕ Λ² ⊕ Λ⁴, the sixteen of §3). -/
theorem mem_evenSector [CharZero K] (f : Fock K) :
    f ∈ evenSector ↔ ∀ S : State, S.card % 2 = 1 → f S = 0 := by
  simp only [evenSector, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
    sub_eq_zero, funext_iff, parity_apply]
  refine ⟨fun h S hS => ?_, fun h S => ?_⟩
  · have := h S
    rw [(Nat.odd_iff.mpr hS).neg_one_pow] at this
    have h2 : (2 : K) * f S = 0 := by linear_combination -this
    simpa using h2
  · rcases Nat.mod_two_eq_zero_or_one S.card with h0 | h1
    · rw [(Nat.even_iff.mpr h0).neg_one_pow, one_mul]
    · rw [h S h1, mul_zero]

/-- The basis monomial e_S lies in the even sector exactly when |S| is even. -/
theorem e_mem_evenSector [CharZero K] (S : State) :
    (e S : Fock K) ∈ evenSector ↔ S.card % 2 = 0 := by
  rw [mem_evenSector]
  constructor
  · intro h
    by_contra hS
    have := h S (by omega)
    simp [e] at this
  · intro h T hT
    have : S ≠ T := by rintro rfl; omega
    simp [e, this]

/-- Any operator commuting with P preserves the even sector. -/
theorem preserves_evenSector (T : Module.End K (Fock K)) (hT : Commute parity T)
    (f : Fock K) (hf : f ∈ evenSector) : T f ∈ evenSector := by
  simp only [evenSector, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
    sub_eq_zero] at hf ⊢
  have := congrArg (fun g => g f) hT.eq
  simp only [Module.End.mul_apply, hf] at this
  exact this

/-- **L3 on Λ•V.** Let matter W be a P-stable subspace, invariant under a family D of
operators commuting with P (e.g. all bilinear lifts dΓ(τ)), and irreducible under D. Then W
lies wholly in the even sector or wholly in the odd sector. -/
theorem matter_one_sector (D : Set (Module.End K (Fock K)))
    (hD : ∀ d ∈ D, Commute parity d) (W : Submodule K (Fock K))
    (hPW : ∀ v ∈ W, parity v ∈ W) (hDW : ∀ d ∈ D, ∀ v ∈ W, d v ∈ W)
    (hirr : ∀ U : Submodule K (Fock K), U ≤ W → (∀ d ∈ D, ∀ v ∈ U, d v ∈ U) →
      U = ⊥ ∨ U = W) :
    W ≤ evenSector ∨ W ≤ oddSector := by
  have hinv : ∀ d ∈ D, ∀ v ∈ W ⊓ evenSector, d v ∈ W ⊓ evenSector := fun d hd v hv =>
    ⟨hDW d hd v hv.1, preserves_evenSector d (hD d hd) v hv.2⟩
  rcases hirr _ inf_le_left hinv with h | h
  · right
    intro v hv
    have hsum : v + parity v ∈ W ⊓ evenSector := by
      refine ⟨W.add_mem hv (hPW v hv), ?_⟩
      have := congrArg (fun g => g v) (parity_sq (K := K))
      simp only [Module.End.mul_apply, Module.End.one_apply] at this
      show (parity - 1 : Module.End K (Fock K)) (v + parity v) = 0
      rw [LinearMap.sub_apply, map_add, this, Module.End.one_apply]; abel
    rw [h, Submodule.mem_bot] at hsum
    simp only [oddSector, LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply]
    rw [add_comm]; exact hsum
  · left
    rw [← h]; exact inf_le_right

/-- Corollary with D = all bilinear lifts. -/
theorem matter_one_sector_dGamma (σc σa : State → K) (W : Submodule K (Fock K))
    (hPW : ∀ v ∈ W, parity v ∈ W)
    (hDW : ∀ τ : Fin 5 → Fin 5 → K, ∀ v ∈ W,
      BilinearLift.dGamma (fun p => annihilation σa p) (fun p => creation σc p) τ v ∈ W)
    (hirr : ∀ U : Submodule K (Fock K), U ≤ W →
      (∀ τ : Fin 5 → Fin 5 → K, ∀ v ∈ U,
        BilinearLift.dGamma (fun p => annihilation σa p) (fun p => creation σc p) τ v ∈ U) →
      U = ⊥ ∨ U = W) :
    W ≤ evenSector ∨ W ≤ oddSector := by
  refine matter_one_sector
    (Set.range fun τ : Fin 5 → Fin 5 → K => BilinearLift.dGamma (fun p => annihilation σa p)
      (fun p => creation σc p) τ) ?_ W hPW ?_ ?_
  · rintro _ ⟨τ, rfl⟩; exact parity_commutes_dGamma σc σa τ
  · rintro _ ⟨τ, rfl⟩; exact hDW τ
  · intro U hU hinv
    exact hirr U hU fun τ => hinv _ ⟨τ, rfl⟩

end Parity

/-! ## 6. Uniqueness of the Y direction -/

/-- Block of a mode: 0 for the 3-block, 1 for the 2-block. -/
def block : Fin 5 → Fin 2 := ![0, 0, 0, 1, 1]

/-- A matrix commuting with every elementary matrix E_ij inside a block (so with the whole
block-diagonal algebra gl(3) ⊕ gl(2)) and traceless is a multiple of Y: the traceless part of
the commutant of the 3 + 2 structure is one-dimensional. -/
theorem Y_unique (M : Matrix (Fin 5) (Fin 5) ℚ)
    (h : ∀ i j, block i = block j → M * Matrix.single i j 1 = Matrix.single i j 1 * M)
    (htr : M.trace = 0) : M = (2 * M 3 3) • Matrix.diagonal yq := by
  have off : ∀ i k, k ≠ i → M k i = 0 := by
    intro i k hki
    have := congrFun (congrFun (h i i rfl) k) i
    rw [Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne _ _ _ _ _ hki] at this
    simpa using this
  have dg : ∀ i j, block i = block j → M i i = M j j := by
    intro i j hb
    have := congrFun (congrFun (h i j hb) i) j
    rw [Matrix.mul_single_apply_same, Matrix.single_mul_apply_same] at this
    simpa using this
  have e01 := dg 0 1 rfl; have e02 := dg 0 2 rfl; have e34 := dg 3 4 rfl
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_five] at htr
  ext k l
  by_cases hkl : k = l
  · subst hkl
    fin_cases k <;> simp [yq] <;> linarith
  · rw [off l k hkl]
    simp [Matrix.diagonal_apply_ne _ hkl]

end ToE.ParitySector
