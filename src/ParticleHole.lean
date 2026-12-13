import Mathlib
import M1FromCarrier
import ParitySector

/-!
# Particle–hole reading of arena moves

`M1FromCarrier` derived the Fock-level M1 (the number operators invariant under every arena
move's flip are those of the support modes E, A) but reached the one-particle M1 only by
representing each move on ℂ⁵ as a phase. This file tests a route without that choice.

## Idea

On the Fock space a move with flip set `D` acts by `F_D : e_T ↦ e_{T ∆ D}`. Up to fermionic signs
this is the particle–hole transformation `a_i ↔ a_i†` for `i ∈ D`. Conjugating the second-quantised
one-particle operator `dΓ(h) = Σ h_pq a_p† a_q` by it leaves terms with `p, q` on the same side of
`D` number-preserving, and turns terms with exactly one of `p, q` in `D` into `a a` or `a† a†`,
which change particle number by two. The requirement tested here is:

  **move compatibility**: for every arena move, the flip-conjugate of `dΓ(h)` again preserves
  total particle number.

## What is proved

* `bil`, `dG`: the matrix of `a_p† a_q` and of `dΓ(h)` on the 32 basis states, with an arbitrary
  nonvanishing coefficient on each allowed entry (so any sign convention, CAR/Jordan–Wigner
  included). `toMatrix_parity_dGamma`: the repository's `BilinearLift.dGamma` over
  `ParitySector.creation`/`annihilation` is the instance `ε = σc S · σa (S \ {p})`.
* `numPres_iff_comm`: number preservation is commuting with `N = Σ N_i`.
  `flip_conj_apply`: conjugation by `F_D` relabels both indices by `∆ D`.
  `flipOp_mul_self`, `signedFlip_inv`: `F_D` is an involution and a signed flip `F_D · diag s`
  has inverse `diag s⁻¹ · F_D`. `numPres_signed_iff`: **signs do not matter**; conjugation by any
  signed flip is number-preserving iff conjugation by the bare flip is.
* `conj_numPres_iff` (main equivalence; also `particleHole_conj_numPres_iff` with the signed
  operator and `parity_dGamma_conj_numPres_iff` for the repository's `dΓ`): the flip-conjugate of
  `dΓ(h)` preserves number **iff** `h_ij = 0` whenever exactly one of `i, j` lies in `D`.
* Standard frame (`snapO Ω`, two distinct marks), carrier `occE` under `sameMarks`:
  - `support_not_moved`: E and A are in no flip set.
  - `moveCompatible_presType`: **one-particle M1 without a phase choice** — a move-compatible `h`
    has no support–dynamical elements (`PresType tRole h`).
    `moveCompatible_conserves_hypercharge`: if moreover `h` is skew-Hermitian it commutes with
    `diag yRole`.
  - `rMove_flips`, `sMove_flips`, `move_flipSets`: two explicit moves on every standard frame,
    with flip sets exactly `{R}` / `{R, F}` and `{C}` / `{C, F}` (F included iff `Ω = {a, b}`).
    `dynamical_separated`: any two distinct dynamical modes are separated by one of them.
  - `moveCompatible_iff_fine`: move compatibility holds **iff** every off-diagonal element of `h`
    touching a dynamical mode vanishes: `h` is an arbitrary 2×2 block on {E, A} plus a diagonal
    on R, C, F (for skew `h`: `u(2) ⊕ u(1) ⊕ u(1) ⊕ u(1)`).
  - `diag_conserved_iff`: a diagonal charge commutes with every move-compatible `h` iff
    `d_E = d_A`. `extra_conserved_charge`: the traceless `N_R − N_C` is such a charge and is not a
    multiple of `Y`. `admissible_not_compatible`: a skew, type-preserving generator mixing R and C
    is not move-compatible.

## Verdict

The one-particle M1 (type preservation between support and dynamical modes, hence conservation of
hypercharge for skew `h`) **is derived without the phase representation**: it follows from
requiring that every move's particle–hole flip keep `dΓ(h)` number-preserving, with the fermionic
signs provably irrelevant.

For M2 the same requirement is **too strong**. On every standard frame the moves separate R, C and
F from each other, so compatibility forces `h` to be diagonal on the dynamical modes. The dynamical
block does not stay a single `u(3)`: it splits into three `u(1)`s, the conserved diagonal charges
form the family `d_E = d_A` (four parameters, three traceless), and `Y` is no longer the unique
traceless conserved charge. Read as a premise, move compatibility gives M1 and refutes M2; it
cannot serve as the source of the `u(3) ⊕ u(2)` structure.
-/

open Matrix

namespace ToE.ParticleHole

open ToE.M1FromCarrier ToE.DegenerateGenerator ToE.SixConditions

/-- Fock basis states on the five carrier modes. -/
abbrev State := Finset (Fin 5)

/-! ## 1. Second quantisation with arbitrary nonvanishing signs -/

/-- The matrix of `a_p† a_q` on the Fock basis, with an arbitrary sign (or any coefficient)
`ε p q S T` on each nonzero entry. The entry `(S, T)` is allowed exactly when `q ∈ T`, `p ∈ S`
and `S \ {p} = T \ {q}`: `a_q` removes `q` from `T` and `a_p†` adds `p`. -/
def bil (ε : Fin 5 → Fin 5 → State → State → ℂ) (p q : Fin 5) : Matrix State State ℂ :=
  fun S T => if p ∈ S ∧ q ∈ T ∧ S.erase p = T.erase q then ε p q S T else 0

/-- The second-quantised one-particle operator `dΓ(h) = Σ h_pq a_p† a_q`. -/
def dG (ε : Fin 5 → Fin 5 → State → State → ℂ) (h : Matrix (Fin 5) (Fin 5) ℂ) :
    Matrix State State ℂ :=
  ∑ p, ∑ q, h p q • bil ε p q

theorem dG_apply (ε : Fin 5 → Fin 5 → State → State → ℂ) (h : Matrix (Fin 5) (Fin 5) ℂ)
    (S T : State) : dG ε h S T = ∑ p, ∑ q, h p q * bil ε p q S T := by
  simp [dG, Matrix.sum_apply]

theorem bil_single (ε : Fin 5 → Fin 5 → State → State → ℂ) (p q i j : Fin 5) :
    bil ε p q {i} {j} = if p = i ∧ q = j then ε p q {i} {j} else 0 := by
  unfold bil
  by_cases hp : p = i <;> by_cases hq : q = j <;> simp [hp, hq]

/-- The one-particle matrix element: `⟨i| dΓ(h) |j⟩ = h_ij ε`. -/
theorem dG_single (ε : Fin 5 → Fin 5 → State → State → ℂ) (h : Matrix (Fin 5) (Fin 5) ℂ)
    (i j : Fin 5) : dG ε h {i} {j} = h i j * ε i j {i} {j} := by
  rw [dG_apply, Fintype.sum_eq_single i, Fintype.sum_eq_single j]
  · rw [bil_single]; simp
  · intro q hq; rw [bil_single]; simp [hq]
  · intro p hp
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [bil_single]; simp [hp]

theorem dG_ne_zero {ε : Fin 5 → Fin 5 → State → State → ℂ} {h : Matrix (Fin 5) (Fin 5) ℂ}
    {S T : State} (hne : dG ε h S T ≠ 0) :
    ∃ p q, h p q ≠ 0 ∧ p ∈ S ∧ q ∈ T ∧ S.erase p = T.erase q := by
  rw [dG_apply] at hne
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  unfold bil at hq
  split_ifs at hq with hc
  · exact ⟨p, q, left_ne_zero_of_mul hq, hc⟩
  · simp at hq

/-- **The repository's `dΓ` is an instance.** The second-quantised lift of `BilinearLift`, built
from `ParitySector`'s creation and annihilation operators with sign functions `σc`, `σa`, has
matrix `dG ε h` with `ε p q S T = σc S * σa (S \ {p})`. -/
theorem toMatrix_parity_dGamma (σc σa : State → ℂ) (h : Matrix (Fin 5) (Fin 5) ℂ) :
    LinearMap.toMatrix' (BilinearLift.dGamma (fun p => ToE.ParitySector.annihilation σa p)
        (fun p => ToE.ParitySector.creation σc p) h) =
      dG (fun p _ S _ => σc S * σa (S.erase p)) h := by
  ext S T
  rw [dG_apply, LinearMap.toMatrix'_apply]
  unfold BilinearLift.dGamma
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, Module.End.mul_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  congr 1
  simp only [ToE.ParitySector.creation, ToE.ParitySector.annihilation, LinearMap.coe_mk,
    AddHom.coe_mk, bil, Pi.single_apply]
  by_cases hp : p ∈ S
  · by_cases hq : q ∈ S.erase p
    · have : ¬ (q ∈ T ∧ S.erase p = T.erase q) := by
        rintro ⟨-, h2⟩; rw [h2] at hq; simp at hq
      simp [hp, hq, this]
    · by_cases hT : insert q (S.erase p) = T
      · have h2 : q ∈ T ∧ S.erase p = T.erase q := by
          subst hT; exact ⟨Finset.mem_insert_self _ _, (Finset.erase_insert hq).symm⟩
        simp [hp, h2]
      · have h2 : ¬ (q ∈ T ∧ S.erase p = T.erase q) := by
          rintro ⟨h1, h2⟩; exact hT (by rw [h2, Finset.insert_erase h1])
        simp [hp, hq, hT, h2]
  · simp [hp]

/-! ## 2. Number preservation and the flip -/

/-- `X` preserves total particle number: no entry between states of different size. -/
def NumPres (X : Matrix State State ℂ) : Prop := ∀ S T : State, S.card ≠ T.card → X S T = 0

/-- The total number operator `N = Σ N_i`. -/
def totalNum : Matrix State State ℂ := diagonal (fun S => (S.card : ℂ))

theorem numPres_iff_comm (X : Matrix State State ℂ) :
    NumPres X ↔ X * totalNum = totalNum * X := by
  rw [totalNum, ToE.DegenerateGenerator.comm_diagonal_iff']
  simp only [NumPres, ne_eq, Nat.cast_inj]

theorem flipOp_mul_apply (D : State) (X : Matrix State State ℂ) (S T : State) :
    (flipOp D * X) S T = X (symmDiff S D) T := by
  rw [mul_apply]
  have key : ∀ a : State, (S = symmDiff a D) ↔ (symmDiff S D = a) := fun a => by
    constructor
    · rintro rfl; exact symmDiff_symmDiff_cancel_right D a
    · rintro rfl; exact (symmDiff_symmDiff_cancel_right D S).symm
  simp only [flipOp, permMat, key, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem mul_flipOp_apply (D : State) (X : Matrix State State ℂ) (S T : State) :
    (X * flipOp D) S T = X S (symmDiff T D) := by
  rw [mul_apply]
  simp only [flipOp, permMat, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- Conjugating by the flip relabels both indices by `∆ D`. -/
theorem flip_conj_apply (D : State) (X : Matrix State State ℂ) (S T : State) :
    (flipOp D * X * flipOp D) S T = X (symmDiff S D) (symmDiff T D) := by
  rw [mul_flipOp_apply, flipOp_mul_apply]

/-- The flip is an involution. -/
theorem flipOp_mul_self (D : State) : flipOp D * flipOp D = 1 := by
  ext S T
  rw [flipOp_mul_apply, one_apply]
  simp only [flipOp, permMat, (symmDiff_left_injective D).eq_iff]

/-- A signed flip `Θ = F_D · diag s` (any nonvanishing signs, e.g. the fermionic signs of the
particle–hole transformation) has inverse `diag s⁻¹ · F_D`. -/
theorem signedFlip_inv (D : State) (s : State → ℂ) (hs : ∀ S, s S ≠ 0) :
    (diagonal (fun S => (s S)⁻¹) * flipOp D) * (flipOp D * diagonal s) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (flipOp D), flipOp_mul_self, Matrix.one_mul,
    diagonal_mul_diagonal]
  simp only [inv_mul_cancel₀ (hs _)]
  rfl

/-- **Signs do not matter.** Conjugation by a signed flip is number-preserving iff conjugation
by the bare flip is. -/
theorem numPres_signed_iff (D : State) (s t : State → ℂ) (hs : ∀ S, s S ≠ 0)
    (ht : ∀ T, t T ≠ 0) (X : Matrix State State ℂ) :
    NumPres ((flipOp D * diagonal s) * X * (diagonal t * flipOp D)) ↔
      NumPres (flipOp D * X * flipOp D) := by
  have e : (flipOp D * diagonal s) * X * (diagonal t * flipOp D) =
      flipOp D * (diagonal s * X * diagonal t) * flipOp D := by
    simp only [Matrix.mul_assoc]
  rw [e]
  refine forall₂_congr fun S T => imp_congr_right fun _ => ?_
  rw [flip_conj_apply, flip_conj_apply, mul_diagonal, diagonal_mul]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact (mul_eq_zero.1 h).resolve_left (hs _)
    · exact absurd h (ht _)
  · intro h; rw [h]; ring

/-! ## 3. Flip-conjugate of `dΓ(h)` -/

/-- `h` does not mix `D` with its complement. -/
def BlockDiag (D : State) (h : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  ∀ i j, ¬ (i ∈ D ↔ j ∈ D) → h i j = 0

theorem card_symmDiff_add (A D : State) :
    (symmDiff A D).card + 2 * (A ∩ D).card = A.card + D.card := by
  have h1 : symmDiff A D = A \ D ∪ D \ A := rfl
  have h2 := Finset.card_union_of_disjoint (disjoint_sdiff_sdiff : Disjoint (A \ D) (D \ A))
  have h3 := Finset.card_sdiff_add_card_inter A D
  have h4 := Finset.card_sdiff_add_card_inter D A
  rw [Finset.inter_comm D A] at h4
  rw [h1, h2]
  omega

theorem card_inter_of_mem {S D : State} {p : Fin 5} (hp : p ∈ S) :
    (S ∩ D).card = ((S.erase p) ∩ D).card + if p ∈ D then 1 else 0 := by
  conv_lhs => rw [← Finset.insert_erase hp]
  split_ifs with h
  · rw [Finset.insert_inter_of_mem h, Finset.card_insert_of_notMem (by simp)]
  · rw [Finset.insert_inter_of_notMem h, add_zero]

/-- One hop `T → S` that moves a particle from `q` to `p`, with `p`, `q` on the same side of
`D`, keeps the size of the flipped states equal. -/
theorem card_flip_eq {S T D : State} {p q : Fin 5} (hp : p ∈ S) (hq : q ∈ T)
    (hU : S.erase p = T.erase q) (hD : p ∈ D ↔ q ∈ D) :
    (symmDiff S D).card = (symmDiff T D).card := by
  have h1 := card_symmDiff_add S D
  have h2 := card_symmDiff_add T D
  have h3 := card_inter_of_mem (D := D) hp
  have h4 := card_inter_of_mem (D := D) hq
  have h5 := Finset.card_erase_add_one hp
  have h6 := Finset.card_erase_add_one hq
  rw [hU] at h3 h5
  by_cases hpD : p ∈ D
  · have hqD := hD.1 hpD
    simp only [hpD, hqD, ite_true] at h3 h4
    omega
  · have hqD : q ∉ D := fun h => hpD (hD.2 h)
    simp only [hpD, hqD, ite_false] at h3 h4
    omega

theorem card_single_flip (i : Fin 5) (D : State) :
    (symmDiff {i} D).card + 2 * (if i ∈ D then 1 else 0) = 1 + D.card := by
  have := card_symmDiff_add {i} D
  split_ifs at * with hi
  · rw [Finset.singleton_inter_of_mem hi, Finset.card_singleton] at this; simpa using this
  · rw [Finset.singleton_inter_of_notMem hi, Finset.card_empty] at this; simpa using this

/-- **Main equivalence.** For nonvanishing signs, the flip-conjugate of `dΓ(h)` preserves particle
number iff `h` has no matrix element between a mode in `D` and a mode outside `D`. -/
theorem conj_numPres_iff (ε : Fin 5 → Fin 5 → State → State → ℂ)
    (hε : ∀ p q S T, ε p q S T ≠ 0) (D : State) (h : Matrix (Fin 5) (Fin 5) ℂ) :
    NumPres (flipOp D * dG ε h * flipOp D) ↔ BlockDiag D h := by
  constructor
  · intro hN i j hij
    have key := hN (symmDiff {i} D) (symmDiff {j} D) ?_
    · rw [flip_conj_apply, symmDiff_symmDiff_cancel_right, symmDiff_symmDiff_cancel_right,
        dG_single] at key
      exact (mul_eq_zero.1 key).resolve_right (hε _ _ _ _)
    · have a := card_single_flip i D
      have b := card_single_flip j D
      by_cases hi : i ∈ D
      · have hj : j ∉ D := fun hj => hij ⟨fun _ => hj, fun _ => hi⟩
        simp only [hi, hj, ite_true, ite_false] at a b
        omega
      · have hj : j ∈ D := by by_contra hj; exact hij ⟨fun h => absurd h hi, fun h => absurd h hj⟩
        simp only [hi, hj, ite_true, ite_false] at a b
        omega
  · intro hB S T hST
    rw [flip_conj_apply]
    by_contra hne
    obtain ⟨p, q, hpq, hp, hq, hU⟩ := dG_ne_zero hne
    apply hST
    have hD : (p ∈ D ↔ q ∈ D) := by
      by_contra hc; exact hpq (hB p q hc)
    have := card_flip_eq hp hq hU hD
    rwa [symmDiff_symmDiff_cancel_right, symmDiff_symmDiff_cancel_right] at this

/-- The same with the sign-corrected particle–hole operator `Θ = F_D · diag s` and its inverse. -/
theorem particleHole_conj_numPres_iff (ε : Fin 5 → Fin 5 → State → State → ℂ)
    (hε : ∀ p q S T, ε p q S T ≠ 0) (D : State) (s : State → ℂ) (hs : ∀ S, s S ≠ 0)
    (h : Matrix (Fin 5) (Fin 5) ℂ) :
    NumPres ((flipOp D * diagonal s) * dG ε h * (diagonal (fun S => (s S)⁻¹) * flipOp D)) ↔
      BlockDiag D h := by
  rw [numPres_signed_iff D s _ hs (fun S => inv_ne_zero (hs S)), conj_numPres_iff ε hε]

/-- The same for the repository's `dΓ` (`BilinearLift.dGamma` over `ParitySector`'s creation and
annihilation operators), for any nonvanishing sign functions. -/
theorem parity_dGamma_conj_numPres_iff (σc σa : State → ℂ) (hc : ∀ S, σc S ≠ 0)
    (ha : ∀ S, σa S ≠ 0) (D : State) (h : Matrix (Fin 5) (Fin 5) ℂ) :
    NumPres (flipOp D * LinearMap.toMatrix' (BilinearLift.dGamma
        (fun p => ToE.ParitySector.annihilation σa p) (fun p => ToE.ParitySector.creation σc p) h)
        * flipOp D) ↔ BlockDiag D h := by
  rw [toMatrix_parity_dGamma]
  exact conj_numPres_iff _ (fun p _ S _ => mul_ne_zero (hc S) (ha _)) D h

/-! ## 4. The existence carrier on a standard frame -/

section Frame

variable (Ω Λ : Type)

/-- `dΓ(h)` stays number-preserving under the flip of every arena move. -/
def MoveCompatible (ε : Fin 5 → Fin 5 → State → State → ℂ) (h : Matrix (Fin 5) (Fin 5) ℂ) :
    Prop :=
  ∀ r r' : Ω → Λ → Prop, sameMarks r r' →
    NumPres (flipOp (flipSet (occE Ω Λ) r r') * dG ε h * flipOp (flipSet (occE Ω Λ) r r'))

variable {Ω Λ}

theorem moveCompatible_iff (ε : Fin 5 → Fin 5 → State → State → ℂ)
    (hε : ∀ p q S T, ε p q S T ≠ 0) (h : Matrix (Fin 5) (Fin 5) ℂ) :
    MoveCompatible Ω Λ ε h ↔
      ∀ r r' : Ω → Λ → Prop, sameMarks r r' → BlockDiag (flipSet (occE Ω Λ) r r') h :=
  forall₂_congr fun _ _ => imp_congr_right fun _ => conj_numPres_iff ε hε _ h

/-- Support modes are never moved. -/
theorem support_not_moved (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m) (i : Fin 5)
    (hi : tRole i = .support) (r r' : Ω → Λ → Prop) (hr : sameMarks r r') :
    i ∉ flipSet (occE Ω Λ) r r' := by
  have := (carrier_occupation_M1 hO l m hlm i).2 hi r r' hr
  rw [flipSet, Finset.mem_symmDiff]
  tauto

theorem tRole_cases (k : Fin 5) : tRole k = .support ∨ tRole k = .dynamical := by
  cases tRole k <;> simp

/-- **One-particle M1 without a phase choice.** If `dΓ(h)` stays number-preserving under the flip
of every arena move, `h` preserves type (no support–dynamical matrix elements). -/
theorem moveCompatible_presType (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m)
    (ε : Fin 5 → Fin 5 → State → State → ℂ) (hε : ∀ p q S T, ε p q S T ≠ 0)
    (h : Matrix (Fin 5) (Fin 5) ℂ) (hc : MoveCompatible Ω Λ ε h) : PresType tRole h := by
  rw [moveCompatible_iff ε hε] at hc
  intro i j hij
  rcases tRole_cases i with hi | hi
  · have hj : tRole j = .dynamical := by
      rcases tRole_cases j with hj | hj
      · exact absurd (hi.trans hj.symm) hij
      · exact hj
    obtain ⟨r, r', hr, hjm⟩ := carrier_dynamical_moves hO l m hlm j hj
    exact hc r r' hr i j fun e => support_not_moved hO l m hlm i hi r r' hr (e.2 hjm)
  · have hj : tRole j = .support := by
      rcases tRole_cases j with hj | hj
      · exact hj
      · exact absurd (hi.trans hj.symm) hij
    obtain ⟨r, r', hr, him⟩ := carrier_dynamical_moves hO l m hlm i hi
    exact hc r r' hr i j fun e => support_not_moved hO l m hlm j hj r r' hr (e.1 him)

/-- **Hypercharge is conserved** by every skew-Hermitian move-compatible `h`. -/
theorem moveCompatible_conserves_hypercharge (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m)
    (ε : Fin 5 → Fin 5 → State → State → ℂ) (hε : ∀ p q S T, ε p q S T ≠ 0)
    (h : Matrix (Fin 5) (Fin 5) ℂ) (hskew : hᴴ = -h) (hc : MoveCompatible Ω Λ ε h) :
    diagonal yRole * h = h * diagonal yRole :=
  ((role_conserved_traceless_iff _).2 ⟨1, (one_smul _ _).symm⟩).1 h
    ⟨hskew, moveCompatible_presType hO l m hlm ε hε h hc⟩

/-! ### Explicit moves on any standard frame -/

/-- `a` alone on mark `l`. -/
def rA (a : Ω) (l : Λ) : Ω → Λ → Prop := fun x k => x = a ∧ k = l
/-- `a` and `b` both on mark `l`. -/
def rAB (a b : Ω) (l : Λ) : Ω → Λ → Prop := fun x k => (x = a ∨ x = b) ∧ k = l
/-- `a` on both marks `l`, `m`. -/
def sA (a : Ω) (l m : Λ) : Ω → Λ → Prop := fun x k => x = a ∧ (k = l ∨ k = m)
/-- `a` on `l`, `b` on `m`. -/
def sAB (a b : Ω) (l m : Λ) : Ω → Λ → Prop := fun x k => (x = a ∧ k = l) ∨ (x = b ∧ k = m)

theorem rMove_marks (a b : Ω) (l : Λ) : sameMarks (rA a l) (rAB a b l) := by
  intro k
  simp only [rA, rAB]
  constructor
  · rintro ⟨x, -, rfl⟩; exact ⟨a, Or.inl rfl, rfl⟩
  · rintro ⟨x, -, rfl⟩; exact ⟨a, rfl, rfl⟩

theorem sMove_marks (a b : Ω) (l m : Λ) : sameMarks (sA a l m) (sAB a b l m) := by
  intro k
  simp only [sA, sAB]
  constructor
  · rintro ⟨x, -, rfl | rfl⟩
    · exact ⟨a, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨b, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨x, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact ⟨a, rfl, Or.inl rfl⟩
    · exact ⟨a, rfl, Or.inr rfl⟩

/-- The `R`-move changes the occupation of R, never of C, and of F iff `Ω = {a, b}`. -/
theorem rMove_flips (a b : Ω) (hab : a ≠ b) (l : Λ) :
    (1 : Fin 5) ∈ flipSet (occE Ω Λ) (rA a l) (rAB a b l) ∧
    (3 : Fin 5) ∉ flipSet (occE Ω Λ) (rA a l) (rAB a b l) ∧
    ((4 : Fin 5) ∈ flipSet (occE Ω Λ) (rA a l) (rAB a b l) ↔ ∀ x, x = a ∨ x = b) := by
  simp only [mem_flipSet]
  have hR1 : snapR (rA a l) := by
    rintro x y k ⟨rfl, -⟩ ⟨rfl, -⟩; rfl
  have hR2 : ¬ snapR (rAB a b l) := fun h => hab (h a b l ⟨Or.inl rfl, rfl⟩ ⟨Or.inr rfl, rfl⟩)
  have hC1 : snapC (rA a l) := by rintro x k k' ⟨-, rfl⟩ ⟨-, rfl⟩; rfl
  have hC2 : snapC (rAB a b l) := by rintro x k k' ⟨-, rfl⟩ ⟨-, rfl⟩; rfl
  have hF1 : ¬ snapF (rA a l) := fun h => by
    obtain ⟨k, hk, -⟩ := h b; exact hab hk.symm
  have hF2 : snapF (rAB a b l) ↔ ∀ x, x = a ∨ x = b :=
    ⟨fun h x => (h x).choose_spec.1, fun h x => ⟨l, h x, rfl⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · show ¬ (¬ snapR _ ↔ ¬ snapR _); tauto
  · show ¬ ¬ (¬ snapC _ ↔ ¬ snapC _); tauto
  · show ¬ (¬ snapF _ ↔ ¬ snapF _) ↔ _; rw [← hF2]; tauto

/-- The `C`-move changes the occupation of C, never of R, and of F iff `Ω = {a, b}`. -/
theorem sMove_flips (a b : Ω) (hab : a ≠ b) (l m : Λ) (hlm : l ≠ m) :
    (3 : Fin 5) ∈ flipSet (occE Ω Λ) (sA a l m) (sAB a b l m) ∧
    (1 : Fin 5) ∉ flipSet (occE Ω Λ) (sA a l m) (sAB a b l m) ∧
    ((4 : Fin 5) ∈ flipSet (occE Ω Λ) (sA a l m) (sAB a b l m) ↔ ∀ x, x = a ∨ x = b) := by
  simp only [mem_flipSet]
  have hR1 : snapR (sA a l m) := by rintro x y k ⟨rfl, -⟩ ⟨rfl, -⟩; rfl
  have hR2 : snapR (sAB a b l m) := by
    rintro x y k (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · rfl
    · exact absurd h hlm
    · exact absurd h.symm hlm
    · rfl
  have hC1 : ¬ snapC (sA a l m) := fun h => hlm (h a l m ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩)
  have hC2 : snapC (sAB a b l m) := by
    rintro x k k' (⟨hx, rfl⟩ | ⟨hx, rfl⟩) (⟨hx', rfl⟩ | ⟨hx', rfl⟩)
    · rfl
    · exact absurd (hx.symm.trans hx') hab
    · exact absurd (hx'.symm.trans hx) hab
    · rfl
  have hF1 : ¬ snapF (sA a l m) := fun h => by
    obtain ⟨k, hk, -⟩ := h b; exact hab hk.symm
  have hF2 : snapF (sAB a b l m) ↔ ∀ x, x = a ∨ x = b := by
    constructor
    · intro h x
      obtain ⟨k, ⟨hx, -⟩ | ⟨hx, -⟩⟩ := h x
      · exact Or.inl hx
      · exact Or.inr hx
    · intro h x
      rcases h x with rfl | rfl
      · exact ⟨l, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨m, Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · show ¬ (¬ snapC _ ↔ ¬ snapC _); tauto
  · show ¬ ¬ (¬ snapR _ ↔ ¬ snapR _); tauto
  · show ¬ (¬ snapF _ ↔ ¬ snapF _) ↔ _; rw [← hF2]; tauto

open Classical in
/-- **The two move families' flip sets, exactly.** On every frame with `a ≠ b`, `l ≠ m`, the
`R`-move flips `{R}` or `{R, F}` and the `C`-move flips `{C}` or `{C, F}`, with F included iff
`Ω = {a, b}`. -/
theorem move_flipSets (a b : Ω) (hab : a ≠ b) (l m : Λ) (hlm : l ≠ m) :
    flipSet (occE Ω Λ) (rA a l) (rAB a b l) =
        (if ∀ x, x = a ∨ x = b then {1, 4} else {1}) ∧
    flipSet (occE Ω Λ) (sA a l m) (sAB a b l m) =
        (if ∀ x, x = a ∨ x = b then {3, 4} else {3}) := by
  have hO : snapO Ω := ⟨a, b, hab⟩
  have s0 : tRole 0 = .support := by decide
  have s2 : tRole 2 = .support := by decide
  obtain ⟨r1, r3, r4⟩ := rMove_flips a b hab l
  obtain ⟨c3, c1, c4⟩ := sMove_flips a b hab l m hlm
  have r0 := support_not_moved hO l m hlm 0 s0 _ _ (rMove_marks a b l)
  have r2 := support_not_moved hO l m hlm 2 s2 _ _ (rMove_marks a b l)
  have c0 := support_not_moved hO l m hlm 0 s0 _ _ (sMove_marks a b l m)
  have c2 := support_not_moved hO l m hlm 2 s2 _ _ (sMove_marks a b l m)
  constructor
  · ext k
    split_ifs with hP
    · fin_cases k <;> simp_all
    · fin_cases k <;> simp_all
  · ext k
    split_ifs with hP
    · fin_cases k <;> simp_all
    · fin_cases k <;> simp_all

/-- Any two distinct dynamical modes are separated by some arena move. -/
theorem dynamical_separated (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m) (i j : Fin 5) (hij : i ≠ j)
    (hi : tRole i = .dynamical) (hj : tRole j = .dynamical) :
    ∃ r r' : Ω → Λ → Prop, sameMarks r r' ∧
      ¬ (i ∈ flipSet (occE Ω Λ) r r' ↔ j ∈ flipSet (occE Ω Λ) r r') := by
  obtain ⟨a, b, hab⟩ := hO
  obtain ⟨r1, r3, r4⟩ := rMove_flips a b hab l
  obtain ⟨c3, c1, c4⟩ := sMove_flips a b hab l m hlm
  have hR := rMove_marks a b l
  have hS := sMove_marks a b l m
  have hdyn : ∀ k : Fin 5, tRole k = .dynamical → k = 1 ∨ k = 3 ∨ k = 4 := by decide
  by_cases hP : ∀ x, x = a ∨ x = b
  · have r4' := r4.2 hP
    have c4' := c4.2 hP
    rcases hdyn i hi with rfl | rfl | rfl <;> rcases hdyn j hj with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hij
        | (refine ⟨_, _, hR, ?_⟩; simp_all; done)
        | (refine ⟨_, _, hS, ?_⟩; simp_all)
  · have r4' : (4 : Fin 5) ∉ _ := fun h => hP (r4.1 h)
    have c4' : (4 : Fin 5) ∉ _ := fun h => hP (c4.1 h)
    rcases hdyn i hi with rfl | rfl | rfl <;> rcases hdyn j hj with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hij
        | (refine ⟨_, _, hR, ?_⟩; simp_all; done)
        | (refine ⟨_, _, hS, ?_⟩; simp_all)

/-- **Exact form of move compatibility on a standard frame.** `dΓ(h)` stays number-preserving
under every arena move's flip iff every off-diagonal element of `h` touching a dynamical mode
vanishes: `h` is a 2×2 block on the support modes {E, A} plus a diagonal on R, C, F. -/
theorem moveCompatible_iff_fine (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m)
    (ε : Fin 5 → Fin 5 → State → State → ℂ) (hε : ∀ p q S T, ε p q S T ≠ 0)
    (h : Matrix (Fin 5) (Fin 5) ℂ) :
    MoveCompatible Ω Λ ε h ↔
      ∀ i j, i ≠ j → (tRole i = .dynamical ∨ tRole j = .dynamical) → h i j = 0 := by
  constructor
  · intro hc i j hij hd
    by_cases hi : tRole i = .dynamical <;> by_cases hj : tRole j = .dynamical
    · obtain ⟨r, r', hr, hsep⟩ := dynamical_separated hO l m hlm i j hij hi hj
      exact (moveCompatible_iff ε hε h).1 hc r r' hr i j hsep
    all_goals
      refine moveCompatible_presType hO l m hlm ε hε h hc i j fun e => ?_
      rcases tRole_cases i with h1 | h1 <;> rcases tRole_cases j with h2 | h2 <;>
        simp_all
  · intro hz
    rw [moveCompatible_iff ε hε]
    intro r r' hr i j hsep
    have hne : i ≠ j := by rintro rfl; exact hsep Iff.rfl
    apply hz i j hne
    by_cases hi : i ∈ flipSet (occE Ω Λ) r r'
    · left
      rcases tRole_cases i with h1 | h1
      · exact absurd hi (support_not_moved hO l m hlm i h1 r r' hr)
      · exact h1
    · right
      have hj : j ∈ flipSet (occE Ω Λ) r r' := by tauto
      rcases tRole_cases j with h1 | h1
      · exact absurd hj (support_not_moved hO l m hlm j h1 r r' hr)
      · exact h1

/-! ### M2: the dynamical block splits completely -/

/-- **Conserved diagonal charges.** On a standard frame, a diagonal charge `diag d` commutes with
every move-compatible `h` iff `d_E = d_A`; the values on R, C, F are unconstrained. -/
theorem diag_conserved_iff (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m)
    (ε : Fin 5 → Fin 5 → State → State → ℂ) (hε : ∀ p q S T, ε p q S T ≠ 0) (d : Fin 5 → ℂ) :
    (∀ h, MoveCompatible Ω Λ ε h → h * diagonal d = diagonal d * h) ↔ d 0 = d 2 := by
  constructor
  · intro H
    by_contra hd
    let h₀ : Matrix (Fin 5) (Fin 5) ℂ := fun i j => if i = 0 ∧ j = 2 then 1 else 0
    have hc : MoveCompatible Ω Λ ε h₀ := by
      rw [moveCompatible_iff_fine hO l m hlm ε hε]
      intro i j hij hd'
      simp only [h₀]
      split_ifs with h02
      · obtain ⟨rfl, rfl⟩ := h02
        revert hd'; decide
      · rfl
    have := (ToE.DegenerateGenerator.comm_diagonal_iff' d h₀).1 (H h₀ hc) 0 2 hd
    simp [h₀] at this
  · intro hd h hc
    rw [ToE.DegenerateGenerator.comm_diagonal_iff']
    intro i j hij
    refine (moveCompatible_iff_fine hO l m hlm ε hε h).1 hc i j (fun e => hij (e ▸ rfl)) ?_
    by_contra hs
    push Not at hs
    have hsup : ∀ k : Fin 5, tRole k ≠ .dynamical → k = 0 ∨ k = 2 := by decide
    rcases hsup i hs.1 with rfl | rfl <;> rcases hsup j hs.2 with rfl | rfl <;>
      simp_all [eq_comm]

/-- **Hypercharge is not the unique conserved charge under flip compatibility.** The traceless
charge `N_R − N_C` is conserved by every move-compatible `h` and is not a multiple of `Y`. -/
theorem extra_conserved_charge (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m)
    (ε : Fin 5 → Fin 5 → State → State → ℂ) (hε : ∀ p q S T, ε p q S T ≠ 0) :
    let X : Matrix (Fin 5) (Fin 5) ℂ := diagonal ![0, 1, 0, -1, 0]
    X.trace = 0 ∧ (∀ s : ℂ, X ≠ s • diagonal yRole) ∧
      ∀ h, MoveCompatible Ω Λ ε h → h * X = X * h := by
  intro X
  refine ⟨?_, ?_, fun h hc => (diag_conserved_iff hO l m hlm ε hε _).2 (by simp) h hc⟩
  · simp [X, trace_diagonal, Fin.sum_univ_five]
  · intro s hs
    have h0 := congrFun (congrFun hs 0) 0
    have h1 := congrFun (congrFun hs 1) 1
    simp [X, yRole] at h0 h1
    simp_all

/-- **Flip compatibility is strictly finer than type preservation.** A skew-Hermitian,
type-preserving generator mixing R and C is not move-compatible. -/
theorem admissible_not_compatible (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m)
    (ε : Fin 5 → Fin 5 → State → State → ℂ) (hε : ∀ p q S T, ε p q S T ≠ 0) :
    ∃ h : Matrix (Fin 5) (Fin 5) ℂ, Admissible tRole h ∧ ¬ MoveCompatible Ω Λ ε h := by
  let h₀ : Matrix (Fin 5) (Fin 5) ℂ :=
    !![0, 0, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 0; 0, -1, 0, 0, 0; 0, 0, 0, 0, 0]
  refine ⟨h₀, ⟨?_, ?_⟩, fun hc => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h₀, conjTranspose_apply]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | (exact (hij (by decide)).elim)
        | simp [h₀]
  · have := (moveCompatible_iff_fine hO l m hlm ε hε h₀).1 hc 1 3 (by decide) (Or.inl (by decide))
    simp [h₀] at this

end Frame

end ToE.ParticleHole
