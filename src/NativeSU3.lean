import Mathlib
import BurdenSign
import TauHistory

/-!
# Can SU(3) arise natively, from something other than the roles R, C, F?

The roles R, C, F are natively told apart (`CompatibilityLevels`, `NativeMetric`), so they are not
taken as colour states here. This file fixes a criterion first and then tests the native
structures of the chain against it.

## The criterion (`YieldsSU3`)

A *native SU(3)* is a carrier of dimension 3 with a native class of transformations, namely the
automorphisms of all the native structure present on it (forms, constraints, dynamics), such that
in some frame (an identification `S : ℂ³ → carrier` with left inverse `Sinv`) every special unitary
matrix is carried into the class. Nothing is coarsened by hand: the class is what the native
structure gives. For a real carrier the complexified transformations are real matrices; the
compact real form of `SL(3, ℂ)` is SU(3) itself, and what a real 3-dimensional carrier can carry is
at most `SO(3)` (the real points of SU(3)). `real_not_yields` shows that a class of real matrices
never satisfies the criterion, in any complex frame (the trace of `diag(i, i, -1)` is not real).

## Results (all proved here)

1. **Labelled carriers: the monomial obstruction.** `MapsLines` (every basis line goes to a basis
   line), `mapsLines_mul`, `mapsLines_inv`, `mapsLines_perm`: invertible line-mapping matrices form
   a group and act through a permutation of the labels times phases. `monomial_obstruction`: on a
   carrier `ℂ^X` with three natively distinguishable labels, if every native transformation is
   invertible and line-mapping, the class does not yield SU(3) in any frame. Proof: sixth powers
   of line-mapping maps are diagonal (`pow_six_diag`), so they commute; the sixth powers of the
   rational rotations `U0`, `V0` of SU(3) do not (`pow_six_noncomm`). This covers every carrier
   built from native labels: roles, possibilities, marks, families.
2. **The isotropy route (product form `M ↦ U M Vᵀ`, independent relabelling of possibilities and
   marks).**
   * `isoAffine_iff` (any `n`): such a map preserves the burden `Σ M²` and the affine closure
     constraints (rows and columns sum to one) iff it equals `M ↦ U' M V'ᵀ` with `U'`, `V'`
     orthogonal and fixing `𝟙`; `fixOnes_sumZero`: these act on the sum-zero complement of `𝟙`,
     so the group is `O(n-1) × O(n-1)`. Over ℝ this never yields SU(3) (`real_not_yields`).
   * `complexified_isotropy` (`n = 4`, any `RCLike` field): the Hadamard embedding
     `emb W = H (1 ⊕ W) H` is injective and multiplicative (`emb_injective`, `emb_mul`), sends
     unitary to unitary (`emb_unitary`) and fixes `𝟙` on both sides; so if the burden is read as
     the Hermitian form `tr(Mᴴ M)` on complex matrices, `U(3) × U(3)` (hence SU(3)) acts
     faithfully, preserving burden and constraints. Over ℝ the same gives `O(3) × O(3)`.
   * The cone. `stabK_vertex`, `stabK_determined`, `stabK_finite`: every linear burden isometry
     mapping the doubly stochastic set `K` into itself sends vertices to vertices and is fixed on
     `K` by that, so these actions form a finite set. `cone_breaks`: an explicit
     `emb rotR` (`n = 4`) preserves burden and affine constraints but sends the identity
     registration out of `K`.
3. **The ℤ3 route on the cycle space.** `cycle_commutant_abelian`: matrices commuting with the
   minimal lasting coupling `D = S - Sᵀ` of a three-cycle are circulant
   (`comm_dcyc_shift`, `comm_shift_circulant`, via `2S = D² + D + 2`) and commute with each other;
   `replay_comm_dcyc`: the replay lies in the same abelian commutant. `cycle_not_yields`.
4. **The lasting coupling on the whole spine space `E 3`: a native ℂ³.** For the three-cycle
   `σ = finRotate 3`, `tau_offset` shows the repository's coupling `tauC σ` (= `SpineJoin.tau σ`)
   acts in offset coordinates `G i k = x (i, i + k)` as `G ↦ D G`: the σ × σ orbits are the three
   offsets, each a copy of the cycle. On the range of the coupling, `J = D/√3` satisfies
   `J² = -1` (`jc_jc`), a complex structure supplied by the dynamics, not assumed. `act W` lets a
   complex 3 × 3 matrix act there (identity on the kernel): `act_mul`, `act_one`,
   `act_injective` (a faithful action of `GL₃(ℂ)`), `act_comm` (commutes with the coupling),
   `act_burden` (unitary `W` preserve the burden); on `E 3` itself `spineAct_tau`,
   `spineAct_burden`. `tau_yields`: **burden plus the lasting coupling yield SU(3)**, with no
   complexification premise.
5. **The closure constraints break it.** `preservesRows_iff`: `act W` preserves the row
   constraint of `K` iff `Wᵀ` fixes the complex line of the all-ones offset vector (the
   stabiliser of a line, `U(1) × U(2)` on unitary `W`). `no_common_eigvec`: no line is fixed by
   all of SU(3). `tau_constrained_not_yields`: burden + coupling + the row constraint do not yield
   SU(3), in any frame.

## Where ℂ enters

The repository's continuous state spaces are real (`SpineJoin.E n`, Euclidean over ℝ). ℂ enters
by premise in the matter layer: the carrier ℂ⁵ and the CAR/Fock modes (`CarrierSymmetry`,
`FockMatter`, `CompatibilityLevels`), and L5 / P1 in `PREMISES.md` (complex amplitudes are
selected among ℝ, ℂ, ℍ by the parameter form of local tomography, `local_tomography_selects_complex`,
while local tomography itself stays an open principle P4). The isotropy route needs that premise
(2, second item). The τσ route does not: there `J` is built from the coupling (4).

## Verdict

* Labelled carriers: no (1, proved, any frame).
* Burden isotropy with closure constraints: `O(n-1) × O(n-1)` over ℝ, no SU(3) (proved); a 3-dim
  carrier exactly at `n = 4`; with the Hermitian (complexification) premise `U(3) × U(3)`, which
  contains SU(3) (proved); the cone reduces the action on `K` to a finite set (proved).
* ℤ3 on the cycle space: abelian, no (proved).
* Burden + lasting coupling of a three-cycle on `E 3`: **yes**, U(3) with a native complex
  structure (proved), but only while the closure constraints are left out: the row constraint
  cuts it to the stabiliser of a line (proved) and the cone to a finite set (proved).
So with all the native structure present (labels or constraints or cone), no candidate yields
SU(3). SU(3) appears exactly on the linear span with the constraints dropped (τσ route), or with
the constraints kept and complexification assumed (isotropy route, `n = 4`). The τσ route also
needs a non-involutive relative permutation σ, which the six do not supply
(`SpineInterface`: it is extra data).

Computed, not proved here: that the full burden isometry group commuting with the coupling on
`E 3` is `O(3) × U(3)` (kernel × range), and that the row and column constraints each leave
exactly the 5-dimensional `u(1) ⊕ u(2)`; that for an order-3 σ with `f` fixed points the range of
the coupling is `ℂ^m` with `m = (n² - f²)/3` (so `n = 3`, `f = 0` is the only case with `m = 3`;
`n = 4`, `f = 1` gives `ℂ⁵`).
-/

namespace ToE.NativeSU3

open Matrix

/-! ## 1. Monomial obstruction -/

section Monomial

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Column `j` of `A` is supported on the single row `f j`. -/
def SuppBy (f : X → X) (A : Matrix X X ℂ) : Prop := ∀ k j, k ≠ f j → A k j = 0

/-- `A` maps every basis line to a basis line. -/
def MapsLines (A : Matrix X X ℂ) : Prop := ∀ j, ∃ i, ∀ k, k ≠ i → A k j = 0

omit [DecidableEq X] in
theorem mul_apply_suppBy {g : X → X} {A B : Matrix X X ℂ} (hB : SuppBy g B) (k j : X) :
    (A * B) k j = A k (g j) * B (g j) j := by
  rw [mul_apply]
  refine Finset.sum_eq_single (g j) (fun l _ hl => by rw [hB l j hl, mul_zero]) (by simp)

omit [DecidableEq X] in
theorem suppBy_mul {f g : X → X} {A B : Matrix X X ℂ} (hA : SuppBy f A) (hB : SuppBy g B) :
    SuppBy (f ∘ g) (A * B) := by
  intro k j hk
  rw [mul_apply_suppBy hB, hA k (g j) hk, zero_mul]

omit [Fintype X] in
theorem suppBy_one : SuppBy id (1 : Matrix X X ℂ) := fun _ _ hk => one_apply_ne hk

theorem suppBy_pow (σ : Equiv.Perm X) {A : Matrix X X ℂ} (hA : SuppBy σ A) (m : ℕ) :
    SuppBy ⇑(σ ^ m) (A ^ m) := by
  induction m with
  | zero => simpa using (suppBy_one (X := X))
  | succ m ih =>
    rw [pow_succ, pow_succ, Equiv.Perm.coe_mul]
    exact suppBy_mul ih hA

theorem suppBy_id_comm {A B : Matrix X X ℂ} (hA : SuppBy id A) (hB : SuppBy id B) :
    A * B = B * A := by
  ext k j
  rw [mul_apply_suppBy hB, mul_apply_suppBy hA]
  by_cases h : k = j
  · subst h; simp [mul_comm]
  · simp [hA k j h, hB k j h]

omit [Fintype X] [DecidableEq X] in
theorem mapsLines_of_suppBy {f : X → X} {A : Matrix X X ℂ} (h : SuppBy f A) : MapsLines A :=
  fun j => ⟨f j, fun k hk => h k j hk⟩

omit [Fintype X] [DecidableEq X] in
theorem suppBy_choose {A : Matrix X X ℂ} (hA : MapsLines A) :
    SuppBy (fun j => Classical.choose (hA j)) A :=
  fun k j hk => Classical.choose_spec (hA j) k hk

/-- An invertible matrix mapping lines to lines does so through a permutation. -/
theorem mapsLines_perm {A B : Matrix X X ℂ} (hA : MapsLines A) (hB : B * A = 1) :
    ∃ σ : Equiv.Perm X, SuppBy σ A ∧ ∀ j, A (σ j) j ≠ 0 ∧ ∀ k, k ≠ j → B k (σ j) = 0 := by
  set f : X → X := fun j => Classical.choose (hA j) with hf
  have hs : SuppBy f A := suppBy_choose hA
  have hBA : ∀ k j, B k (f j) * A (f j) j = if k = j then 1 else 0 := fun k j => by
    rw [← mul_apply_suppBy hs, hB, one_apply]
  have hd : ∀ j, B j (f j) * A (f j) j = 1 := fun j => by simpa using hBA j j
  have hnz : ∀ j, A (f j) j ≠ 0 := fun j h => by simpa [h] using hd j
  have hinj : Function.Injective f := by
    intro j j' hjj
    by_contra hne
    have h1 := hBA j j'
    simp only [hne, ↓reduceIte, ← hjj] at h1
    have h2 : B j (f j) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd (hjj ▸ h) (hnz j')
    simpa [h2] using hd j
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.1 hinj
  refine ⟨Equiv.ofBijective f hbij, hs, fun j => ⟨hnz j, fun k hk => ?_⟩⟩
  have h1 := hBA k j
  simp only [hk, ↓reduceIte] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact h
  · exact absurd h (hnz j)

omit [DecidableEq X] in
/-- Line-mapping maps are closed under products. -/
theorem mapsLines_mul {A B : Matrix X X ℂ} (hA : MapsLines A) (hB : MapsLines B) :
    MapsLines (A * B) :=
  mapsLines_of_suppBy (suppBy_mul (suppBy_choose hA) (suppBy_choose hB))

/-- The inverse of an invertible line-mapping map maps lines to lines. -/
theorem mapsLines_inv {A B : Matrix X X ℂ} (hA : MapsLines A) (hB : B * A = 1) :
    MapsLines B := by
  obtain ⟨σ, -, h⟩ := mapsLines_perm hA hB
  intro i
  obtain ⟨j, rfl⟩ := σ.surjective i
  exact ⟨j, fun k hk => (h j).2 k hk⟩

end Monomial


/-- Rotation about the third axis with cosine `c`, sine `s`. -/
def rz (c s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![c, -s, 0; s, c, 0; 0, 0, 1]
/-- Rotation about the first axis. -/
def rx (c s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, c, -s; 0, s, c]

theorem rz_mul (a b c d : ℂ) : rz a b * rz c d = rz (a * c - b * d) (a * d + b * c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rz, mul_apply, Fin.sum_univ_three] <;> ring

theorem rx_mul (a b c d : ℂ) : rx a b * rx c d = rx (a * c - b * d) (a * d + b * c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rx, mul_apply, Fin.sum_univ_three] <;> ring

theorem rz_mem (c s : ℂ) (hc : (starRingEnd ℂ) c = c) (hs : (starRingEnd ℂ) s = s) (h : c * c + s * s = 1) :
    rz c s ∈ specialUnitaryGroup (Fin 3) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rz, mul_apply, Fin.sum_univ_three, star_eq_conjTranspose, conjTranspose_apply, hc, hs] <;>
      first | linear_combination h | linear_combination
  · show (rz c s).det = 1
    rw [det_fin_three]; simp [rz]; linear_combination h

theorem rx_mem (c s : ℂ) (hc : (starRingEnd ℂ) c = c) (hs : (starRingEnd ℂ) s = s) (h : c * c + s * s = 1) :
    rx c s ∈ specialUnitaryGroup (Fin 3) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rx, mul_apply, Fin.sum_univ_three, star_eq_conjTranspose, conjTranspose_apply, hc, hs] <;>
      first | linear_combination h | linear_combination
  · show (rx c s).det = 1
    rw [det_fin_three]; simp [rx]; linear_combination h

/-- The rational rotation with cosine 3/5 about the third axis. -/
noncomputable def U0 : Matrix (Fin 3) (Fin 3) ℂ := rz (3 / 5) (4 / 5)
/-- The rational rotation with cosine 3/5 about the first axis. -/
noncomputable def V0 : Matrix (Fin 3) (Fin 3) ℂ := rx (3 / 5) (4 / 5)

theorem star_ratC (q : ℚ) : star (q : ℂ) = q := by simp

theorem U0_mem : U0 ∈ specialUnitaryGroup (Fin 3) ℂ :=
  rz_mem _ _ (by rw [map_div₀, map_ofNat, map_ofNat]) (by rw [map_div₀, map_ofNat, map_ofNat]) (by norm_num)

theorem V0_mem : V0 ∈ specialUnitaryGroup (Fin 3) ℂ :=
  rx_mem _ _ (by rw [map_div₀, map_ofNat, map_ofNat]) (by rw [map_div₀, map_ofNat, map_ofNat]) (by norm_num)

theorem U0_pow_six : U0 ^ 6 = rz (11753 / 15625) (-10296 / 15625) := by
  simp only [U0, pow_succ, pow_zero, Matrix.one_mul, rz_mul]
  congr 1 <;> norm_num

theorem V0_pow_six : V0 ^ 6 = rx (11753 / 15625) (-10296 / 15625) := by
  simp only [V0, pow_succ, pow_zero, Matrix.one_mul, rx_mul]
  congr 1 <;> norm_num

theorem rz_rx_ne (c s c' s' : ℂ) (h : s * s' ≠ 0) : rz c s * rx c' s' ≠ rx c' s' * rz c s := by
  intro e
  have := congrFun (congrFun e 0) 2
  simp [rz, rx, mul_apply, Fin.sum_univ_three] at this
  exact h (mul_eq_zero.2 this)

/-- The sixth powers of `U0` and `V0` do not commute. -/
theorem pow_six_noncomm : U0 ^ 6 * V0 ^ 6 ≠ V0 ^ 6 * U0 ^ 6 := by
  rw [U0_pow_six, V0_pow_six]
  exact rz_rx_ne _ _ _ _ (by norm_num)

theorem U0_V0_noncomm : U0 * V0 ≠ V0 * U0 := by
  exact rz_rx_ne _ _ _ _ (by norm_num)

/-- `diag(i, i, -1)`: special unitary with non-real trace. -/
def Dz : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![Complex.I, Complex.I, -1]

theorem Dz_mem : Dz ∈ specialUnitaryGroup (Fin 3) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff, Dz, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; ext i; fin_cases i <;> simp
  · show Dz.det = 1
    simp [Dz, det_diagonal, Fin.prod_univ_three]

theorem Dz_trace_im : (trace Dz).im = 2 := by
  simp [Dz, trace, Fin.sum_univ_three]; norm_num


/-! ## Frames and the main obstruction -/

section Frames

variable {Y : Type*} [Fintype Y]

theorem conj_mul (S : Matrix Y (Fin 3) ℂ) (Sinv : Matrix (Fin 3) Y ℂ) (hS : Sinv * S = 1)
    (A B : Matrix (Fin 3) (Fin 3) ℂ) : S * A * Sinv * (S * B * Sinv) = S * (A * B) * Sinv := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Sinv S, hS, Matrix.one_mul]

theorem conj_pow [DecidableEq Y] (S : Matrix Y (Fin 3) ℂ) (Sinv : Matrix (Fin 3) Y ℂ) (hS : Sinv * S = 1)
    (U : Matrix (Fin 3) (Fin 3) ℂ) (m : ℕ) :
    (S * U * Sinv) ^ (m + 1) = S * U ^ (m + 1) * Sinv := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, conj_mul S Sinv hS, ← pow_succ]

theorem conj_cancel (S : Matrix Y (Fin 3) ℂ) (Sinv : Matrix (Fin 3) Y ℂ) (hS : Sinv * S = 1)
    {A B : Matrix (Fin 3) (Fin 3) ℂ} (h : S * A * Sinv = S * B * Sinv) : A = B := by
  have := congrArg (fun Z => Sinv * Z * S) h
  simp only [Matrix.mul_assoc] at this
  simpa [← Matrix.mul_assoc Sinv S, hS] using this

/-- **The criterion (complex carriers).** A carrier `Y → ℂ` of dimension 3 with a native class `G`
of transformations (the automorphisms of all native structure present on it) yields SU(3) when
some frame, an identification `S : ℂ³ → ℂ^Y` with left inverse `Sinv`, carries every special
unitary matrix into `G`. No coarsening is imposed: `G` is whatever the native structure gives. -/
def YieldsSU3 (G : Set (Matrix Y Y ℂ)) : Prop :=
  Fintype.card Y = 3 ∧ ∃ (S : Matrix Y (Fin 3) ℂ) (Sinv : Matrix (Fin 3) Y ℂ),
    Sinv * S = 1 ∧ ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, S * U * Sinv ∈ G

/-- Any class of pairwise commuting transformations fails the criterion, in every frame. -/
theorem commuting_not_yields (G : Set (Matrix Y Y ℂ)) (hG : ∀ g ∈ G, ∀ h ∈ G, g * h = h * g) :
    ¬ YieldsSU3 G := by
  rintro ⟨-, S, Sinv, hS, hall⟩
  have h := hG _ (hall U0 U0_mem) _ (hall V0 V0_mem)
  rw [conj_mul S Sinv hS, conj_mul S Sinv hS] at h
  exact U0_V0_noncomm (conj_cancel S Sinv hS h)

/-- **Real carriers.** A class of transformations all of which are real matrices (the
complexification of a real carrier with no complex structure of its own) fails the criterion in
every complex frame: the trace of `diag(i, i, -1)` is not real, and the trace is frame-invariant. -/
theorem real_not_yields (G : Set (Matrix Y Y ℂ))
    (hG : ∀ g ∈ G, ∃ R : Matrix Y Y ℝ, g = R.map (↑)) : ¬ YieldsSU3 G := by
  rintro ⟨-, S, Sinv, hS, hall⟩
  obtain ⟨R, hR⟩ := hG _ (hall Dz Dz_mem)
  have htr : trace (S * Dz * Sinv) = trace Dz := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hS, Matrix.one_mul]
  have him : (trace (R.map ((↑) : ℝ → ℂ))).im = 0 := by
    simp [trace, Complex.im_sum]
  rw [← hR, htr, Dz_trace_im] at him
  norm_num at him

end Frames

/-! ## The monomial obstruction for labelled carriers -/

section MonomialMain

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem pow_six_diag (hX : Fintype.card X = 3) {A B : Matrix X X ℂ} (hA : MapsLines A)
    (hB : B * A = 1) : SuppBy id (A ^ 6) := by
  obtain ⟨σ, hσ, -⟩ := mapsLines_perm hA hB
  have h6 : σ ^ 6 = 1 := by
    have := pow_card_eq_one (x := σ)
    rwa [Fintype.card_perm, hX] at this
  have := suppBy_pow σ hσ 6
  rwa [h6, Equiv.Perm.coe_one] at this

/-- **Monomial obstruction.** On a carrier `ℂ^X` with three natively distinguishable labels, if
every native transformation is invertible and maps basis lines to basis lines, the native class
does not yield SU(3), in any frame whatever. (Sixth powers of line-mapping maps are diagonal,
hence commute; the sixth powers of two rational rotations in SU(3) do not.) -/
theorem monomial_obstruction (G : Set (Matrix X X ℂ))
    (hG : ∀ g ∈ G, MapsLines g ∧ ∃ h, h * g = 1) : ¬ YieldsSU3 G := by
  rintro ⟨hX, S, Sinv, hS, hall⟩
  have key : ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, SuppBy id ((S * U * Sinv) ^ 6) := by
    intro U hU
    obtain ⟨hl, h, hh⟩ := hG _ (hall U hU)
    exact pow_six_diag hX hl hh
  have hc := suppBy_id_comm (key U0 U0_mem) (key V0 V0_mem)
  rw [conj_pow S Sinv hS U0 5, conj_pow S Sinv hS V0 5, conj_mul S Sinv hS,
    conj_mul S Sinv hS] at hc
  exact pow_six_noncomm (conj_cancel S Sinv hS hc)

end MonomialMain

/-! ## The minimal lasting dynamics on its cycle space -/

section Cycle

/-- The cyclic shift on three cycle positions, `(S g) i = g (i - 1)`. -/
def shift3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- The minimal lasting coupling on its cycle space, `D = S - Sᵀ`. -/
def dcyc : Matrix (Fin 3) (Fin 3) ℂ := !![0, -1, 1; 1, 0, -1; -1, 1, 0]

theorem dcyc_eq : dcyc = shift3 - shift3ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dcyc, shift3]

/-- The shift is a polynomial in the coupling: `2 S = D² + D + 2`. -/
theorem shift_poly : (2 : ℂ) • shift3 = dcyc * dcyc + dcyc + (2 : ℂ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dcyc, shift3] <;>
    norm_num

theorem comm_dcyc_shift {A : Matrix (Fin 3) (Fin 3) ℂ} (h : A * dcyc = dcyc * A) :
    A * shift3 = shift3 * A := by
  have hc : Commute A dcyc := h
  have h2 : Commute A ((2 : ℂ) • shift3) := by
    rw [shift_poly]
    exact ((hc.mul_right hc).add_right hc).add_right ((Commute.one_right A).smul_right 2)
  have h3 := h2.eq
  rw [Matrix.mul_smul, Matrix.smul_mul] at h3
  exact smul_right_injective _ two_ne_zero h3

/-- The commutant of the shift is the circulant matrices. -/
theorem comm_shift_circulant {A : Matrix (Fin 3) (Fin 3) ℂ} (h : A * shift3 = shift3 * A) :
    A = Matrix.of fun i j => A 0 (j - i) := by
  have e : ∀ i j, (A * shift3) i j = (shift3 * A) i j := fun i j => by rw [h]
  have e00 := e 0 0; have e01 := e 0 1; have e02 := e 0 2
  have e10 := e 1 0; have e11 := e 1 1; have e12 := e 1 2
  have e20 := e 2 0; have e21 := e 2 1; have e22 := e 2 2
  simp [shift3, mul_apply, Fin.sum_univ_three] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> grind

theorem circulant_comm (a b : Fin 3 → ℂ) :
    (Matrix.of fun i j => a (j - i)) * (Matrix.of fun i j => b (j - i)) =
      (Matrix.of fun i j => b (j - i)) * (Matrix.of fun i j => a (j - i)) := by
  have e1 : (-1 : Fin 3) = 2 := rfl
  have e2 : (-2 : Fin 3) = 1 := rfl
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three, e1, e2] <;> ring

/-- **The cycle space is abelian.** Any two transformations commuting with the minimal lasting
coupling commute with each other. -/
theorem cycle_commutant_abelian {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : A * dcyc = dcyc * A)
    (hB : B * dcyc = dcyc * B) : A * B = B * A := by
  rw [comm_shift_circulant (comm_dcyc_shift hA), comm_shift_circulant (comm_dcyc_shift hB)]
  exact circulant_comm _ _

/-- The replay `(1 + λ D)⁻¹` commutes with `D`, so it lies in the same abelian commutant. -/
theorem replay_comm_dcyc (lam : ℂ) {R : Matrix (Fin 3) (Fin 3) ℂ}
    (hR : R * (1 + lam • dcyc) = 1) (hR' : (1 + lam • dcyc) * R = 1) :
    R * dcyc = dcyc * R := by
  have hc : dcyc * (1 + lam • dcyc) = (1 + lam • dcyc) * dcyc := by
    simp [Matrix.add_mul, Matrix.mul_add]
  calc R * dcyc = R * dcyc * ((1 + lam • dcyc) * R) := by rw [hR', Matrix.mul_one]
    _ = R * (dcyc * (1 + lam • dcyc)) * R := by simp only [Matrix.mul_assoc]
    _ = R * ((1 + lam • dcyc) * dcyc) * R := by rw [hc]
    _ = R * (1 + lam • dcyc) * dcyc * R := by simp only [Matrix.mul_assoc]
    _ = dcyc * R := by rw [hR, Matrix.one_mul]

/-- **ℤ3 route.** The class of transformations of the cycle space commuting with the minimal
lasting coupling does not yield SU(3). -/
theorem cycle_not_yields :
    ¬ YieldsSU3 {A : Matrix (Fin 3) (Fin 3) ℂ | A * dcyc = dcyc * A} :=
  commuting_not_yields _ fun _ hg _ hh => cycle_commutant_abelian hg hh

end Cycle


section Isotropy

open ToE.BurdenSign (sumSq sumSq_eq_card_iff)

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The product-form map `M ↦ U M Vᵀ` (independent linear relabelling of possibilities and marks). -/
def phi (U V M : Matrix n n ℝ) : Matrix n n ℝ := U * M * Vᵀ

/-- The all-ones vector. -/
def ones : n → ℝ := fun _ => 1

/-- The closure constraints of `K` without the cone: every row and column sums to one. -/
def RowCol (M : Matrix n n ℝ) : Prop := M *ᵥ ones = ones ∧ Mᵀ *ᵥ ones = ones

/-- `M ↦ U M Vᵀ` preserves the burden and the affine closure constraints. -/
def IsoAffine (U V : Matrix n n ℝ) : Prop :=
  (∀ M, sumSq (phi U V M) = sumSq M) ∧ ∀ M, RowCol M → RowCol (phi U V M)

/-- The Frobenius pairing. -/
def frob (A B : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

omit [DecidableEq n] in
theorem frob_polar (A B : Matrix n n ℝ) :
    2 * frob A B = sumSq (A + B) - sumSq A - sumSq B := by
  simp only [sumSq, frob, Matrix.add_apply, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq n] in
theorem phi_add (U V A B : Matrix n n ℝ) : phi U V (A + B) = phi U V A + phi U V B := by
  simp [phi, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq n] in
theorem frob_phi {U V : Matrix n n ℝ} (h : ∀ M, sumSq (phi U V M) = sumSq M) (A B : Matrix n n ℝ) :
    frob (phi U V A) (phi U V B) = frob A B := by
  have h1 := frob_polar (phi U V A) (phi U V B)
  have h2 := frob_polar A B
  rw [← phi_add, h, h, h] at h1
  linarith

/-- The matrix unit at `(i, k)`. -/
def unit (i k : n) : Matrix n n ℝ := Matrix.of fun a b => if a = i then (if b = k then 1 else 0) else 0

theorem phi_unit (U V : Matrix n n ℝ) (i k a b : n) : phi U V (unit i k) a b = U a i * V b k := by
  simp [phi, unit, mul_apply]

theorem frob_unit (i k : n) (B : Matrix n n ℝ) : frob (unit i k) B = B i k := by
  simp [frob, unit]

omit [DecidableEq n] in
theorem gram_apply (U : Matrix n n ℝ) (i i' : n) : (Uᵀ * U) i i' = ∑ a, U a i * U a i' := by
  simp [mul_apply]

theorem frob_phi_unit (U V : Matrix n n ℝ) (i k i' k' : n) :
    frob (phi U V (unit i k)) (phi U V (unit i' k')) = (Uᵀ * U) i i' * (Vᵀ * V) k k' := by
  rw [gram_apply, gram_apply, Finset.sum_mul_sum]
  simp only [frob, phi_unit]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Isometry of `M ↦ U M Vᵀ` forces `UᵀU = c` and `VᵀV = c⁻¹`. -/
theorem gram_scalar [Nonempty n] {U V : Matrix n n ℝ} (h : ∀ M, sumSq (phi U V M) = sumSq M) :
    ∃ c : ℝ, c ≠ 0 ∧ Uᵀ * U = c • (1 : Matrix n n ℝ) ∧ Vᵀ * V = c⁻¹ • (1 : Matrix n n ℝ) := by
  have hPQ : ∀ i k i' k', (Uᵀ * U) i i' * (Vᵀ * V) k k' =
      (if i = i' then (if k = k' then 1 else 0) else 0) := fun i k i' k' => by
    rw [← frob_phi_unit, frob_phi h, frob_unit]; simp [unit]
  obtain ⟨i0⟩ := ‹Nonempty n›
  set c := (Uᵀ * U) i0 i0
  have hd : ∀ i k, (Uᵀ * U) i i * (Vᵀ * V) k k = 1 := fun i k => by simpa using hPQ i k i k
  have hQ : ∀ k, (Vᵀ * V) k k ≠ 0 := fun k h0 => by simpa [h0] using hd i0 k
  have hc : c ≠ 0 := fun h0 => by simpa [c, h0] using hd i0 i0
  have hPd : ∀ i, (Uᵀ * U) i i = c := fun i =>
    mul_right_cancel₀ (hQ i0) ((hd i i0).trans (hd i0 i0).symm)
  refine ⟨c, hc, ?_, ?_⟩
  · ext i i'
    by_cases hii : i = i'
    · subst hii; simp [hPd]
    · have := hPQ i i0 i' i0
      simp only [hii, ↓reduceIte] at this
      simp [hii, (mul_eq_zero.1 this).resolve_right (hQ i0)]
  · ext k k'
    by_cases hkk : k = k'
    · subst hkk
      have := hd i0 k
      rw [hPd] at this
      simp [eq_inv_of_mul_eq_one_right this]
    · have := hPQ i0 k i0 k'
      simp only [hkk, ↓reduceIte] at this
      have h0 := (mul_eq_zero.1 this).resolve_left (by rw [hPd]; exact hc)
      simp [hkk, h0]

/-- The uniform state `J/n`. -/
noncomputable def unif : Matrix n n ℝ := Matrix.of fun _ _ => (Fintype.card n : ℝ)⁻¹

omit [DecidableEq n] in
theorem card_ne_zero' [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

omit [DecidableEq n] in
theorem rowCol_unif [Nonempty n] : RowCol (unif : Matrix n n ℝ) := by
  have := card_ne_zero' (n := n)
  constructor <;> funext i <;> simp [unif, mulVec, dotProduct, ones]

omit [DecidableEq n] in
theorem phi_unif_apply (U V : Matrix n n ℝ) (a b : n) :
    phi U V unif a b = (Fintype.card n : ℝ)⁻¹ * (U *ᵥ ones) a * (V *ᵥ ones) b := by
  simp only [phi, unif, mul_apply, transpose_apply, of_apply, mulVec, dotProduct, ones, mul_one,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq n] in
theorem sum_sq_mulVec (U : Matrix n n ℝ) :
    ∑ a, (U *ᵥ ones) a ^ 2 = ∑ i, ∑ i', (Uᵀ * U) i i' := by
  calc ∑ a, (U *ᵥ ones) a ^ 2 = ∑ a, ∑ i, ∑ i', U a i * U a i' := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [mulVec, dotProduct, ones, mul_one, sq, Finset.sum_mul_sum]
    _ = ∑ i, ∑ a, ∑ i', U a i * U a i' := Finset.sum_comm
    _ = ∑ i, ∑ i', ∑ a, U a i * U a i' := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp only [gram_apply]

omit [DecidableEq n] in
theorem mulVec_ones_apply (M : Matrix n n ℝ) (a : n) : (M *ᵥ ones) a = ∑ b, M a b := by
  simp [mulVec, dotProduct, ones]

omit [DecidableEq n] in
/-- Affine constraints force `U 𝟙 = p 𝟙` and `V 𝟙 = p⁻¹ 𝟙`. -/
theorem ones_eigen [Nonempty n] {U V : Matrix n n ℝ} (h : RowCol (phi U V unif)) :
    ∃ p : ℝ, p ≠ 0 ∧ U *ᵥ ones = p • ones ∧ V *ᵥ ones = p⁻¹ • ones := by
  have hN := card_ne_zero' (n := n)
  set u := U *ᵥ ones
  set v := V *ᵥ ones
  have hr : ∀ a, u a * ((Fintype.card n : ℝ)⁻¹ * ∑ b, v b) = 1 := fun a => by
    have := congrFun h.1 a
    rw [mulVec_ones_apply] at this
    simp only [phi_unif_apply] at this
    refine Eq.trans ?_ this
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hc : ∀ b, v b * ((Fintype.card n : ℝ)⁻¹ * ∑ a, u a) = 1 := fun b => by
    have := congrFun h.2 b
    rw [mulVec_ones_apply] at this
    simp only [transpose_apply, phi_unif_apply] at this
    refine Eq.trans ?_ this
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  set s := (Fintype.card n : ℝ)⁻¹ * ∑ b, v b
  have hs : s ≠ 0 := by
    obtain ⟨a⟩ := ‹Nonempty n›
    intro h0; have := hr a; rw [h0, mul_zero] at this; exact zero_ne_one this
  have hu : ∀ a, u a = s⁻¹ := fun a => eq_inv_of_mul_eq_one_left (hr a)
  have ht : (Fintype.card n : ℝ)⁻¹ * ∑ a, u a = s⁻¹ := by
    simp only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hv : ∀ b, v b = s := fun b => by
    have := hc b; rw [ht] at this
    rw [← inv_inv s]; exact eq_inv_of_mul_eq_one_left this
  refine ⟨s⁻¹, inv_ne_zero hs, funext fun a => by simp [hu, ones], funext fun b => by simp [hv, ones]⟩

omit [DecidableEq n] in
theorem phi_smul (U V : Matrix n n ℝ) (p : ℝ) (hp : p ≠ 0) :
    phi (p⁻¹ • U) (p • V) = phi U V := by
  funext M
  simp only [phi, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hp,
    one_smul]

theorem phi_preserves {U V : Matrix n n ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hU1 : U *ᵥ ones = ones) (hV1 : V *ᵥ ones = ones) :
    (∀ M, sumSq (phi U V M) = sumSq M) ∧ ∀ M, RowCol M → RowCol (phi U V M) := by
  have hsq : ∀ A : Matrix n n ℝ, sumSq A = trace (Aᵀ * A) := fun A => by
    simp only [sumSq, trace, diag, mul_apply, transpose_apply, sq]
    rw [Finset.sum_comm]
  have hVt : Vᵀ *ᵥ ones = ones := by
    conv_lhs => rw [← hV1]
    rw [mulVec_mulVec, hV, one_mulVec]
  have hUt : Uᵀ *ᵥ ones = ones := by
    conv_lhs => rw [← hU1]
    rw [mulVec_mulVec, hU, one_mulVec]
  refine ⟨fun M => ?_, fun M hM => ⟨?_, ?_⟩⟩
  · rw [hsq, hsq, phi, transpose_mul, transpose_mul, transpose_transpose]
    have : V * (Mᵀ * Uᵀ) * (U * M * Vᵀ) = V * (Mᵀ * (Uᵀ * U) * M) * Vᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, hU, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  · rw [phi, ← mulVec_mulVec, ← mulVec_mulVec, hVt, hM.1, hU1]
  · rw [phi, transpose_mul, transpose_mul, transpose_transpose, ← mulVec_mulVec,
      ← mulVec_mulVec, hUt, hM.2, hV1]

/-- **Isotropy of burden plus closure constraints.** A product map `M ↦ U M Vᵀ` preserves the
burden and the affine row/column constraints exactly when it equals `M ↦ U' M V'ᵀ` with `U'`,
`V'` orthogonal and fixing the all-ones vector (`O(n-1) × O(n-1)` on the sum-zero complement;
the pair is fixed up to the joint rescaling `(cU, c⁻¹V)`, which gives the same map). -/
theorem isoAffine_iff [Nonempty n] (U V : Matrix n n ℝ) :
    IsoAffine U V ↔ ∃ U' V' : Matrix n n ℝ, phi U V = phi U' V' ∧ U'ᵀ * U' = 1 ∧
      V'ᵀ * V' = 1 ∧ U' *ᵥ ones = ones ∧ V' *ᵥ ones = ones := by
  constructor
  · rintro ⟨hiso, haff⟩
    obtain ⟨c, hc, hP, hQ⟩ := gram_scalar hiso
    obtain ⟨p, hp, hu, hv⟩ := ones_eigen (haff _ rowCol_unif)
    have hN := card_ne_zero' (n := n)
    have hcp : c = p ^ 2 := by
      have h1 := sum_sq_mulVec U
      rw [hP, hu] at h1
      simp [ones, one_apply, Finset.sum_ite_eq] at h1
      linarith
    refine ⟨p⁻¹ • U, p • V, (phi_smul U V p hp).symm, ?_, ?_, ?_, ?_⟩
    · rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP, smul_smul, hcp]
      rw [show p⁻¹ * p⁻¹ * p ^ 2 = 1 by field_simp, one_smul]
    · rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ, smul_smul, hcp]
      rw [show p * p * (p ^ 2)⁻¹ = 1 by field_simp, one_smul]
    · rw [smul_mulVec, hu, smul_smul, inv_mul_cancel₀ hp, one_smul]
    · rw [smul_mulVec, hv, smul_smul, mul_inv_cancel₀ hp, one_smul]
  · rintro ⟨U', V', he, hU, hV, hU1, hV1⟩
    obtain ⟨h1, h2⟩ := phi_preserves hU hV hU1 hV1
    exact ⟨fun M => by rw [he]; exact h1 M, fun M hM => by rw [he]; exact h2 M hM⟩

/-- An orthogonal map fixing `𝟙` preserves the sum-zero subspace: the carrier of `O(n-1)`. -/
theorem fixOnes_sumZero {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (hU1 : U *ᵥ ones = ones)
    (x : n → ℝ) (hx : ∑ i, x i = 0) : ∑ i, (U *ᵥ x) i = 0 := by
  have hUt : Uᵀ *ᵥ ones = ones := by
    conv_lhs => rw [← hU1]
    rw [mulVec_mulVec, hU, one_mulVec]
  have : ∑ i, (U *ᵥ x) i = ones ⬝ᵥ (U *ᵥ x) := by simp [dotProduct, ones]
  rw [this, dotProduct_mulVec, ← mulVec_transpose, hUt]
  simpa [dotProduct, ones] using hx


section Hadamard

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The normalised 4 × 4 Hadamard matrix; its first column is `𝟙/2`. -/
noncomputable def had : Matrix (Fin 4) (Fin 4) 𝕜 :=
  (1 / 2 : 𝕜) • !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

theorem had_mul_had : (had : Matrix (Fin 4) (Fin 4) 𝕜) * had = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [had, mul_apply, Fin.sum_univ_four, one_apply] <;>
    ring

theorem had_conjTranspose : (had : Matrix (Fin 4) (Fin 4) 𝕜)ᴴ = had := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [had, conjTranspose_apply]

/-- `1 ⊕ W`: the identity on the first coordinate and `W` on the other three. -/
def blk (W : Matrix (Fin 3) (Fin 3) 𝕜) : Matrix (Fin 4) (Fin 4) 𝕜 :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => 𝕜) (Fin.cases (motive := fun _ => 𝕜) 1 (fun _ => 0) j)
      (fun i' => Fin.cases (motive := fun _ => 𝕜) 0 (fun j' => W i' j') j) i

theorem blk_mul (W W' : Matrix (Fin 3) (Fin 3) 𝕜) : blk (W * W') = blk W * blk W' := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [blk, mul_apply, Fin.sum_univ_succ]

theorem blk_one : blk (1 : Matrix (Fin 3) (Fin 3) 𝕜) = 1 := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp [blk, one_apply, (Fin.succ_ne_zero _).symm]

theorem blk_conjTranspose (W : Matrix (Fin 3) (Fin 3) 𝕜) : (blk W)ᴴ = blk Wᴴ := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp [blk, conjTranspose_apply]

/-- The embedding `W ↦ H (1 ⊕ W) H` of 3 × 3 matrices into 4 × 4 matrices fixing `𝟙`. -/
noncomputable def emb (W : Matrix (Fin 3) (Fin 3) 𝕜) : Matrix (Fin 4) (Fin 4) 𝕜 := had * blk W * had

theorem emb_mul (W W' : Matrix (Fin 3) (Fin 3) 𝕜) : emb (W * W') = emb W * emb W' := by
  simp only [emb, blk_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc had had, had_mul_had, Matrix.one_mul]

theorem emb_one : emb (1 : Matrix (Fin 3) (Fin 3) 𝕜) = 1 := by
  rw [emb, blk_one, Matrix.mul_one, had_mul_had]

theorem emb_conjTranspose (W : Matrix (Fin 3) (Fin 3) 𝕜) : (emb W)ᴴ = emb Wᴴ := by
  rw [emb, emb, conjTranspose_mul, conjTranspose_mul, had_conjTranspose, blk_conjTranspose,
    Matrix.mul_assoc]

theorem emb_unitary {W : Matrix (Fin 3) (Fin 3) 𝕜} (hW : W ∈ unitaryGroup (Fin 3) 𝕜) :
    emb W ∈ unitaryGroup (Fin 4) 𝕜 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, emb_conjTranspose, ← emb_mul,
    ← star_eq_conjTranspose, (mem_unitaryGroup_iff).1 hW, emb_one]

theorem emb_injective : Function.Injective (emb : Matrix (Fin 3) (Fin 3) 𝕜 → _) := by
  intro W W' h
  have hb : blk W = blk W' := by
    have := congrArg (fun Z => had * Z * had) h
    simp only [emb, Matrix.mul_assoc] at this
    simpa [← Matrix.mul_assoc, had_mul_had] using this
  ext i j
  simpa [blk] using congrFun (congrFun hb i.succ) j.succ

/-- The all-ones vector over `𝕜`. -/
def onesK (m : Type*) : m → 𝕜 := fun _ => 1

theorem emb_mulVec_ones (W : Matrix (Fin 3) (Fin 3) 𝕜) : emb W *ᵥ onesK _ = onesK _ := by
  have h1 : (had : Matrix (Fin 4) (Fin 4) 𝕜) *ᵥ onesK _ = ![2, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [had, mulVec, dotProduct, onesK, Fin.sum_univ_four]
    all_goals ring
  have h2 : blk W *ᵥ ![2, 0, 0, 0] = ![2, 0, 0, 0] := by
    funext i
    induction i using Fin.cases with
    | zero => simp [blk, mulVec, dotProduct, Fin.sum_univ_succ]
    | succ k => fin_cases k <;> simp [blk, mulVec, dotProduct, Fin.sum_univ_succ] <;> rfl
  have h3 : (had : Matrix (Fin 4) (Fin 4) 𝕜) *ᵥ ![2, 0, 0, 0] = onesK _ := by
    funext i; fin_cases i <;> simp [had, mulVec, dotProduct, onesK, Fin.sum_univ_four]
  rw [emb, ← mulVec_mulVec, ← mulVec_mulVec, h1, h2, h3]

theorem emb_vecMul_ones (W : Matrix (Fin 3) (Fin 3) 𝕜) : onesK _ ᵥ* emb W = onesK _ := by
  have h1 : onesK _ ᵥ* (had : Matrix (Fin 4) (Fin 4) 𝕜) = ![2, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [had, vecMul, dotProduct, onesK, Fin.sum_univ_four]
    all_goals ring
  have h2 : ![2, 0, 0, 0] ᵥ* blk W = ![2, 0, 0, 0] := by
    funext i
    induction i using Fin.cases with
    | zero => simp [blk, vecMul, dotProduct, Fin.sum_univ_succ]
    | succ k => fin_cases k <;> simp [blk, vecMul, dotProduct, Fin.sum_univ_succ] <;> rfl
  have h3 : ![2, 0, 0, 0] ᵥ* (had : Matrix (Fin 4) (Fin 4) 𝕜) = onesK _ := by
    funext i; fin_cases i <;> simp [had, vecMul, dotProduct, onesK, Fin.sum_univ_four]
  rw [emb, ← vecMul_vecMul, ← vecMul_vecMul, h1, h2, h3]

/-- The Hermitian burden `Σ |M_ij|² = tr (Mᴴ M)`. -/
def hBurden {m : Type*} [Fintype m] (M : Matrix m m 𝕜) : 𝕜 := trace (Mᴴ * M)

/-- Row and column sums equal to one. -/
def RowColK {m : Type*} [Fintype m] (M : Matrix m m 𝕜) : Prop :=
  M *ᵥ onesK m = onesK m ∧ onesK m ᵥ* M = onesK m

theorem prod_hBurden {m : Type*} [Fintype m] [DecidableEq m] {U V : Matrix m m 𝕜}
    (hU : U ∈ unitaryGroup m 𝕜) (hV : V ∈ unitaryGroup m 𝕜) (M : Matrix m m 𝕜) :
    hBurden (U * M * V) = hBurden M := by
  have hU' : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').1 hU
  have hV' : V * Vᴴ = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff).1 hV
  rw [hBurden, hBurden, conjTranspose_mul, conjTranspose_mul]
  have : Vᴴ * (Mᴴ * Uᴴ) * (U * M * V) = Vᴴ * (Mᴴ * (Uᴴ * U) * M) * V := by
    simp only [Matrix.mul_assoc]
  rw [this, hU', Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, hV', Matrix.one_mul]

theorem prod_rowCol {m : Type*} [Fintype m] {U V M : Matrix m m 𝕜}
    (hU1 : U *ᵥ onesK m = onesK m) (hU2 : onesK m ᵥ* U = onesK m)
    (hV1 : V *ᵥ onesK m = onesK m) (hV2 : onesK m ᵥ* V = onesK m) (hM : RowColK M) :
    RowColK (U * M * V) := by
  refine ⟨?_, ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hV1, hM.1, hU1]
  · rw [← vecMul_vecMul, ← vecMul_vecMul, hU2, hM.2, hV2]

/-- **The isotropy route under complexification, n = 4.** For unitary `W, W'` (in particular
special unitary) the map `M ↦ emb W · M · emb W'` preserves the Hermitian burden and the row and
column constraints; `emb` is an injective multiplicative map. So, once the burden is read as a
Hermitian form on complex matrices, `U(3) × U(3)` (hence SU(3)) acts faithfully on the 4 × 4 spine
space preserving burden and closure constraints, each factor on the 3-dimensional sum-zero
complement of `𝟙`. -/
theorem complexified_isotropy {W W' : Matrix (Fin 3) (Fin 3) 𝕜} (hW : W ∈ unitaryGroup (Fin 3) 𝕜)
    (hW' : W' ∈ unitaryGroup (Fin 3) 𝕜) (M : Matrix (Fin 4) (Fin 4) 𝕜) :
    hBurden (emb W * M * emb W') = hBurden M ∧ (RowColK M → RowColK (emb W * M * emb W')) :=
  ⟨prod_hBurden (emb_unitary hW) (emb_unitary hW') M, prod_rowCol (emb_mulVec_ones W)
    (emb_vecMul_ones W) (emb_mulVec_ones W') (emb_vecMul_ones W')⟩

end Hadamard

/-! ## The cone -/

section Cone

open ToE.BurdenSign (sumSq sumSq_eq_card_iff)

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Linear burden isometries of the spine space mapping the closure set `K` into itself. -/
def StabK (Φ : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) : Prop :=
  (∀ M, sumSq (Φ M) = sumSq M) ∧ ∀ M ∈ doublyStochastic ℝ n, Φ M ∈ doublyStochastic ℝ n

/-- They send completed registrations (vertices of `K`) to completed registrations. -/
theorem stabK_vertex {Φ : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} (h : StabK Φ) (σ : Equiv.Perm n) :
    ∃ τ : Equiv.Perm n, Φ (σ.permMatrix ℝ) = τ.permMatrix ℝ := by
  have hP : σ.permMatrix ℝ ∈ doublyStochastic ℝ n := permMatrix_mem_doublyStochastic
  have hsq : sumSq (σ.permMatrix ℝ) = Fintype.card n := (sumSq_eq_card_iff hP).2 ⟨σ, rfl⟩
  exact (sumSq_eq_card_iff (h.2 _ hP)).1 (by rw [h.1, hsq])

/-- Two linear maps agreeing on the vertices agree on all of `K` (Birkhoff). -/
theorem stabK_determined {Φ Ψ : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ}
    (hv : ∀ σ : Equiv.Perm n, Φ (σ.permMatrix ℝ) = Ψ (σ.permMatrix ℝ)) :
    ∀ M ∈ doublyStochastic ℝ n, Φ M = Ψ M := by
  intro M hM
  have hM' : M ∈ convexHull ℝ {P | ∃ σ : Equiv.Perm n, σ.permMatrix ℝ = P} := by
    rw [← doublyStochastic_eq_convexHull_permMatrix]; exact hM
  have hspan : M ∈ Submodule.span ℝ {P | ∃ σ : Equiv.Perm n, σ.permMatrix ℝ = P} :=
    convexHull_min Submodule.subset_span (Submodule.span ℝ _).convex hM'
  refine LinearMap.eqOn_span (R := ℝ) ?_ hspan
  rintro P ⟨σ, rfl⟩
  exact hv σ

/-- **The cone leaves a finite group.** The actions on `K` of linear burden isometries preserving
`K` form a finite set: each is fixed by where it sends the `n!` vertices. So no continuous group,
in particular no SO(3) or SU(3), acts on the closure set through native isometries. -/
theorem stabK_finite : Set.Finite ((fun Φ : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ =>
    fun M : doublyStochastic ℝ n => Φ M) '' {Φ | StabK Φ}) := by
  classical
  let code : (doublyStochastic ℝ n → Matrix n n ℝ) →
      (Equiv.Perm n → Matrix n n ℝ) :=
    fun f σ => f ⟨σ.permMatrix ℝ, permMatrix_mem_doublyStochastic⟩
  refine Set.Finite.of_finite_image (f := code) ?_ ?_
  · refine Set.Finite.subset (Set.finite_range
      (fun c : Equiv.Perm n → Equiv.Perm n => fun σ => (c σ).permMatrix ℝ)) ?_
    rintro _ ⟨_, ⟨Φ, hΦ, rfl⟩, rfl⟩
    choose c hc using stabK_vertex hΦ
    exact ⟨c, funext fun σ => (hc σ).symm⟩
  · rintro _ ⟨Φ, -, rfl⟩ _ ⟨Ψ, -, rfl⟩ he
    funext ⟨M, hM⟩
    exact stabK_determined (fun σ => congrFun he σ) M hM

end Cone

/-- A rational rotation of `ℝ³`. -/
noncomputable def rotR : Matrix (Fin 3) (Fin 3) ℝ := !![3 / 5, -4 / 5, 0; 4 / 5, 3 / 5, 0; 0, 0, 1]

theorem rotR_mem : rotR ∈ unitaryGroup (Fin 3) ℝ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotR, mul_apply, Fin.sum_univ_three] <;> norm_num

theorem blk_rotR : blk rotR = !![1, 0, 0, 0; 0, 3 / 5, -4 / 5, 0; 0, 4 / 5, 3 / 5, 0; 0, 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem emb_rotR_entry : emb rotR 0 1 = -2 / 5 := by
  rw [emb, blk_rotR]
  simp [had, mul_apply, Fin.sum_univ_four]
  norm_num

/-- **The cone breaks the continuous isotropy group (n = 4).** `U = emb rotR` preserves the
burden and the affine closure constraints (with `V = 1`), but sends the identity registration,
a point of `K`, outside `K`. -/
theorem cone_breaks : ∃ U : Matrix (Fin 4) (Fin 4) ℝ,
    IsoAffine U 1 ∧ phi U 1 1 ∉ doublyStochastic ℝ (Fin 4) := by
  refine ⟨emb rotR, (isoAffine_iff _ _).2 ⟨emb rotR, 1, rfl, ?_, by simp, ?_, by simp⟩, ?_⟩
  · have := emb_unitary rotR_mem
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
    exact this
  · exact emb_mulVec_ones rotR
  · intro h
    have h0 := nonneg_of_mem_doublyStochastic h (i := 0) (j := 1)
    simp only [phi, Matrix.mul_one, transpose_one, emb_rotR_entry] at h0
    norm_num at h0

end Isotropy


/-! ## The lasting coupling on the full spine space E 3: a native complex structure -/

section TauRange

open ToE.BurdenSign (sumSq)
open ToE.TauHistory (tauC tauC_apply relabel)

/-- The coupling of the three-cycle on one cycle of length 3 (real form of `dcyc`). -/
def dR : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 1; 1, 0, -1; -1, 1, 0]

/-- Projection onto the constant cycle vector. -/
noncomputable def p0 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ => 1 / 3

/-- Projection onto the sum-zero cycle vectors. -/
noncomputable def pp : Matrix (Fin 3) (Fin 3) ℝ := 1 - p0

/-- The complex structure `J = D / √3` on the range of the coupling. -/
noncomputable def jc : Matrix (Fin 3) (Fin 3) ℝ := (Real.sqrt 3)⁻¹ • dR

theorem sqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem sqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity

theorem dR_dR : dR * dR = (-3 : ℝ) • pp := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dR, pp, p0, mul_apply, Fin.sum_univ_three,
    one_apply] <;> norm_num

theorem p0_dR : p0 * dR = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dR, p0, mul_apply, Fin.sum_univ_three]

theorem dR_p0 : dR * p0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dR, p0, mul_apply, Fin.sum_univ_three]

theorem p0_p0 : p0 * p0 = p0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p0, mul_apply]

theorem dR_transpose : dRᵀ = -dR := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dR]

theorem p0_transpose : p0ᵀ = p0 := by ext i j; simp [p0]

theorem p0_pp : p0 * pp = 0 := by rw [pp, Matrix.mul_sub, Matrix.mul_one, p0_p0, sub_self]
theorem pp_p0 : pp * p0 = 0 := by rw [pp, Matrix.sub_mul, Matrix.one_mul, p0_p0, sub_self]
theorem pp_pp : pp * pp = pp := by
  rw [pp, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, p0_p0, sub_self, sub_zero]
theorem pp_transpose : ppᵀ = pp := by rw [pp, transpose_sub, transpose_one, p0_transpose]

theorem p0_jc : p0 * jc = 0 := by rw [jc, Matrix.mul_smul, p0_dR, smul_zero]
theorem jc_p0 : jc * p0 = 0 := by rw [jc, Matrix.smul_mul, dR_p0, smul_zero]
theorem pp_jc : pp * jc = jc := by rw [pp, Matrix.sub_mul, Matrix.one_mul, p0_jc, sub_zero]
theorem jc_pp : jc * pp = jc := by rw [pp, Matrix.mul_sub, Matrix.mul_one, jc_p0, sub_zero]
theorem jc_transpose : jcᵀ = -jc := by rw [jc, transpose_smul, dR_transpose, smul_neg]
theorem jc_jc : jc * jc = -pp := by
  rw [jc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, dR_dR, smul_smul]
  rw [show (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ * (-3) = -1 by
    rw [← mul_inv, sqrt3_sq]; norm_num]
  simp
theorem dR_jc : dR * jc = jc * dR := by rw [jc, Matrix.mul_smul, Matrix.smul_mul]

/-- The coupling commutes with the two projections. -/
theorem p0_add_pp : p0 + pp = 1 := by rw [pp]; abel

/-- **The U(3) action on the spine space in offset coordinates.** A complex 3 × 3 matrix
`W = A + iB` acts on `G` (rows: position on the cycle, columns: offset of the σ × σ orbit) by
`G ↦ p0 G + pp G Aᵀ + J G Bᵀ`: identity on the kernel of the coupling, `W` on its range read as
`ℂ³` through `J`. -/
noncomputable def act (W : Matrix (Fin 3) (Fin 3) ℂ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  p0 * G + pp * G * (W.map Complex.re)ᵀ + jc * G * (W.map Complex.im)ᵀ

theorem re_mul (W W' : Matrix (Fin 3) (Fin 3) ℂ) :
    (W * W').map Complex.re = W.map Complex.re * W'.map Complex.re -
      W.map Complex.im * W'.map Complex.im := by
  ext i j; simp [mul_apply, Fin.sum_univ_three, Complex.mul_re]; ring

theorem im_mul (W W' : Matrix (Fin 3) (Fin 3) ℂ) :
    (W * W').map Complex.im = W.map Complex.re * W'.map Complex.im +
      W.map Complex.im * W'.map Complex.re := by
  ext i j; simp [mul_apply, Fin.sum_univ_three, Complex.mul_im]; ring

theorem re_star_mul (W : Matrix (Fin 3) (Fin 3) ℂ) :
    (star W * W).map Complex.re = (W.map Complex.re)ᵀ * W.map Complex.re +
      (W.map Complex.im)ᵀ * W.map Complex.im := by
  ext i j
  simp [mul_apply, Fin.sum_univ_three, Complex.mul_re, star_eq_conjTranspose, conjTranspose_apply]
  ring

theorem im_star_mul (W : Matrix (Fin 3) (Fin 3) ℂ) :
    (star W * W).map Complex.im = (W.map Complex.re)ᵀ * W.map Complex.im -
      (W.map Complex.im)ᵀ * W.map Complex.re := by
  ext i j
  simp [mul_apply, Fin.sum_univ_three, Complex.mul_im, star_eq_conjTranspose, conjTranspose_apply]
  ring

/-- The action commutes with the coupling `G ↦ D G`. -/
theorem act_comm (W : Matrix (Fin 3) (Fin 3) ℂ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    dR * act W G = act W (dR * G) := by
  simp only [act, Matrix.mul_add, ← Matrix.mul_assoc, dR_p0, p0_dR, Matrix.zero_mul]
  rw [show dR * pp = pp * dR by
    rw [pp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, dR_p0, p0_dR], dR_jc]

theorem act_one (G : Matrix (Fin 3) (Fin 3) ℝ) : act 1 G = G := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ).map Complex.re = 1 := by
    ext i j; by_cases h : i = j <;> simp [one_apply, h]
  have h2 : (1 : Matrix (Fin 3) (Fin 3) ℂ).map Complex.im = 0 := by
    ext i j; by_cases h : i = j <;> simp [one_apply, h]
  rw [act, h1, h2, transpose_one, transpose_zero, Matrix.mul_one, Matrix.mul_zero, add_zero,
    ← Matrix.add_mul, p0_add_pp, Matrix.one_mul]

/-- The action is multiplicative: a group action of `GL₃(ℂ)`. -/
theorem act_mul (W W' : Matrix (Fin 3) (Fin 3) ℂ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    act W (act W' G) = act (W * W') G := by
  have e1 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, p0 * (p0 * Z) = p0 * Z := fun Z => by
    rw [← Matrix.mul_assoc, p0_p0]
  have e2 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, p0 * (pp * Z) = 0 := fun Z => by
    rw [← Matrix.mul_assoc, p0_pp, Matrix.zero_mul]
  have e3 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, p0 * (jc * Z) = 0 := fun Z => by
    rw [← Matrix.mul_assoc, p0_jc, Matrix.zero_mul]
  have e4 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, pp * (p0 * Z) = 0 := fun Z => by
    rw [← Matrix.mul_assoc, pp_p0, Matrix.zero_mul]
  have e5 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, pp * (pp * Z) = pp * Z := fun Z => by
    rw [← Matrix.mul_assoc, pp_pp]
  have e6 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, pp * (jc * Z) = jc * Z := fun Z => by
    rw [← Matrix.mul_assoc, pp_jc]
  have e7 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, jc * (p0 * Z) = 0 := fun Z => by
    rw [← Matrix.mul_assoc, jc_p0, Matrix.zero_mul]
  have e8 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, jc * (pp * Z) = jc * Z := fun Z => by
    rw [← Matrix.mul_assoc, jc_pp]
  have e9 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, jc * (jc * Z) = -(pp * Z) := fun Z => by
    rw [← Matrix.mul_assoc, jc_jc, Matrix.neg_mul]
  simp only [act, re_mul, im_mul, transpose_sub, transpose_add, transpose_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc, e1, e2, e3, e4, e5, e6, e7, e8, e9,
    Matrix.neg_mul, add_zero, zero_add]
  abel

/-- The Frobenius pairing as a trace. -/
theorem sumSq_trace (G : Matrix (Fin 3) (Fin 3) ℝ) : sumSq G = trace (Gᵀ * G) := by
  simp only [sumSq, trace, diag, mul_apply, transpose_apply, sq]
  rw [Finset.sum_comm]

/-- The adjoint of the action. -/
noncomputable def actAdj (W : Matrix (Fin 3) (Fin 3) ℂ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  p0 * H + pp * H * W.map Complex.re + jcᵀ * H * W.map Complex.im

theorem act_adjoint (W : Matrix (Fin 3) (Fin 3) ℂ) (G H : Matrix (Fin 3) (Fin 3) ℝ) :
    trace ((act W G)ᵀ * H) = trace (Gᵀ * actAdj W H) := by
  have key : ∀ X Y : Matrix (Fin 3) (Fin 3) ℝ,
      trace ((X * G * Y)ᵀ * H) = trace (Gᵀ * (Xᵀ * H * Yᵀ)) := fun X Y => by
    rw [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have key0 : trace ((p0 * G)ᵀ * H) = trace (Gᵀ * (p0 * H)) := by
    have := key p0 1; simpa [p0_transpose] using this
  simp only [act, actAdj, transpose_add, Matrix.add_mul, Matrix.mul_add, trace_add]
  rw [key0, key, key, transpose_transpose, transpose_transpose, pp_transpose]

/-- **Unitary `W` act by burden isometries.** -/
theorem actAdj_act {W : Matrix (Fin 3) (Fin 3) ℂ}
    (hBB : (W.map Complex.im)ᵀ * W.map Complex.im = 1 - (W.map Complex.re)ᵀ * W.map Complex.re)
    (hBA : (W.map Complex.im)ᵀ * W.map Complex.re = (W.map Complex.re)ᵀ * W.map Complex.im)
    (G : Matrix (Fin 3) (Fin 3) ℝ) : actAdj W (act W G) = G := by
  have e1 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, p0 * (p0 * Z) = p0 * Z := fun Z => by
    rw [← Matrix.mul_assoc, p0_p0]
  have e2 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, p0 * (pp * Z) = 0 := fun Z => by
    rw [← Matrix.mul_assoc, p0_pp, Matrix.zero_mul]
  have e3 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, p0 * (jc * Z) = 0 := fun Z => by
    rw [← Matrix.mul_assoc, p0_jc, Matrix.zero_mul]
  have e4 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, pp * (p0 * Z) = 0 := fun Z => by
    rw [← Matrix.mul_assoc, pp_p0, Matrix.zero_mul]
  have e5 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, pp * (pp * Z) = pp * Z := fun Z => by
    rw [← Matrix.mul_assoc, pp_pp]
  have e6 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, pp * (jc * Z) = jc * Z := fun Z => by
    rw [← Matrix.mul_assoc, pp_jc]
  have e7 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, jc * (p0 * Z) = 0 := fun Z => by
    rw [← Matrix.mul_assoc, jc_p0, Matrix.zero_mul]
  have e8 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, jc * (pp * Z) = jc * Z := fun Z => by
    rw [← Matrix.mul_assoc, jc_pp]
  have e9 : ∀ Z : Matrix (Fin 3) (Fin 3) ℝ, jc * (jc * Z) = -(pp * Z) := fun Z => by
    rw [← Matrix.mul_assoc, jc_jc, Matrix.neg_mul]
  have hG : G = p0 * G + pp * G := by rw [← Matrix.add_mul, p0_add_pp, Matrix.one_mul]
  simp only [act, actAdj, jc_transpose, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc, e1, e2, e3, e4, e5, e6, e7, e8, e9, add_zero, zero_add,
    neg_neg, neg_zero, hBB, hBA, Matrix.mul_sub, Matrix.mul_one]
  conv_rhs => rw [hG]
  abel

/-- **Unitary `W` act by burden isometries.** -/
theorem act_burden {W : Matrix (Fin 3) (Fin 3) ℂ} (hW : W ∈ unitaryGroup (Fin 3) ℂ)
    (G : Matrix (Fin 3) (Fin 3) ℝ) : sumSq (act W G) = sumSq G := by
  have hu : star W * W = 1 := (mem_unitaryGroup_iff').1 hW
  have hre := re_star_mul W
  have him := im_star_mul W
  rw [hu] at hre him
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ).map Complex.re = 1 := by
    ext i j; by_cases h : i = j <;> simp [one_apply, h]
  have h2 : (1 : Matrix (Fin 3) (Fin 3) ℂ).map Complex.im = 0 := by
    ext i j; by_cases h : i = j <;> simp [one_apply, h]
  rw [h1] at hre; rw [h2] at him
  have hBB : (W.map Complex.im)ᵀ * W.map Complex.im =
      1 - (W.map Complex.re)ᵀ * W.map Complex.re := by rw [hre]; abel
  have hBA : (W.map Complex.im)ᵀ * W.map Complex.re =
      (W.map Complex.re)ᵀ * W.map Complex.im := (sub_eq_zero.1 him.symm).symm
  rw [sumSq_trace, sumSq_trace, act_adjoint, actAdj_act hBB hBA]

theorem pp00 : pp 0 0 = 2 / 3 := by norm_num [pp, p0]
theorem jc00 : jc 0 0 = 0 := by simp [jc, dR]
theorem pp10 : pp 1 0 = -1 / 3 := by norm_num [pp, p0]
theorem jc10 : jc 1 0 = (Real.sqrt 3)⁻¹ := by simp [jc, dR]

/-- The action is faithful. -/
theorem act_injective {W W' : Matrix (Fin 3) (Fin 3) ℂ} (h : ∀ G, act W G = act W' G) :
    W = W' := by
  have hentry : ∀ (V : Matrix (Fin 3) (Fin 3) ℂ) (i k l : Fin 3), act V (unit 0 l) i k =
      p0 i 0 * (if k = l then 1 else 0) + pp i 0 * (V k l).re + jc i 0 * (V k l).im := by
    intro V i k l
    simp [act, unit, mul_apply, transpose_apply]
  ext k l
  have h0 := congrFun (congrFun (h (unit 0 l)) 0) k
  have h1 := congrFun (congrFun (h (unit 0 l)) 1) k
  rw [hentry, hentry] at h0 h1
  rw [pp00, jc00] at h0
  rw [pp10, jc10] at h1
  have hre : (W k l).re = (W' k l).re := by linarith
  have him : (W k l).im = (W' k l).im := by
    have : (Real.sqrt 3)⁻¹ * ((W k l).im - (W' k l).im) = 0 := by rw [hre] at h1; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (inv_ne_zero sqrt3_ne)
    · linarith
  exact Complex.ext hre him

/-! ### Offset coordinates for the repository's coupling -/

/-- Offset coordinates of a spine state: `G i k = x (i, i + k)`. -/
def toG (x : Fin 3 × Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => x (i, i + k)

theorem finRotate3 : ∀ i : Fin 3, finRotate 3 i = i + 1 := by decide
theorem finRotate3_symm : ∀ i : Fin 3, (finRotate 3).symm i = i - 1 := by decide

/-- **The repository's coupling in offset coordinates.** For the three-cycle `σ = finRotate 3`,
`tauC σ` (= `SpineJoin.tau σ` in coordinates, `TauHistory.tau_eq_tauC`) acts on offset
coordinates as `G ↦ D G`: the σ × σ orbits are the three offsets, and on each the coupling is the
cycle coupling `D`. -/
theorem tau_offset (x : Fin 3 × Fin 3 → ℝ) : toG (tauC (finRotate 3) x) = dR * toG x := by
  ext i k
  simp only [toG, of_apply, tauC_apply, relabel, Equiv.prodCongr_apply, Equiv.prodCongr_symm,
    Prod.map, finRotate3, finRotate3_symm, mul_apply, Fin.sum_univ_three]
  have e1 : (-1 : Fin 3) = 2 := rfl
  fin_cases i <;> fin_cases k <;> simp [dR, e1] <;> ring

/-- The burden is the same in offset coordinates. -/
theorem burden_offset (x : Fin 3 × Fin 3 → ℝ) : ∑ p, x p ^ 2 = sumSq (toG x) := by
  rw [sumSq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Equiv.sum_comp (Equiv.addLeft i) (fun j => x (i, j) ^ 2)).symm

/-- Row sums of the registration matrix are the row sums in offset coordinates. -/
theorem rowSum_offset (x : Fin 3 × Fin 3 → ℝ) (i : Fin 3) :
    ∑ j, x (i, j) = ∑ k, toG x i k :=
  (Equiv.sum_comp (Equiv.addLeft i) (fun j => x (i, j))).symm

/-- Back from offset coordinates: `x (i, j) = G i (j - i)`. -/
def fromG (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 × Fin 3 → ℝ := fun p => G p.1 (p.2 - p.1)

theorem toG_fromG (G : Matrix (Fin 3) (Fin 3) ℝ) : toG (fromG G) = G := by
  ext i k; simp [toG, fromG]

theorem fromG_toG (x : Fin 3 × Fin 3 → ℝ) : fromG (toG x) = x := by
  funext p; simp [toG, fromG]

/-- The U(3) action read on the spine space `E 3` itself (coordinates `x : Fin 3 × Fin 3 → ℝ`). -/
noncomputable def spineAct (W : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 × Fin 3 → ℝ) :
    Fin 3 × Fin 3 → ℝ :=
  fromG (act W (toG x))

/-- **On the spine space**, every `spineAct W` commutes with the repository's coupling `tauC σ`
of the three-cycle (so with the replay `(1 + λ τσ)⁻¹`), and for unitary `W` preserves the burden
`Σ x²`. -/
theorem spineAct_tau (W : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 × Fin 3 → ℝ) :
    tauC (finRotate 3) (spineAct W x) = spineAct W (tauC (finRotate 3) x) := by
  rw [← fromG_toG (tauC (finRotate 3) (spineAct W x)), tau_offset, spineAct, toG_fromG,
    act_comm, ← tau_offset, spineAct]

theorem spineAct_burden {W : Matrix (Fin 3) (Fin 3) ℂ} (hW : W ∈ unitaryGroup (Fin 3) ℂ)
    (x : Fin 3 × Fin 3 → ℝ) : ∑ p, spineAct W x p ^ 2 = ∑ p, x p ^ 2 := by
  rw [burden_offset, burden_offset, spineAct, toG_fromG, act_burden hW]

/-- **Burden plus the lasting coupling yield SU(3).** The class of complex 3 × 3 matrices whose
action on the spine space `E 3` (offset coordinates) is a burden isometry commuting with the
coupling of the three-cycle satisfies the criterion (frame: the identity). The complex structure
is native: `J = τσ/√3` on the range of the coupling, with `J² = -1` there (`jc_jc`). -/
theorem tau_yields :
    YieldsSU3 {W : Matrix (Fin 3) (Fin 3) ℂ |
      (∀ G, sumSq (act W G) = sumSq G) ∧ ∀ G, dR * act W G = act W (dR * G)} := by
  refine ⟨by simp, 1, 1, Matrix.one_mul 1, fun U hU => ?_⟩
  rw [Matrix.mul_one, Matrix.one_mul]
  exact ⟨act_burden hU.1, act_comm U⟩

/-- The row-constraint direction: registration matrices whose rows sum to zero. -/
def PreservesRows (W : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ G : Matrix (Fin 3) (Fin 3) ℝ, G *ᵥ ones = 0 → act W G *ᵥ ones = 0

theorem act_mulVec_ones (W : Matrix (Fin 3) (Fin 3) ℂ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    act W G *ᵥ ones = p0 *ᵥ (G *ᵥ ones) + pp *ᵥ (G *ᵥ ((W.map Complex.re)ᵀ *ᵥ ones)) +
      jc *ᵥ (G *ᵥ ((W.map Complex.im)ᵀ *ᵥ ones)) := by
  simp only [act, add_mulVec, mulVec_mulVec, Matrix.mul_assoc]

theorem mulVec_e0 (M : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) (i : Fin 3) :
    (M *ᵥ fun j => if j = 0 then s else 0) i = M i 0 * s := by
  simp [mulVec, dotProduct]

theorem mulVec_ones_re (W : Matrix (Fin 3) (Fin 3) ℂ) (a : Fin 3) :
    ((W.map Complex.re)ᵀ *ᵥ ones) a = ((Wᵀ *ᵥ fun _ => (1 : ℂ)) a).re := by
  simp [mulVec, dotProduct, ones, Fin.sum_univ_three]

theorem mulVec_ones_im (W : Matrix (Fin 3) (Fin 3) ℂ) (a : Fin 3) :
    ((W.map Complex.im)ᵀ *ᵥ ones) a = ((Wᵀ *ᵥ fun _ => (1 : ℂ)) a).im := by
  simp [mulVec, dotProduct, ones, Fin.sum_univ_three]

/-- **The closure constraint distinguishes a line.** `W` preserves the row constraint iff `Wᵀ`
fixes the line through the all-ones offset vector. On unitary `W` this is the stabiliser of a
line, `U(1) × U(2)`. -/
theorem preservesRows_iff (W : Matrix (Fin 3) (Fin 3) ℂ) :
    PreservesRows W ↔ ∃ c : ℂ, Wᵀ *ᵥ (fun _ => 1) = fun _ => c := by
  constructor
  · intro h
    have key : ∀ a b : Fin 3,
        ((W.map Complex.re)ᵀ *ᵥ ones) a = ((W.map Complex.re)ᵀ *ᵥ ones) b ∧
        ((W.map Complex.im)ᵀ *ᵥ ones) a = ((W.map Complex.im)ᵀ *ᵥ ones) b := by
      intro a b
      have hv : ∀ v : Fin 3 → ℝ, (unit 0 a - unit 0 b : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v =
          fun i => if i = 0 then v a - v b else 0 := fun v => by
        funext i
        by_cases hi : i = 0 <;>
          simp [unit, mulVec, dotProduct, Matrix.sub_apply, hi, sub_mul, Finset.sum_sub_distrib]
      have hG : (unit 0 a - unit 0 b : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ones = 0 := by
        rw [hv]; funext i; simp [ones]
      have := h _ hG
      rw [act_mulVec_ones, hG, mulVec_zero, zero_add, hv, hv] at this
      generalize (W.map Complex.re)ᵀ *ᵥ ones = R at this ⊢
      generalize (W.map Complex.im)ᵀ *ᵥ ones = I at this ⊢
      have t0 := congrFun this 0
      have t1 := congrFun this 1
      rw [Pi.add_apply, mulVec_e0, mulVec_e0, Pi.zero_apply, pp00, jc00] at t0
      rw [Pi.add_apply, mulVec_e0, mulVec_e0, Pi.zero_apply, pp10, jc10] at t1
      have hR : R a = R b := by linarith
      refine ⟨hR, ?_⟩
      rw [hR, sub_self, mul_zero, zero_add] at t1
      rcases mul_eq_zero.1 t1 with h' | h'
      · exact absurd h' (inv_ne_zero sqrt3_ne)
      · linarith
    refine ⟨(Wᵀ *ᵥ (fun _ => (1 : ℂ))) 0, funext fun a => Complex.ext ?_ ?_⟩
    · rw [← mulVec_ones_re, ← mulVec_ones_re]; exact (key a 0).1
    · rw [← mulVec_ones_im, ← mulVec_ones_im]; exact (key a 0).2
  · rintro ⟨c, hc⟩ G hG
    have hα : (W.map Complex.re)ᵀ *ᵥ ones = c.re • ones := by
      funext a; rw [mulVec_ones_re, hc]; simp [ones]
    have hβ : (W.map Complex.im)ᵀ *ᵥ ones = c.im • ones := by
      funext a; rw [mulVec_ones_im, hc]; simp [ones]
    rw [act_mulVec_ones, hα, hβ]
    simp [mulVec_smul, hG]

/-- Shift and sign matrices: two special unitary matrices with no common eigenvector. -/
def diagS : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, -1, -1]

theorem diagS_mem : diagS ∈ specialUnitaryGroup (Fin 3) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff, diagS, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; fin_cases i <;> simp
  · simp [diagS, det_diagonal, Fin.prod_univ_three]

theorem shift3T_mem : shift3ᵀ ∈ specialUnitaryGroup (Fin 3) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [shift3, mul_apply, Fin.sum_univ_three,
      star_eq_conjTranspose, conjTranspose_apply, one_apply]
  · rw [det_transpose, det_fin_three]; simp [shift3]

theorem no_common_eigvec (v : Fin 3 → ℂ) (a b : ℂ) (ha : shift3 *ᵥ v = a • v)
    (hb : diagS *ᵥ v = b • v) : v = 0 := by
  have a0 := congrFun ha 0; have a1 := congrFun ha 1; have a2 := congrFun ha 2
  have b0 := congrFun hb 0; have b1 := congrFun hb 1; have b2 := congrFun hb 2
  simp [shift3, diagS, mulVec, dotProduct, Fin.sum_univ_three, diagonal] at a0 a1 a2 b0 b1 b2
  by_cases h0 : v 0 = 0
  · have h2 : v 2 = 0 := by rw [a0, h0, mul_zero]
    have h1 : v 1 = 0 := by rw [a2, h2, mul_zero]
    funext i; fin_cases i <;> simp [h0, h1, h2]
  · have hb1 : b = 1 := by
      have := b0; field_simp at this; exact this.symm
    rw [hb1] at b1 b2
    have h1 : v 1 = 0 := by linear_combination -b1 / 2
    exact absurd (by rw [a1, h1, mul_zero]) h0

/-- **The closure constraints break SU(3) on the τσ carrier.** Once the native class must also
preserve the row constraint of `K`, it no longer yields SU(3), in any frame. -/
theorem tau_constrained_not_yields :
    ¬ YieldsSU3 {W : Matrix (Fin 3) (Fin 3) ℂ |
      (∀ G, sumSq (act W G) = sumSq G) ∧ (∀ G, dR * act W G = act W (dR * G)) ∧
        PreservesRows W} := by
  rintro ⟨-, S, Sinv, hS, hall⟩
  have hline : ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∃ c : ℂ,
      Uᵀ *ᵥ (Sᵀ *ᵥ fun _ => 1) = c • (Sᵀ *ᵥ fun _ => 1) := by
    intro U hU
    obtain ⟨c, hc⟩ := (preservesRows_iff _).1 (hall U hU).2.2
    refine ⟨c, ?_⟩
    have hSt : Sᵀ * Sinvᵀ = 1 := by rw [← transpose_mul, hS, transpose_one]
    have := congrArg (fun v => Sᵀ *ᵥ v) hc
    simp only [transpose_mul, mulVec_mulVec, ← Matrix.mul_assoc, hSt, Matrix.one_mul] at this
    rw [mulVec_mulVec, this]
    funext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_comm]
  set v := Sᵀ *ᵥ fun _ => (1 : ℂ)
  have hv : v ≠ 0 := by
    intro h0
    have : Sinvᵀ *ᵥ v = fun _ => 1 := by
      rw [mulVec_mulVec, ← transpose_mul, mul_eq_one_comm.1 hS, transpose_one, one_mulVec]
    rw [h0, mulVec_zero] at this
    exact one_ne_zero (congrFun this 0).symm
  obtain ⟨a, ha⟩ := hline _ shift3T_mem
  obtain ⟨b, hb⟩ := hline _ diagS_mem
  rw [transpose_transpose] at ha
  rw [show diagSᵀ = diagS from diagonal_transpose _] at hb
  exact hv (no_common_eigvec v a b ha hb)

end TauRange

end ToE.NativeSU3
