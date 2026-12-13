import Mathlib
import NativeComplex
import NativeGauge
import RomegaRecipient

/-!
# Which constraints are laws, which symmetry they have, and which readout is R_ω

`NativeComplex` found three different groups for the closure constraints at `n = 4` (σ the
three-cycle fixing one point, lasting sector ℂ⁵): the separate row and column constraints keep
`U(1)² × U(3)`, their joint affine hull keeps `U(2) × U(3)`, the cone K is kept by (at least)
`U(2) × ℤ₃`. This file asks which of these is a symmetry of the *laws* and which only of a
*state*, and which constraint the lasting dynamics actually respects. The admissible family is
defined first, from the repository's own constructions, before any group is tested.

## 1. The native constraint family 𝓕 (any `n`)

* `RowSet` (rows sum to one: conditions F and C), `ColSet` (columns sum to one: condition R at
  closure; `SpineJoin`), `Aff = RowSet ∩ ColSet`, `Nonneg`.
* `K_eq`: the repository's K (`SpineJoin.K`, doubly stochastic registrations) is
  `Nonneg ∩ RowSet ∩ ColSet`. `affineSpan_K`: the affine hull of K is exactly `Aff`.
* `Fam = {K, Aff, RowSet, ColSet}`. `rl π ρ` is the native regauging (independent
  relabellings of possibilities and marks; `BurdenIsStatus`, `NativeGauge`).
  `fam_relabel_fixed`: every member is mapped onto itself by every `rl π ρ`, so the images of K
  under native relabelling are K itself and `fam_closed`: 𝓕 is closed under native relabelling.
* `rl_moves_state`: a relabelling of the marks alone moves the completed identity registration
  (a state in K) while fixing every member of 𝓕: relabellings are symmetries of the laws, not
  of the states.

## 2. Which constraints the lasting replay `(1 + λτσ)⁻¹` respects

* `replay_rowSum`, `replay_colSum`, `replay_RowSet`, `replay_ColSet`, `replay_Aff`: for every
  `n`, every σ and every λ the replay keeps every row-sum and column-sum level. Row, column and
  joint constraints are laws of the τ dynamics.
* `R_order3`: for `σ³ = 1` the replay is `c₀ + c₁ A + c₂ A²` with
  `c₀ = (1+λ²)/(1+3λ²)`, `c₁ = (λ²-λ)/(1+3λ²)`, `c₂ = (λ²+λ)/(1+3λ²)` (A the relabelling
  σ × σ). `replay_K_order3`: for `|λ| ≥ 1` it is a convex combination of relabellings and maps
  K into K (any `n`, any σ of order 3).
* `replay_K_iff` (`n = 4`): for `λ ≠ 0` the replay maps K into K iff `|λ| ≥ 1`. For
  `0 < |λ| < 1` the completed registration of the transposition `(0 3)` acquires a negative
  weight. So whether the cone is a law of the τ dynamics is contingent on λ, which the six
  conditions do not fix (`OperatorSpine` only asks λ > 0); in the full ω step K is enforced by the
  projection (κ part), not by τ.
* `act_comm_R`: every `U(5)` element commutes with the replay. The linear τ dynamics is `U(5)`
  symmetric; its constraint family is not (below).

## 3. Covariance of the laws at `n = 4`

* `image_mem_fam_iff`: if a unitary maps a member of 𝓕 to a member of 𝓕, it maps it to
  itself. The members are told apart by four states of `ker τσ` (`pI` in all four, `pZ` in `Aff`
  but not K, `pR` in `RowSet` only, `pC` in `ColSet` only), and every unitary fixes `ker τσ`
  pointwise (`act_fix`, `fix_mem`). So no element of `U(5)` permutes 𝓕 non-trivially: a law
  symmetry (`LawSym`: maps 𝓕 into 𝓕) is a simultaneous stabiliser, never larger than the
  stabiliser of K.
* `rowSet_image_iff` (`U(1) × U(4)`, row line), `colSet_image_iff` (`U(1) × U(4)`, column line),
  `aff_image_iff` (`U(2) × U(3)`): the three linear readings as exact image equalities.
* `lawSym_iff`, `lawSym_iff_blocks`: `LawSym W` iff W maps K onto K and is block diagonal for
  `{0} ⊔ {1} ⊔ {2, 3, 4}`: the law group is `Stab(K) ∩ (U(1) × U(1) × U(3))`.
* `Wm_not_lawSym`: `-1` (central, in `U(5)`, both `U(1) × U(4)`, `U(1)² × U(3)`, `U(2) × U(3)`;
  `Wm_diag`) does not map K onto K (`act_Wm_pS`: a weight `-1/3` appears). None of these four
  groups is a group of law symmetries.
* `Ws_state_not_law`: the `U(2)` swap of the row and column lines fixes every point of K (a
  symmetry of the state K, element of `U(2) × ℤ₃`) but is not a law symmetry: it breaks the
  row constraint. The state stabiliser `U(2) × ℤ₃` is not a group of law symmetries.
* `U1U1Z3_lawSym`: `diag(a, b, 1, 1, 1) · (ω · 1)^k` (`|a| = |b| = 1`) are law symmetries
  (`Dg_lawSym`, `ω3_lawSym`: `ω · 1` is the relabelling A, `lawSym_mul`).
  Proved: `U(1)² × ℤ₃ ⊆ law group ⊆ Stab(K) ∩ U(1)² × U(3)`. That the law group is exactly
  `U(1)² × ℤ₃` follows from `Stab(K) = U(2) × ℤ₃`, which is computed, not proved
  (`NativeComplex`).

## 4. Readouts

* `count_not_record`: under the six no function of the registration state returns the replay
  count: the count is not a readout of the record.
* `registration_readout`: every record-level quantity of the slices is unchanged by every
  regauging and is constant from the settling replay on.
* `replay_conj`, `replay_iterate_conj`, `tau_conj`, `spine_readout_invariant`: every record-level
  quantity of the spine orbit is unchanged by every pairing-preserving regauging (σ transported to
  `π σ π⁻¹`). The pairing-preserving changes are exactly the diagonal ones
  (`BurdenIsStatus.pairing_change`), and the pairing is the native registration link; under an
  independent change the spine coupling is not a spine coupling (`tau_not_recordLevel`).

## Verdicts

* Native constraint family: proved (built from the conditions; closed under, indeed fixed by,
  native relabelling).
* Covariance of the laws: refuted for `U(5)`, `U(1) × U(4)` (both), `U(1)² × U(3)`,
  `U(2) × U(3)` (by `-1`) and for the state stabiliser `U(2) × ℤ₃` (by the line swap). The law
  group lies between `U(1)² × ℤ₃` and `Stab(K) ∩ U(1)² × U(3)` (proved); equal to
  `U(1)² × ℤ₃` (computed, not proved). Closure breaks the symmetry of the laws; it does not only
  select a state: no `U(5)` element permutes 𝓕, and the K-stabilising `U(2)` is not a law
  symmetry.
* Which reading is law: row, column and joint constraints are laws of the τ dynamics for every
  λ (proved); the cone K is a law of the τ dynamics iff `|λ| ≥ 1` (proved at `n = 4`), so
  contingent on λ, otherwise only a state selection enforced by the κ projection.
* Physical readout: the count is refuted as a readout of the record; registration and spine
  readouts both pass the gauge test (registration with no further data, spine relative to the
  native pairing). The criteria tested (record level, gauge invariance, transport by the
  dynamics) do not separate them: irreducible with respect to these criteria. That no other
  native criterion separates them is not proved. Which recipient the spine readout gives is
  contingent (`RomegaRecipient.sep_holds_model`, `sep_fails_model`).
-/

noncomputable section

namespace ToE.LawSelection

open ToE.SpineJoin (E toE K completed tau tau_skew)
open ToE.ParityAndReversibility (replay replay_spec replay_unique)
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

/-! ## 1. The native constraint family -/

section Family

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Row sums of a spine state. -/
def rowSum (x : E n) (i : n) : ℝ := ∑ j, x (i, j)

/-- Column sums of a spine state. -/
def colSum (x : E n) (j : n) : ℝ := ∑ i, x (i, j)

variable (n) in
/-- The row constraint (conditions F and C: every possibility is registered once, completely). -/
def RowSet : Set (E n) := {x | ∀ i, rowSum x i = 1}

variable (n) in
/-- The column constraint (condition R at closure: every mark is used once). -/
def ColSet : Set (E n) := {x | ∀ j, colSum x j = 1}

variable (n) in
/-- Both together. -/
def Aff : Set (E n) := RowSet n ∩ ColSet n

variable (n) in
/-- Nonnegative weights. -/
def Nonneg : Set (E n) := {x | ∀ p, 0 ≤ x p}

theorem rowSum_add (x y : E n) (i : n) : rowSum (x + y) i = rowSum x i + rowSum y i := by
  simp [rowSum, Finset.sum_add_distrib]

theorem rowSum_smul (c : ℝ) (x : E n) (i : n) : rowSum (c • x) i = c * rowSum x i := by
  simp [rowSum, Finset.mul_sum]

theorem rowSum_sub (x y : E n) (i : n) : rowSum (x - y) i = rowSum x i - rowSum y i := by
  simp [rowSum, Finset.sum_sub_distrib]

theorem colSum_add (x y : E n) (j : n) : colSum (x + y) j = colSum x j + colSum y j := by
  simp [colSum, Finset.sum_add_distrib]

theorem colSum_smul (c : ℝ) (x : E n) (j : n) : colSum (c • x) j = c * colSum x j := by
  simp [colSum, Finset.mul_sum]

theorem colSum_sub (x y : E n) (j : n) : colSum (x - y) j = colSum x j - colSum y j := by
  simp [colSum, Finset.sum_sub_distrib]

/-- **K is built from the conditions**: nonnegativity, the row constraint and the column
constraint. -/
theorem K_eq : K n = Nonneg n ∩ Aff n := by
  ext x
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact ⟨fun p => nonneg_of_mem_doublyStochastic hM,
      fun i => sum_row_of_mem_doublyStochastic hM i,
      fun j => sum_col_of_mem_doublyStochastic hM j⟩
  · rintro ⟨h0, hr, hc⟩
    refine ⟨fun i j => x (i, j), mem_doublyStochastic_iff_sum.2
      ⟨fun i j => h0 (i, j), fun i => hr i, fun j => hc j⟩, ?_⟩
    rfl

/-- Independent relabelling of possibilities (π) and marks (ρ): the native regauging. -/
def rl (π ρ : Equiv.Perm n) : E n ≃ₗᵢ[ℝ] E n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (π.prodCongr ρ)

theorem rl_apply (π ρ : Equiv.Perm n) (x : E n) (p : n × n) :
    rl π ρ x p = x ((π.prodCongr ρ).symm p) := by
  simp [rl, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

theorem rowSum_rl (π ρ : Equiv.Perm n) (x : E n) (i : n) :
    rowSum (rl π ρ x) i = rowSum x (π.symm i) := by
  simp only [rowSum, rl_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map]
  exact Equiv.sum_comp ρ.symm (fun j => x (π.symm i, j))

theorem colSum_rl (π ρ : Equiv.Perm n) (x : E n) (j : n) :
    colSum (rl π ρ x) j = colSum x (ρ.symm j) := by
  simp only [colSum, rl_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map]
  exact Equiv.sum_comp π.symm (fun i => x (i, ρ.symm j))

theorem rl_mem_RowSet (π ρ : Equiv.Perm n) (x : E n) : rl π ρ x ∈ RowSet n ↔ x ∈ RowSet n := by
  simp only [RowSet, Set.mem_ofPred_eq, rowSum_rl]
  exact ⟨fun h i => by simpa using h (π i), fun h i => h _⟩

theorem rl_mem_ColSet (π ρ : Equiv.Perm n) (x : E n) : rl π ρ x ∈ ColSet n ↔ x ∈ ColSet n := by
  simp only [ColSet, Set.mem_ofPred_eq, colSum_rl]
  exact ⟨fun h j => by simpa using h (ρ j), fun h j => h _⟩

theorem rl_mem_Nonneg (π ρ : Equiv.Perm n) (x : E n) : rl π ρ x ∈ Nonneg n ↔ x ∈ Nonneg n := by
  simp only [Nonneg, Set.mem_ofPred_eq, rl_apply]
  exact ⟨fun h p => by have := h (π.prodCongr ρ p); rwa [Equiv.symm_apply_apply] at this,
    fun h p => h _⟩

theorem rl_mem_Aff (π ρ : Equiv.Perm n) (x : E n) : rl π ρ x ∈ Aff n ↔ x ∈ Aff n := by
  simp only [Aff, Set.mem_inter_iff, rl_mem_RowSet, rl_mem_ColSet]

theorem rl_mem_K (π ρ : Equiv.Perm n) (x : E n) : rl π ρ x ∈ K n ↔ x ∈ K n := by
  simp only [K_eq, Set.mem_inter_iff, rl_mem_Nonneg, rl_mem_Aff]

theorem image_eq_of_mem_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : F ≃ₗᵢ[ℝ] F) (S : Set F) (h : ∀ x, e x ∈ S ↔ x ∈ S) : e '' S = S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (h x).2 hx
  · intro hy; exact ⟨e.symm y, (h _).1 (by simpa using hy), by simp⟩

variable (n) in
/-- **The native constraint family 𝓕**: the closure set K, its affine hull (rows and columns
together), the row constraint and the column constraint. -/
def Fam : Set (Set (E n)) := {K n, Aff n, RowSet n, ColSet n}

/-- **Every member of 𝓕 is fixed by every native relabelling σ × ρ.** -/
theorem fam_relabel_fixed (π ρ : Equiv.Perm n) : ∀ S ∈ Fam n, rl π ρ '' S = S := by
  intro S hS
  simp only [Fam, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  rcases hS with rfl | rfl | rfl | rfl
  · exact image_eq_of_mem_iff _ _ (rl_mem_K π ρ)
  · exact image_eq_of_mem_iff _ _ (rl_mem_Aff π ρ)
  · exact image_eq_of_mem_iff _ _ (rl_mem_RowSet π ρ)
  · exact image_eq_of_mem_iff _ _ (rl_mem_ColSet π ρ)

/-- **𝓕 is closed under native relabelling.** -/
theorem fam_closed (π ρ : Equiv.Perm n) : ∀ S ∈ Fam n, rl π ρ '' S ∈ Fam n :=
  fun S hS => by rw [fam_relabel_fixed π ρ S hS]; exact hS

/-- **Relabellings are symmetries of the laws, not of the states**: a relabelling of the marks
alone moves the completed identity registration (a point of K) although it fixes every member
of 𝓕. -/
theorem rl_moves_state {a b : n} (hab : a ≠ b) :
    rl 1 (Equiv.swap a b) (completed 1) ≠ completed 1 ∧
      ∀ S ∈ Fam n, rl 1 (Equiv.swap a b) '' S = S := by
  refine ⟨fun h => ?_, fam_relabel_fixed _ _⟩
  have := congrArg (fun x : E n => x (a, a)) h
  simp only [rl_apply, completed, toE, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_swap, Equiv.swap_apply_left] at this
  simp [hab] at this

/-! ### The affine hull of K is the joint row-and-column set -/

variable (n) in
/-- The uniform registration (every weight `1 / |n|`). -/
def uni : E n := WithLp.toLp 2 (fun _ => (Fintype.card n : ℝ)⁻¹)

theorem rowSum_uni [Nonempty n] (i : n) : rowSum (uni n) i = 1 := by
  simp [rowSum, uni]

theorem colSum_uni [Nonempty n] (j : n) : colSum (uni n) j = 1 := by
  simp [colSum, uni]

variable (n) in
/-- The joint row-and-column set as an affine subspace. -/
def affSub : AffineSubspace ℝ (E n) where
  carrier := Aff n
  smul_vsub_vadd_mem' c p1 p2 p3 h1 h2 h3 := by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [vsub_eq_sub, vadd_eq_add, rowSum_add, rowSum_smul, rowSum_sub, h1.1 i, h2.1 i, h3.1 i]
      ring
    · rw [vsub_eq_sub, vadd_eq_add, colSum_add, colSum_smul, colSum_sub, h1.2 j, h2.2 j, h3.2 j]
      ring

/-- **The affine hull of K is exactly the set of states whose rows and columns each sum to one.**
-/
theorem affineSpan_K [Nonempty n] : (affineSpan ℝ (K n) : Set (E n)) = Aff n := by
  apply Set.Subset.antisymm
  · have : affineSpan ℝ (K n) ≤ affSub n := by
      rw [affineSpan_le, K_eq]; exact Set.inter_subset_right
    exact this
  · intro x hx
    set c : ℝ := (Fintype.card n : ℝ)⁻¹ with hc
    have hc0 : 0 < c := by rw [hc]; exact inv_pos.2 (by exact_mod_cast Fintype.card_pos)
    set C : ℝ := ∑ p, |x p - c| + 1 with hC
    have hC0 : 0 < C := by
      have : 0 ≤ ∑ p, |x p - c| := Finset.sum_nonneg fun p _ => abs_nonneg _
      linarith
    set t : ℝ := c / C with ht
    have ht0 : 0 < t := div_pos hc0 hC0
    set y : E n := uni n + t • (x - uni n) with hy
    have hyK : y ∈ K n := by
      rw [K_eq]
      refine ⟨fun p => ?_, fun i => ?_, fun j => ?_⟩
      · have hp : |x p - c| ≤ C := by
          have := Finset.single_le_sum (f := fun p => |x p - c|) (fun p _ => abs_nonneg _)
            (Finset.mem_univ p)
          linarith
        have hyp : y p = c + t * (x p - c) := by simp [hy, uni, hc]
        rw [hyp]
        have h1 : t * |x p - c| ≤ t * C := mul_le_mul_of_nonneg_left hp ht0.le
        have h2 : t * C = c := by rw [ht]; field_simp
        have h3 : -(t * |x p - c|) ≤ t * (x p - c) := by
          rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) ht0.le
        linarith
      · rw [hy, rowSum_add, rowSum_smul, rowSum_sub, hx.1 i, rowSum_uni]; ring
      · rw [hy, colSum_add, colSum_smul, colSum_sub, hx.2 j, colSum_uni]; ring
    have huK : uni n ∈ K n := by
      rw [K_eq]
      exact ⟨fun p => by simp [uni], fun i => rowSum_uni i, fun j => colSum_uni j⟩
    have hmem := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ (K n)) t⁻¹
      (subset_affineSpan ℝ _ hyK) (subset_affineSpan ℝ _ huK) (subset_affineSpan ℝ _ huK)
    have hx' : t⁻¹ • (y -ᵥ uni n) +ᵥ uni n = x := by
      rw [vsub_eq_sub, vadd_eq_add, hy, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0.ne',
        one_smul, sub_add_cancel]
    rw [← hx']
    exact hmem

end Family

/-! ## 2. Which constraints the lasting replay respects -/

section Dynamics

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The lasting replay `(1 + λ τσ)⁻¹` (`ParityAndReversibility.replay`). -/
def R (σ : Equiv.Perm n) (lam : ℝ) : E n → E n := replay (tau σ) (tau_skew σ) lam

theorem tau_apply' (σ : Equiv.Perm n) (y : E n) (p : n × n) :
    tau σ y p = y ((σ.prodCongr σ).symm p) - y (σ.prodCongr σ p) :=
  ToE.NativeComplex.Tσ_apply σ y p

theorem rowSum_tau (σ : Equiv.Perm n) (y : E n) (i : n) :
    rowSum (tau σ y) i = rowSum y (σ.symm i) - rowSum y (σ i) := by
  simp only [rowSum, tau_apply', Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    Finset.sum_sub_distrib]
  rw [Equiv.sum_comp σ.symm (fun j => y (σ.symm i, j)), Equiv.sum_comp σ (fun j => y (σ i, j))]

theorem colSum_tau (σ : Equiv.Perm n) (y : E n) (j : n) :
    colSum (tau σ y) j = colSum y (σ.symm j) - colSum y (σ j) := by
  simp only [colSum, tau_apply', Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    Finset.sum_sub_distrib]
  rw [Equiv.sum_comp σ.symm (fun i => y (i, σ.symm j)), Equiv.sum_comp σ (fun i => y (i, σ j))]

/-- The skew resolvent on vectors indexed by `n` has trivial kernel. -/
theorem skew_vec_zero (σ : Equiv.Perm n) (lam : ℝ) (d : n → ℝ)
    (h : ∀ i, d i + lam * (d (σ.symm i) - d (σ i)) = 0) (i : n) : d i = 0 := by
  have hsum : ∑ i, d i * (d i + lam * (d (σ.symm i) - d (σ i))) = 0 := by simp [h]
  have hre : ∑ i, d i * d (σ.symm i) = ∑ i, d i * d (σ i) := by
    rw [← Equiv.sum_comp σ (fun i => d i * d (σ.symm i))]
    simp only [Equiv.symm_apply_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have expand : ∀ i, d i * (d i + lam * (d (σ.symm i) - d (σ i))) =
      d i * d i + lam * (d i * d (σ.symm i)) - lam * (d i * d (σ i)) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => expand i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hre, add_sub_cancel_right] at hsum
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (d i))).1 hsum i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.1 this

/-- **The replay keeps every row-sum level.** -/
theorem replay_rowSum (σ : Equiv.Perm n) (lam : ℝ) (x : E n) (c : ℝ)
    (hx : ∀ i, rowSum x i = c) (i : n) : rowSum (R σ lam x) i = c := by
  have hs : R σ lam x + lam • tau σ (R σ lam x) = x := replay_spec (tau σ) (tau_skew σ) lam x
  have key : ∀ i, (rowSum (R σ lam x) i - c) + lam * ((rowSum (R σ lam x) (σ.symm i) - c) -
      (rowSum (R σ lam x) (σ i) - c)) = 0 := by
    intro i
    have := hx i
    rw [← hs, rowSum_add, rowSum_smul, rowSum_tau] at this
    linarith
  have := skew_vec_zero σ lam (fun i => rowSum (R σ lam x) i - c) key i
  linarith

/-- **The replay keeps every column-sum level.** -/
theorem replay_colSum (σ : Equiv.Perm n) (lam : ℝ) (x : E n) (c : ℝ)
    (hx : ∀ j, colSum x j = c) (j : n) : colSum (R σ lam x) j = c := by
  have hs : R σ lam x + lam • tau σ (R σ lam x) = x := replay_spec (tau σ) (tau_skew σ) lam x
  have key : ∀ j, (colSum (R σ lam x) j - c) + lam * ((colSum (R σ lam x) (σ.symm j) - c) -
      (colSum (R σ lam x) (σ j) - c)) = 0 := by
    intro j
    have := hx j
    rw [← hs, colSum_add, colSum_smul, colSum_tau] at this
    linarith
  have := skew_vec_zero σ lam (fun j => colSum (R σ lam x) j - c) key j
  linarith

theorem replay_RowSet (σ : Equiv.Perm n) (lam : ℝ) {x : E n} (hx : x ∈ RowSet n) :
    R σ lam x ∈ RowSet n := replay_rowSum σ lam x 1 hx

theorem replay_ColSet (σ : Equiv.Perm n) (lam : ℝ) {x : E n} (hx : x ∈ ColSet n) :
    R σ lam x ∈ ColSet n := replay_colSum σ lam x 1 hx

/-- **The row, column and joint constraints are laws of the τ dynamics**: for every `n`, every
relative permutation σ and every `λ`. -/
theorem replay_Aff (σ : Equiv.Perm n) (lam : ℝ) {x : E n} (hx : x ∈ Aff n) :
    R σ lam x ∈ Aff n := ⟨replay_RowSet σ lam hx.1, replay_ColSet σ lam hx.2⟩

/-- Coefficients of the order-3 replay as a combination of `1, A, A²`. -/
def c0 (lam : ℝ) : ℝ := (1 + lam ^ 2) / (1 + 3 * lam ^ 2)
def c1 (lam : ℝ) : ℝ := (lam ^ 2 - lam) / (1 + 3 * lam ^ 2)
def c2 (lam : ℝ) : ℝ := (lam ^ 2 + lam) / (1 + 3 * lam ^ 2)

theorem c_sum (lam : ℝ) : c0 lam + c1 lam + c2 lam = 1 := by
  have : (0 : ℝ) < 1 + 3 * lam ^ 2 := by positivity
  simp only [c0, c1, c2]; field_simp; ring

/-- **For `σ³ = 1` the replay is `c₀ + c₁ A + c₂ A²`** (A the relabelling by σ × σ). -/
theorem R_order3 (σ : Equiv.Perm n) (h3 : σ ^ 3 = 1) (lam : ℝ) (x : E n) :
    R σ lam x = c0 lam • x + c1 lam • rl σ σ x + c2 lam • rl (σ * σ) (σ * σ) x := by
  symm
  apply replay_unique
  have hD : (1 + 3 * lam ^ 2) ≠ 0 := by positivity
  ext ⟨a, b⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tau_apply', map_add, map_smul,
    rl_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    ToE.NativeComplex.symm_apply3 σ h3, ToE.NativeComplex.cube_apply σ h3, Equiv.Perm.mul_def,
    Equiv.symm_trans_apply, c0, c1, c2]
  field_simp
  ring

/-- **For `σ³ = 1` and `|λ| ≥ 1` the replay maps K into K**: it is then a convex combination of
the relabellings `1, A, A²`. -/
theorem replay_K_order3 (σ : Equiv.Perm n) (h3 : σ ^ 3 = 1) {lam : ℝ} (hl : 1 ≤ |lam|)
    {x : E n} (hx : x ∈ K n) : R σ lam x ∈ K n := by
  have hD : (0 : ℝ) < 1 + 3 * lam ^ 2 := by positivity
  have hsq : |lam| ≤ lam ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg lam]
  have h0 : 0 ≤ c0 lam := div_nonneg (by positivity) hD.le
  have h1 : 0 ≤ c1 lam := div_nonneg (by linarith [le_abs_self lam]) hD.le
  have h2 : 0 ≤ c2 lam := div_nonneg (by linarith [neg_abs_le lam]) hD.le
  have hA := (rl_mem_K σ σ x).2 hx
  have hB := (rl_mem_K (σ * σ) (σ * σ) x).2 hx
  rw [K_eq] at hx hA hB ⊢
  rw [R_order3 σ h3]
  refine ⟨fun p => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have := hx.1 p; have := hA.1 p; have := hB.1 p
    positivity
  · rw [rowSum_add, rowSum_add, rowSum_smul, rowSum_smul, rowSum_smul, hx.2.1 i, hA.2.1 i,
      hB.2.1 i]
    linarith [c_sum lam]
  · rw [colSum_add, colSum_add, colSum_smul, colSum_smul, colSum_smul, hx.2.2 j, hA.2.2 j,
      hB.2.2 j]
    linarith [c_sum lam]

end Dynamics

/-! ## 3. `n = 4`, σ the three-cycle with one fixed point -/

section N4

open ToE.NativeComplex

/-- Integer arrays for test states (all in `ker τσ` except `vS`). -/
def vI : Fin 4 × Fin 4 → ℤ := fun p => if p.1 = p.2 then 1 else 0
def vZ : Fin 4 × Fin 4 → ℤ := fun p => if p.1 = p.2 then 7 else -1
def vR : Fin 4 × Fin 4 → ℤ := fun p => if p.2 = 3 then 1 else 0
def vC : Fin 4 × Fin 4 → ℤ := fun p => if p.1 = 3 then 1 else 0
def vU : Fin 4 × Fin 4 → ℤ := fun _ => 1
/-- The completed registration of the transposition `(0 3)`. -/
def vS : Fin 4 × Fin 4 → ℤ := fun p => if Equiv.swap (0 : Fin 4) 3 p.1 = p.2 then 1 else 0

theorem T_vI : ∀ a b, Tz vI (a, b) = 0 := by decide +kernel
theorem T_vZ : ∀ a b, Tz vZ (a, b) = 0 := by decide +kernel
theorem T_vR : ∀ a b, Tz vR (a, b) = 0 := by decide +kernel
theorem T_vC : ∀ a b, Tz vC (a, b) = 0 := by decide +kernel
theorem T_vU : ∀ a b, Tz vU (a, b) = 0 := by decide +kernel
theorem rows_vI : ∀ i, dotz (rz i) vI = 1 := by decide +kernel
theorem cols_vI : ∀ j, dotz (cz j) vI = 1 := by decide +kernel
theorem rows_vZ : ∀ i, dotz (rz i) vZ = 4 := by decide +kernel
theorem cols_vZ : ∀ j, dotz (cz j) vZ = 4 := by decide +kernel
theorem rows_vR : ∀ i, dotz (rz i) vR = 1 := by decide +kernel
theorem col3_vR : dotz (cz 3) vR = 4 := by decide +kernel
theorem cols_vC : ∀ j, dotz (cz j) vC = 1 := by decide +kernel
theorem row3_vC : dotz (rz 3) vC = 4 := by decide +kernel
theorem rows_vU : ∀ i, dotz (rz i) vU = 4 := by decide +kernel
theorem cols_vU : ∀ j, dotz (cz j) vU = 4 := by decide +kernel
theorem rows_vS : ∀ i, dotz (rz i) vS = 1 := by decide +kernel
theorem cols_vS : ∀ j, dotz (cz j) vS = 1 := by decide +kernel
theorem nonneg_vI : ∀ p, 0 ≤ vI p := by decide +kernel
theorem nonneg_vS : ∀ p, 0 ≤ vS p := by decide +kernel
theorem vZ_01 : vZ (0, 1) = -1 := by decide
theorem vS_03 : vS (0, 3) = 1 := by decide
theorem TT_vS_03 : Tz (Tz vS) (0, 3) = -2 := by decide +kernel

theorem rowSum_castE (v : Fin 4 × Fin 4 → ℤ) (i : Fin 4) :
    rowSum (castE v) i = (dotz (rz i) v : ℝ) := by
  rw [← inner_castE]; exact rowS_eq _ i

theorem colSum_castE (v : Fin 4 × Fin 4 → ℤ) (j : Fin 4) :
    colSum (castE v) j = (dotz (cz j) v : ℝ) := by
  rw [← inner_castE]; exact colS_eq _ j

theorem T_castE_zero {v : Fin 4 × Fin 4 → ℤ} (h : ∀ a b, Tz v (a, b) = 0) :
    Tσ σ4 (castE v) = 0 := by
  rw [T_castE]; ext ⟨a, b⟩; simp [castE_apply, h a b]

/-- The four fixed test states. -/
def pI : E (Fin 4) := castE vI
def pZ : E (Fin 4) := (1 / 4 : ℝ) • castE vZ
def pR : E (Fin 4) := castE vR
def pC : E (Fin 4) := castE vC
def pU : E (Fin 4) := (1 / 4 : ℝ) • castE vU

theorem ker_pI : Tσ σ4 pI = 0 := T_castE_zero T_vI
theorem ker_pZ : Tσ σ4 pZ = 0 := by rw [pZ, map_smul, T_castE_zero T_vZ, smul_zero]
theorem ker_pR : Tσ σ4 pR = 0 := T_castE_zero T_vR
theorem ker_pC : Tσ σ4 pC = 0 := T_castE_zero T_vC
theorem ker_pU : Tσ σ4 pU = 0 := by rw [pU, map_smul, T_castE_zero T_vU, smul_zero]

theorem pI_K : pI ∈ K (Fin 4) := by
  rw [K_eq]
  refine ⟨fun p => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [pI, castE_apply]; exact_mod_cast nonneg_vI p
  · rw [pI, rowSum_castE, rows_vI]; simp
  · rw [pI, colSum_castE, cols_vI]; simp

theorem pZ_Aff : pZ ∈ Aff (Fin 4) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [pZ, rowSum_smul, rowSum_castE, rows_vZ]; norm_num
  · rw [pZ, colSum_smul, colSum_castE, cols_vZ]; norm_num

theorem pZ_not_K : pZ ∉ K (Fin 4) := by
  rw [K_eq]
  intro h
  have := h.1 (0, 1)
  simp only [pZ, PiLp.smul_apply, castE_apply, vZ_01, smul_eq_mul] at this
  norm_num at this

theorem pR_Row : pR ∈ RowSet (Fin 4) := fun i => by rw [pR, rowSum_castE, rows_vR]; simp

theorem pR_not_Col : pR ∉ ColSet (Fin 4) := fun h => by
  have := h 3; rw [pR, colSum_castE, col3_vR] at this; norm_num at this

theorem pC_Col : pC ∈ ColSet (Fin 4) := fun j => by rw [pC, colSum_castE, cols_vC]; simp

theorem pC_not_Row : pC ∉ RowSet (Fin 4) := fun h => by
  have := h 3; rw [pC, rowSum_castE, row3_vC] at this; norm_num at this

theorem pU_Row : ∀ i, ⟪castE (rz i), pU⟫_ℝ = 1 := fun i => by
  rw [pU, inner_smul_right, inner_castE, rows_vU]; norm_num

theorem pU_Col : ∀ j, ⟪castE (cz j), pU⟫_ℝ = 1 := fun j => by
  rw [pU, inner_smul_right, inner_castE, cols_vU]; norm_num

/-! ### Unitaries act injectively and fix `ker τσ` -/

variable {W : Matrix (Fin 5) (Fin 5) ℂ}

theorem act_star_act (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) (x : E (Fin 4)) :
    act J4 e4 (star W) (act J4 e4 W x) = x := by
  rw [← act_mul frame4, (Matrix.mem_unitaryGroup_iff').1 hW, act_one]

theorem act_act_star (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) (x : E (Fin 4)) :
    act J4 e4 W (act J4 e4 (star W) x) = x := by
  rw [← act_mul frame4, (Matrix.mem_unitaryGroup_iff).1 hW, act_one]

theorem act_injective (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    Function.Injective (act J4 e4 W) := fun x y h => by
  rw [← act_star_act hW x, h, act_star_act hW y]

theorem act_fix (W : Matrix (Fin 5) (Fin 5) ℂ) {p : E (Fin 4)} (hp : Tσ σ4 p = 0) :
    act J4 e4 W p = p := act_ker frame4 W ((J4_ker_iff p).2 hp)

/-- A state of `ker τσ` lies in the image of `S` iff it lies in `S`. -/
theorem fix_mem (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) (S : Set (E (Fin 4))) {p : E (Fin 4)}
    (hp : Tσ σ4 p = 0) : p ∈ act J4 e4 W '' S ↔ p ∈ S := by
  constructor
  · rintro ⟨q, hq, hqp⟩
    rw [← act_fix W hp] at hqp
    rwa [act_injective hW hqp] at hq
  · intro h; exact ⟨p, h, act_fix W hp⟩

/-- **No unitary permutes 𝓕 non-trivially**: if it maps a member of 𝓕 to a member of 𝓕, it
maps it to itself (the members are told apart by states of `ker τσ`, which every unitary fixes).
-/
theorem image_mem_fam_iff (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) {S : Set (E (Fin 4))}
    (hS : S ∈ Fam (Fin 4)) : act J4 e4 W '' S ∈ Fam (Fin 4) ↔ act J4 e4 W '' S = S := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact hS⟩
  have key : ∀ S', act J4 e4 W '' S = S' → ∀ p, Tσ σ4 p = 0 → (p ∈ S ↔ p ∈ S') := by
    rintro S' rfl p hp; exact (fix_mem hW S hp).symm
  have hAffK : ∀ x, x ∈ K (Fin 4) → x ∈ Aff (Fin 4) := fun x hx => by
    rw [K_eq] at hx; exact hx.2
  simp only [Fam, Set.mem_insert_iff, Set.mem_singleton_iff] at hS h
  rcases hS with rfl | rfl | rfl | rfl <;> rcases h with h | h | h | h <;>
    first
    | exact h
    | (have hI := key _ h pI ker_pI; have hZ := key _ h pZ ker_pZ
       have hR := key _ h pR ker_pR; have hC := key _ h pC ker_pC
       have := pI_K; have := pZ_Aff; have := pZ_not_K; have := pR_Row; have := pR_not_Col
       have := pC_Col; have := pC_not_Row
       have := hAffK pI pI_K
       simp only [Aff, Set.mem_inter_iff] at *
       tauto)

/-- Symmetry of the laws: `W` maps every member of 𝓕 to a member of 𝓕. -/
def LawSym (W : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  ∀ S ∈ Fam (Fin 4), act J4 e4 W '' S ∈ Fam (Fin 4)

/-! ### The row, column and joint readings as image equalities -/

theorem affine_image {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*}
    (v : ι → F) (U V : F →ₗ[ℝ] F) (hUV : ∀ x, U (V x) = x) (u : F) (hu : ∀ i, ⟪v i, u⟫_ℝ = 1)
    (hUu : U u = u) (hVu : V u = u)
    (hU : ∀ x, (∀ i, ⟪v i, x⟫_ℝ = 0) → ∀ i, ⟪v i, U x⟫_ℝ = 0)
    (hV : ∀ x, (∀ i, ⟪v i, x⟫_ℝ = 0) → ∀ i, ⟪v i, V x⟫_ℝ = 0) :
    U '' {x | ∀ i, ⟪v i, x⟫_ℝ = 1} = {x | ∀ i, ⟪v i, x⟫_ℝ = 1} := by
  have into : ∀ Y : F →ₗ[ℝ] F, Y u = u →
      (∀ x, (∀ i, ⟪v i, x⟫_ℝ = 0) → ∀ i, ⟪v i, Y x⟫_ℝ = 0) →
      ∀ x, (∀ i, ⟪v i, x⟫_ℝ = 1) → ∀ i, ⟪v i, Y x⟫_ℝ = 1 := by
    intro Y hYu hY x hx i
    have hd : ∀ i, ⟪v i, x - u⟫_ℝ = 0 := fun i => by rw [inner_sub_right, hx i, hu i, sub_self]
    have : Y x = u + Y (x - u) := by rw [map_sub, hYu, add_sub_cancel]
    rw [this, inner_add_right, hu i, hY _ hd i, add_zero]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact into U hUu hU x hx
  · intro hy; exact ⟨V y, into V hVu hV y hy, hUV y⟩

theorem pres_of_image {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*}
    (v : ι → F) (U : F →ₗ[ℝ] F) (u : F) (hu : ∀ i, ⟪v i, u⟫_ℝ = 1) (hUu : U u = u)
    (h : U '' {x | ∀ i, ⟪v i, x⟫_ℝ = 1} = {x | ∀ i, ⟪v i, x⟫_ℝ = 1}) :
    ∀ x, (∀ i, ⟪v i, x⟫_ℝ = 0) → ∀ i, ⟪v i, U x⟫_ℝ = 0 := by
  intro x hx i
  have hm : u + x ∈ {x | ∀ i, ⟪v i, x⟫_ℝ = 1} := fun i => by
    rw [inner_add_right, hu i, hx i, add_zero]
  have : U (u + x) ∈ {x | ∀ i, ⟪v i, x⟫_ℝ = 1} := h ▸ ⟨_, hm, rfl⟩
  have h1 := this i
  rw [map_add, hUu, inner_add_right, hu i] at h1
  linarith

theorem RowSet_eq : RowSet (Fin 4) = {x | ∀ i, ⟪castE (rz i), x⟫_ℝ = 1} :=
  Set.ext fun x => forall_congr' fun i => by rw [← rowS_eq]; rfl

theorem ColSet_eq : ColSet (Fin 4) = {x | ∀ j, ⟪castE (cz j), x⟫_ℝ = 1} :=
  Set.ext fun x => forall_congr' fun j => by rw [← colS_eq]; rfl

/-- Row and column constraint vectors together. -/
def rc : Fin 4 ⊕ Fin 4 → E (Fin 4) := Sum.elim (fun i => castE (rz i)) (fun j => castE (cz j))

theorem Aff_eq : Aff (Fin 4) = {x | ∀ k, ⟪rc k, x⟫_ℝ = 1} := by
  rw [Aff, RowSet_eq, ColSet_eq]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, rc, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem presRows_iff (U : E (Fin 4) →ₗ[ℝ] E (Fin 4)) :
    PresRows U ↔ ∀ x, (∀ i, ⟪castE (rz i), x⟫_ℝ = 0) → ∀ i, ⟪castE (rz i), U x⟫_ℝ = 0 := by
  simp only [PresRows, rowS_eq]

theorem presCols_iff (U : E (Fin 4) →ₗ[ℝ] E (Fin 4)) :
    PresCols U ↔ ∀ x, (∀ j, ⟪castE (cz j), x⟫_ℝ = 0) → ∀ j, ⟪castE (cz j), U x⟫_ℝ = 0 := by
  simp only [PresCols, colS_eq]

theorem presJoint_iff (U : E (Fin 4) →ₗ[ℝ] E (Fin 4)) :
    PresJoint U ↔ ∀ x, (∀ k, ⟪rc k, x⟫_ℝ = 0) → ∀ k, ⟪rc k, U x⟫_ℝ = 0 := by
  simp only [PresJoint, rowS_eq, colS_eq, rc, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem pU_rc : ∀ k, ⟪rc k, pU⟫_ℝ = 1 := by
  simp only [rc, Sum.forall, Sum.elim_inl, Sum.elim_inr]; exact ⟨pU_Row, pU_Col⟩

/-- **Row reading: `U(1) × U(4)`.** A unitary maps the row constraint set onto itself iff it
keeps the row line. -/
theorem rowSet_image_iff (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    act J4 e4 W '' RowSet (Fin 4) = RowSet (Fin 4) ↔ ∀ l, l ≠ 0 → W 0 l = 0 ∧ W l 0 = 0 := by
  rw [RowSet_eq, ← rows_unitary hW, presRows_iff]
  constructor
  · exact pres_of_image _ _ pU pU_Row (act_fix W ker_pU)
  · intro h
    have hs : star W ∈ Matrix.unitaryGroup (Fin 5) ℂ := Unitary.star_mem hW
    have hb : ∀ l, l ≠ 0 → star W 0 l = 0 ∧ star W l 0 = 0 := by
      have := (rows_unitary hW).1 ((presRows_iff _).2 h)
      intro l hl
      simp [Matrix.star_apply, (this l hl).1, (this l hl).2]
    have h' := (presRows_iff _).1 ((rows_unitary hs).2 hb)
    exact affine_image _ _ _ (act_act_star hW) pU pU_Row (act_fix W ker_pU)
      (act_fix _ ker_pU) h h'

/-- **Column reading: `U(1) × U(4)`** (the column line). -/
theorem colSet_image_iff (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    act J4 e4 W '' ColSet (Fin 4) = ColSet (Fin 4) ↔ ∀ l, l ≠ 1 → W 1 l = 0 ∧ W l 1 = 0 := by
  rw [ColSet_eq, ← cols_unitary hW, presCols_iff]
  constructor
  · exact pres_of_image _ _ pU pU_Col (act_fix W ker_pU)
  · intro h
    have hs : star W ∈ Matrix.unitaryGroup (Fin 5) ℂ := Unitary.star_mem hW
    have hb : ∀ l, l ≠ 1 → star W 1 l = 0 ∧ star W l 1 = 0 := by
      have := (cols_unitary hW).1 ((presCols_iff _).2 h)
      intro l hl
      simp [Matrix.star_apply, (this l hl).1, (this l hl).2]
    have h' := (presCols_iff _).1 ((cols_unitary hs).2 hb)
    exact affine_image _ _ _ (act_act_star hW) pU pU_Col (act_fix W ker_pU)
      (act_fix _ ker_pU) h h'

/-- **Joint (affine hull) reading: `U(2) × U(3)`.** -/
theorem aff_image_iff (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    act J4 e4 W '' Aff (Fin 4) = Aff (Fin 4) ↔
      ∀ k l, (k = 0 ∨ k = 1) → l ≠ 0 → l ≠ 1 → W k l = 0 ∧ W l k = 0 := by
  rw [Aff_eq, ← joint_unitary hW, presJoint_iff]
  constructor
  · exact pres_of_image _ _ pU pU_rc (act_fix W ker_pU)
  · intro h
    have hs : star W ∈ Matrix.unitaryGroup (Fin 5) ℂ := Unitary.star_mem hW
    have hb : ∀ k l, (k = 0 ∨ k = 1) → l ≠ 0 → l ≠ 1 → star W k l = 0 ∧ star W l k = 0 := by
      have := (joint_unitary hW).1 ((presJoint_iff _).2 h)
      intro k l hk hl0 hl1
      simp [Matrix.star_apply, (this k l hk hl0 hl1).1, (this k l hk hl0 hl1).2]
    have h' := (presJoint_iff _).1 ((joint_unitary hs).2 hb)
    exact affine_image _ _ _ (act_act_star hW) pU pU_rc (act_fix W ker_pU)
      (act_fix _ ker_pU) h h'

/-- **Symmetry of the laws = simultaneous stabiliser.** A unitary maps 𝓕 into 𝓕 iff it maps K,
the row constraint and the column constraint each onto itself. -/
theorem lawSym_iff (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    LawSym W ↔ act J4 e4 W '' K (Fin 4) = K (Fin 4) ∧
      act J4 e4 W '' RowSet (Fin 4) = RowSet (Fin 4) ∧
      act J4 e4 W '' ColSet (Fin 4) = ColSet (Fin 4) := by
  have mK : K (Fin 4) ∈ Fam (Fin 4) := by simp [Fam]
  have mA : Aff (Fin 4) ∈ Fam (Fin 4) := by simp [Fam]
  have mR : RowSet (Fin 4) ∈ Fam (Fin 4) := by simp [Fam]
  have mC : ColSet (Fin 4) ∈ Fam (Fin 4) := by simp [Fam]
  constructor
  · intro h
    exact ⟨(image_mem_fam_iff hW mK).1 (h _ mK), (image_mem_fam_iff hW mR).1 (h _ mR),
      (image_mem_fam_iff hW mC).1 (h _ mC)⟩
  · rintro ⟨hK, hR, hC⟩ S hS
    have hA : act J4 e4 W '' Aff (Fin 4) = Aff (Fin 4) := by
      rw [Aff, Set.image_inter (act_injective hW), hR, hC]
    simp only [Fam, Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · rw [hK]; exact mK
    · rw [hA]; exact mA
    · rw [hR]; exact mR
    · rw [hC]; exact mC

/-- **The law symmetries inside `U(5)`: `Stab(K) ∩ (U(1) × U(1) × U(3))`.** -/
theorem lawSym_iff_blocks (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    LawSym W ↔ act J4 e4 W '' K (Fin 4) = K (Fin 4) ∧
      (∀ l, l ≠ 0 → W 0 l = 0 ∧ W l 0 = 0) ∧ (∀ l, l ≠ 1 → W 1 l = 0 ∧ W l 1 = 0) := by
  rw [lawSym_iff hW, rowSet_image_iff hW, colSet_image_iff hW]

/-! ### Explicit elements -/

/-- The central element `-1` of `U(5)`. -/
def Wm : Matrix (Fin 5) (Fin 5) ℂ := (-1 : ℂ) • 1

theorem Wm_unitary : Wm ∈ Matrix.unitaryGroup (Fin 5) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Wm, star_smul, star_one, smul_mul_smul_comm, one_mul]
  simp

/-- `-1` is diagonal, so it lies in `U(5)`, both `U(1) × U(4)`, `U(1)² × U(3)` and
`U(2) × U(3)`. -/
theorem Wm_diag : ∀ k l, k ≠ l → Wm k l = 0 := fun k l h => by simp [Wm, h]

theorem act_Wm (x : E (Fin 4)) : act J4 e4 Wm x = x + (2 / 3 : ℝ) • Tσ σ4 (Tσ σ4 x) := by
  have hJ : J4 (Phi J4 e4 (chiL J4 e4 x)) = J4 x := by
    have := span4 x; rw [map_sub, sub_eq_zero] at this; exact this.symm
  have hP : Phi J4 e4 (chiL J4 e4 x) = -J4 (J4 x) := by
    rw [← hJ, JJ_Phi frame4, neg_neg]
  rw [Wm, act_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Phi_csmul frame4, hJ, hP]
  simp only [J4_eq, LinearMap.smul_apply, map_smul, Complex.neg_re, Complex.one_re,
    Complex.neg_im, Complex.one_im, neg_zero, smul_smul]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hi : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by rw [← mul_inv, h3]; norm_num
  rw [hi]
  module

theorem pS_K : castE vS ∈ K (Fin 4) := by
  rw [K_eq]
  refine ⟨fun p => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [castE_apply]; exact_mod_cast nonneg_vS p
  · rw [rowSum_castE, rows_vS]; simp
  · rw [colSum_castE, cols_vS]; simp

/-- `-1` sends the completed registration of `(0 3)` out of K: its `(0, 3)` weight becomes
`-1/3`. -/
theorem act_Wm_pS : act J4 e4 Wm (castE vS) (0, 3) = -1 / 3 := by
  rw [act_Wm, T_castE, T_castE]
  simp only [PiLp.add_apply, PiLp.smul_apply, castE_apply, vS_03, TT_vS_03, smul_eq_mul]
  norm_num

/-- **`-1` is not a symmetry of the laws**: it does not map K onto K. Hence none of `U(5)`,
`U(1) × U(4)` (either line), `U(1)² × U(3)`, `U(2) × U(3)` is a group of law symmetries. -/
theorem Wm_not_lawSym : act J4 e4 Wm '' K (Fin 4) ≠ K (Fin 4) ∧ ¬ LawSym Wm := by
  have hK : act J4 e4 Wm '' K (Fin 4) ≠ K (Fin 4) := by
    intro h
    have hm : act J4 e4 Wm (castE vS) ∈ K (Fin 4) := h ▸ ⟨_, pS_K, rfl⟩
    rw [K_eq] at hm
    have := hm.1 (0, 3)
    rw [act_Wm_pS] at this
    norm_num at this
  exact ⟨hK, fun h => hK ((lawSym_iff Wm_unitary).1 h).1⟩

/-- The swap of the row line and the column line (a `U(2)` element on the block `{0, 1}`). -/
def Ws : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun k l => if Equiv.swap (0 : Fin 5) 1 k = l then 1 else 0

theorem Ws_unitary : Ws ∈ Matrix.unitaryGroup (Fin 5) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [Ws, Matrix.mul_apply, Fin.sum_univ_five, Matrix.star_apply, Equiv.swap_apply_def]

theorem Ws_outside : ∀ k l, (k ≠ 0 ∧ k ≠ 1) ∨ (l ≠ 0 ∧ l ≠ 1) →
    Ws k l = if k = l then 1 else 0 := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp_all [Ws, Equiv.swap_apply_def]

/-- **The `U(2)` swap is a symmetry of the state K (it fixes every point of K) but not of the
laws**: it does not keep the row constraint. -/
theorem Ws_state_not_law :
    (∀ x ∈ K (Fin 4), act J4 e4 Ws x = x) ∧ act J4 e4 Ws '' K (Fin 4) = K (Fin 4) ∧
      ¬ LawSym Ws := by
  have hfix : ∀ x ∈ K (Fin 4), act J4 e4 Ws x = x := by
    rintro x ⟨M, hM, rfl⟩; exact cone_fixed_U2 Ws Ws_outside hM
  refine ⟨hfix, ?_, fun h => ?_⟩
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [hfix x hx]; exact hx
    · intro hy; exact ⟨y, hy, hfix y hy⟩
  · have := ((lawSym_iff_blocks Ws_unitary).1 h).2.1 1 (by decide)
    simp [Ws, Equiv.swap_apply_def] at this

/-- Phases on the row line and the column line. -/
def Dg (a b : ℂ) : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal ![a, b, 1, 1, 1]

theorem Dg_unitary {a b : ℂ} (ha : star a * a = 1) (hb : star b * b = 1) :
    Dg a b ∈ Matrix.unitaryGroup (Fin 5) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Dg, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp <;> first | exact ha | exact hb

/-- **The relabelling `ω · 1 = A` is a symmetry of the laws.** -/
theorem ω3_lawSym : LawSym (ω3 • 1) := by
  intro S hS
  have : ⇑(act J4 e4 (ω3 • 1)) = ⇑(rl σ4 σ4) := by
    funext x; rw [act_ω3]; ext p; rw [rl_apply]; rfl
  rw [this, fam_relabel_fixed σ4 σ4 S hS]; exact hS

/-- **Phases on the two constraint lines are symmetries of the laws.** -/
theorem Dg_lawSym {a b : ℂ} (ha : star a * a = 1) (hb : star b * b = 1) : LawSym (Dg a b) := by
  have hW := Dg_unitary ha hb
  have hout : ∀ k l, (k ≠ 0 ∧ k ≠ 1) ∨ (l ≠ 0 ∧ l ≠ 1) →
      Dg a b k l = if k = l then 1 else 0 := by
    intro k l h
    fin_cases k <;> fin_cases l <;> simp_all [Dg]
  have hfix : ∀ x ∈ K (Fin 4), act J4 e4 (Dg a b) x = x := by
    rintro x ⟨M, hM, rfl⟩; exact cone_fixed_U2 _ hout hM
  refine (lawSym_iff_blocks hW).2 ⟨?_, fun l hl => ?_, fun l hl => ?_⟩
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [hfix x hx]; exact hx
    · intro hy; exact ⟨y, hy, hfix y hy⟩
  · exact ⟨Matrix.diagonal_apply_ne _ (Ne.symm hl), Matrix.diagonal_apply_ne _ hl⟩
  · exact ⟨Matrix.diagonal_apply_ne _ (Ne.symm hl), Matrix.diagonal_apply_ne _ hl⟩

/-- Law symmetries compose. -/
theorem lawSym_mul {W W' : Matrix (Fin 5) (Fin 5) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ)
    (hW' : W' ∈ Matrix.unitaryGroup (Fin 5) ℂ) (h : LawSym W) (h' : LawSym W') :
    LawSym (W * W') := by
  have hmul : ∀ S : Set (E (Fin 4)), act J4 e4 (W * W') '' S = act J4 e4 W '' (act J4 e4 W' '' S) := by
    intro S; rw [Set.image_image]; congr 1; funext x; exact act_mul frame4 W W' x
  obtain ⟨hK, hR, hC⟩ := (lawSym_iff hW).1 h
  obtain ⟨hK', hR', hC'⟩ := (lawSym_iff hW').1 h'
  refine (lawSym_iff (Submonoid.mul_mem _ hW hW')).2 ⟨?_, ?_, ?_⟩
  · rw [hmul, hK', hK]
  · rw [hmul, hR', hR]
  · rw [hmul, hC', hC]

theorem ω3_unitary' : ω3 • (1 : Matrix (Fin 5) (Fin 5) ℂ) ∈ Matrix.unitaryGroup (Fin 5) ℂ :=
  ω3_unitary

/-- **`U(1) × U(1) × ℤ₃` consists of law symmetries**: `diag(a, b, 1, 1, 1) · (ω · 1)^k`. -/
theorem U1U1Z3_lawSym {a b : ℂ} (ha : star a * a = 1) (hb : star b * b = 1) (k : ℕ) :
    LawSym (Dg a b * (ω3 • (1 : Matrix (Fin 5) (Fin 5) ℂ)) ^ k) := by
  have hpow : ∀ k : ℕ, (ω3 • (1 : Matrix (Fin 5) (Fin 5) ℂ)) ^ k ∈ Matrix.unitaryGroup (Fin 5) ℂ ∧
      LawSym ((ω3 • (1 : Matrix (Fin 5) (Fin 5) ℂ)) ^ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [pow_zero]; exact Submonoid.one_mem _, fun S hS => ?_⟩
      have : ⇑(act J4 e4 ((ω3 • (1 : Matrix (Fin 5) (Fin 5) ℂ)) ^ 0)) = id := by
        funext x; rw [pow_zero]; exact act_one x
      rw [this, Set.image_id]; exact hS
    | succ k ih =>
      rw [pow_succ]
      exact ⟨Submonoid.mul_mem _ ih.1 ω3_unitary,
        lawSym_mul ih.1 ω3_unitary ih.2 ω3_lawSym⟩
  exact lawSym_mul (Dg_unitary ha hb) (hpow k).1 (Dg_lawSym ha hb) (hpow k).2

/-! ### The replay at `n = 4` -/

theorem vS_p1 : vS ((σ4.prodCongr σ4).symm (1, 3)) = 1 := by decide
theorem vS_p1' : vS (((σ4 * σ4).prodCongr (σ4 * σ4)).symm (1, 3)) = 0 := by decide
theorem vS_p1'' : vS (1, 3) = 0 := by decide
theorem vS_p2 : vS ((σ4.prodCongr σ4).symm (2, 3)) = 0 := by decide
theorem vS_p2' : vS (((σ4 * σ4).prodCongr (σ4 * σ4)).symm (2, 3)) = 1 := by decide
theorem vS_p2'' : vS (2, 3) = 0 := by decide

/-- **The τ replay keeps K iff `|λ| ≥ 1`** (`n = 4`, σ the three-cycle; `λ ≠ 0`). For
`0 < |λ| < 1` the completed registration of `(0 3)` is sent out of K. -/
theorem replay_K_iff {lam : ℝ} (hl : lam ≠ 0) :
    (∀ x ∈ K (Fin 4), R σ4 lam x ∈ K (Fin 4)) ↔ 1 ≤ |lam| := by
  constructor
  · intro h
    by_contra hlt0
    have hlt : |lam| < 1 := not_le.1 hlt0
    have hD : (0 : ℝ) < 1 + 3 * lam ^ 2 := by positivity
    have hm := h _ pS_K
    rw [K_eq, R_order3 σ4 σ4_cube] at hm
    rcases lt_or_gt_of_ne hl with hneg | hpos
    · have := hm.1 (2, 3)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rl_apply, castE_apply, vS_p2,
        vS_p2', vS_p2''] at this
      have hc : c2 lam < 0 := div_neg_of_neg_of_pos (by
        have : -1 < lam := by linarith [neg_abs_le lam]
        nlinarith) hD
      push_cast at this
      linarith
    · have := hm.1 (1, 3)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rl_apply, castE_apply, vS_p1,
        vS_p1', vS_p1''] at this
      have hc : c1 lam < 0 := div_neg_of_neg_of_pos (by
        have : lam < 1 := by linarith [le_abs_self lam]
        nlinarith) hD
      push_cast at this
      linarith
  · intro h x hx; exact replay_K_order3 σ4 σ4_cube h hx

/-- **Every `U(5)` element commutes with the τ replay**: the linear τ dynamics is `U(5)`
symmetric, although its constraint family is not. -/
theorem act_comm_R (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) (lam : ℝ) (x : E (Fin 4)) :
    act J4 e4 W (R σ4 lam x) = R σ4 lam (act J4 e4 W x) := by
  have hc := ((n4_U5 (act J4 e4 W)).2 ⟨W, hW, rfl⟩).2.1
  have hT : ∀ y, act J4 e4 W (tau σ4 y) = tau σ4 (act J4 e4 W y) := fun y => by
    have := congrArg (fun F => F y) hc
    simpa [Module.End.mul_apply, Tσ] using this
  apply replay_unique
  conv_lhs => rw [← replay_spec (tau σ4) (tau_skew σ4) lam x]
  rw [map_add, map_smul, hT]
  rfl

end N4

/-! ## 4. Readouts -/

section Readout

open ToE.SixConditions ToE.ReplayFixed ToE.BurdenIsStatus

/-- **The count is not a readout of the record**: under the six, no function of the
registration state returns the replay count. -/
theorem count_not_record (s : System) (hP : P s) :
    ¬ ∃ f : Set (s.Ω × s.Λ) → ℕ, ∀ t, f (state s t) = t := by
  rintro ⟨f, hf⟩
  exact ToE.RomegaRecipient.registration_state_not_injective s hP
    (fun a b h => by rw [← hf a, ← hf b, h])

/-- **The registration readout is gauge invariant and eventually constant.** For every
record-level quantity `Q` of the slices: its value at every replay is unchanged by every
regauging (independent relabellings at each replay), and from the settling replay on it is
constant. -/
theorem registration_readout {n : Type} [Fintype n] [DecidableEq n] (s : System) (hP : P s)
    (Q : (n × n → ℝ) → ℝ) (hQ : RecordLevel Q) :
    ∃ N, ∀ (F : ToE.NativeGauge.Frame ℕ n s.Ω s.Λ) (g h : ℕ → Equiv.Perm n) (t : ℕ),
      Q (coords (slice s t) ((ToE.NativeGauge.regauge F g h).a t)
          ((ToE.NativeGauge.regauge F g h).b t)) = Q (coords (slice s t) (F.a t) (F.b t)) ∧
      (N ≤ t → Q (coords (slice s t) (F.a t) (F.b t)) =
        Q (coords (slice s N) (F.a N) (F.b N))) := by
  obtain ⟨N, hN⟩ := ToE.RomegaRecipient.state_eventually_const s hP
  refine ⟨N, fun F g h t => ⟨hQ _ _ _ _ _, fun ht => ?_⟩⟩
  rw [hQ (slice s t) (F.a t) (F.a N) (F.b t) (F.b N)]
  have hreg : ∀ x l, s.reg x l t ↔ s.reg x l N := fun x l => by
    have := congrArg (fun S => (x, l) ∈ S) (hN t ht)
    simpa [state] using this
  congr 1
  funext p
  simp only [coords, slice]
  have := hreg ((F.a N).symm p.1) ((F.b N).symm p.2)
  split_ifs <;> first | rfl | (exfalso; tauto)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Replays are transported by any burden isometry that transports the coupling. -/
theorem replay_conj (Φ : F ≃ₗᵢ[ℝ] F) (T T' : F →L[ℝ] F) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0)
    (hT' : ∀ y, ⟪T' y, y⟫_ℝ = 0) (h : ∀ x, T' (Φ x) = Φ (T x)) (lam : ℝ) (x : F) :
    replay T' hT' lam (Φ x) = Φ (replay T hT lam x) := by
  symm
  apply replay_unique
  conv_lhs => rw [← replay_spec T hT lam x]
  rw [map_add, map_smul, h]

theorem replay_iterate_conj (Φ : F ≃ₗᵢ[ℝ] F) (T T' : F →L[ℝ] F) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0)
    (hT' : ∀ y, ⟪T' y, y⟫_ℝ = 0) (h : ∀ x, T' (Φ x) = Φ (T x)) (lam : ℝ) (k : ℕ) (x : F) :
    (replay T' hT' lam)^[k] (Φ x) = Φ ((replay T hT lam)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      replay_conj Φ T T' hT hT' h]

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **The spine coupling is covariant under pairing-preserving (diagonal) regauging.** -/
theorem tau_conj (σ π : Equiv.Perm n) (x : E n) :
    tau (π * σ * π⁻¹) (rl π π x) = rl π π (tau σ x) := by
  ext ⟨a, b⟩
  simp only [tau_apply', rl_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Prod.map, Equiv.Perm.mul_def, Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.trans_apply, Equiv.symm_apply_apply]

/-- **The spine readout is gauge invariant relative to the pairing.** Every record-level
quantity `Q` of the spine orbit takes the same values when possibilities and marks are
renumbered by the same π (σ transported to `π σ π⁻¹`). The changes of numbering that keep the
pairing of possibilities with marks are exactly these (`BurdenIsStatus.pairing_change`); under
an independent change the coupling is not a spine coupling at all
(`BurdenIsStatus.tau_not_recordLevel`). -/
theorem spine_readout_invariant (Q : (n × n → ℝ) → ℝ) (hQ : ToE.BurdenCoverage.IsoInvariant Q)
    (σ π : Equiv.Perm n) (lam : ℝ) (y : E n) (k : ℕ) :
    Q (WithLp.ofLp ((R (π * σ * π⁻¹) lam)^[k] (rl π π y))) =
      Q (WithLp.ofLp ((R σ lam)^[k] y)) := by
  rw [R, R, replay_iterate_conj (rl π π) (tau σ) (tau (π * σ * π⁻¹)) (tau_skew σ)
    (tau_skew _) (tau_conj σ π) lam k y]
  have hz : ∀ z : E n, WithLp.ofLp (rl π π z) = WithLp.ofLp z ∘ π.symm.prodCongr π.symm := by
    intro z; funext p; simp only [Function.comp_apply]; rw [← Equiv.prodCongr_symm]
    exact rl_apply π π z p
  rw [hz]
  exact hQ _ _ _

end Readout

end ToE.LawSelection
