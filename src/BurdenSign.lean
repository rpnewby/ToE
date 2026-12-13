import Mathlib
import BurdenIsStatus
import ReplayEvolution
import BurdenAdditivity

/-!
# The sign of α, the constant d, and the two-possibility case

`BurdenCoverage.iso_burden_on_K` and `BurdenIsStatus.status_burden_on_K` give the burden on the
closure set K (doubly stochastic matrices, n ≥ 3) as α Σ M² + d, leaving open the sign of α,
the constant d, and n = 2 (where every coupling vanishes and Σ x⁴ is a countermodel). This file
settles what the repository's own statements about burden decide.

## 1. Where Σ M² is least and greatest on K

* `sumSq_le_card`, `sumSq_eq_card_iff`: on K, Σ M² ≤ n, with equality exactly at the
  permutation matrices, the completed registrations of `SpineJoin`.
* `one_le_sumSq`, `sumSq_eq_one_iff`: on K, Σ M² ≥ 1, with equality exactly at the uniform
  matrix J/n, the undifferentiated state.

So on K a burden α Σ M² + d with α > 0 is least at J/n and greatest at the completed
registrations (`least_on_K_iff_uniform`, `greatest_on_K_iff_completed`); with α < 0 the order is
reversed.

## 2. The sign: two native statements, both give α ≥ 0, and with records costing burden α > 0

* Replay (`ReplayEvolution`, "burden never increases along replay"). For the replay step
  x = y + λ τσ y, `replay_burden_change` gives exactly
  B(x) = B(y) + α λ² ‖τσ y‖² for B = α Σ z² + β Σ z + d. Hence `replay_nonincrease_iff`: the
  burden never increases along replay iff α ≥ 0, and `replay_strict_iff`: some replay step
  strictly lowers it iff α > 0 (for any non-zero coupling τσ).
* Record counts (`RecordBurden`, `BurdenAdditivity`). The burden is the scale limit of normalised
  record counts, which are nonnegative (`scale_limit_nonneg`), and NULL has the empty record
  (`NullSeparation`), so the burden of the zero state is 0 (`scale_limit_null`). With the
  quadratic form this forces d = 0, β = 0 and α ≥ 0 (`count_sign`), and α > 0 as soon as some
  state carries burden (`count_sign_strict`). `record_burden_sign`: the derived burden is
  exactly α ‖x‖² with α ≥ 0. On 0/1 records with F it is then α times the record count of
  `RecordBurden` (`binary_burden_eq_count`), so for α > 0 it orders 0/1 records as the record
  count does and its least-burden selection of κ carries over.

Verdict: α > 0 (α ≥ 0 in general, α = 0 only for the burden that is identically zero), and the
normalisation is d = 0 (in the full form α Σ x² + β Σ x + d, β = d = 0; on K the constant is
β n + d = 0). Records cost burden: on K the completed registrations carry the most, α n, and the
undifferentiated J/n the least, α.

The conflict, stated exactly. The bridge law's least-burden clause (`Bridge`) applied to the
relaxed states of K, together with "the completed registration is the realised state", would need
α ≤ 0 (`least_at_completed_forces_nonpos`); with replay monotonicity this forces α = 0, a burden
blind on K (`least_at_completed_and_replay`). No file in the repository applies least burden on
K: `RecordBurden` minimises the record count over 0/1 registrations (where on K the count is the
constant n), and `SpineJoin` selects the completed registration by the linear forcing σ (a vertex
minimiser of ⟪c, x⟫), not by burden. So the native statements agree on α > 0; the completed
registration is selected by forcing, against the burden gradient, and least burden on K selects
J/n.

## 3. n = 2 from joins

* `join x y`: the record of two disjoint records side by side (possibilities m ⊕ k, marks
  m ⊕ k, no cross registrations). `join_mem_doublyStochastic`: the join of two states of K is in
  K.
* `join_profile`, `one_profile_across_sizes`: if the burden is additive over a join
  (B(x ⊕ y) = B_m(x) + B_k(y)) and the joined burden is a quantity of the record, every per-pair
  profile of the part equals the one profile of the whole: one profile across sizes follows from
  join-additivity.
* `join_inherits`: the part inherits the whole's quadratic form with the same α and β.
* `two_from_three`: a two-possibility burden that is the part of a join-additive three-record
  burden (record-level, differentiable, additive, conserved along the 3-cycle coupling) is
  α Σ x² + β Σ x + d; `two_on_K` gives α Σ M² + d on K for n = 2.
  `quartic_not_join`: the n = 2 countermodel Σ x⁴ is not the part of any such join.

So n = 2 is covered once burden is additive over joins; the n = 2 profile is the n = 3 one.
-/

namespace ToE.BurdenSign

open ToE.TauHistory ToE.BurdenCoverage ToE.SpineJoin ToE.BurdenAdditivity Matrix
open Filter Topology

/-! ## 1. The range of Σ M² on K -/

section Range

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The sum of squared entries. -/
def sumSq (M : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

omit [DecidableEq n] in
theorem sumSq_eq_pairs (M : Matrix n n ℝ) : sumSq M = ∑ p : n × n, M p.1 p.2 ^ 2 := by
  rw [sumSq, Fintype.sum_prod_type]

/-- The uniform matrix J/n. -/
noncomputable def uniform (n : Type) [Fintype n] : Matrix n n ℝ :=
  Matrix.of fun _ _ => 1 / (Fintype.card n : ℝ)

theorem uniform_mem [Nonempty n] : uniform n ∈ doublyStochastic ℝ n := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => by simp [uniform], fun i => ?_, fun j => ?_⟩ <;>
    simp [uniform, Finset.sum_const, Finset.card_univ, hN]

omit [DecidableEq n] in
theorem sumSq_uniform [Nonempty n] : sumSq (uniform n) = 1 := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [sumSq, uniform, Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem sumSq_perm (σ : Equiv.Perm n) : sumSq (σ.permMatrix ℝ) = Fintype.card n := by
  rw [← sum_entries (permMatrix_mem_doublyStochastic (σ := σ)), sumSq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [permMatrix_entry]; split_ifs <;> simp

/-- On K, Σ M² ≤ n. -/
theorem sumSq_le_card {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n) :
    sumSq M ≤ Fintype.card n := by
  have := inner_self_le hM
  rw [inner_toE] at this
  simpa [sumSq, sq] using this

/-- Two entries equal to one in a nonnegative vector force a sum of at least two. -/
theorem two_le_sum {v : n → ℝ} (h0 : ∀ i, 0 ≤ v i) {a b : n} (hab : a ≠ b) (ha : v a = 1)
    (hb : v b = 1) : 2 ≤ ∑ i, v i := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := v) (Finset.subset_univ {a, b})
    (fun i _ _ => h0 i)
  rw [Finset.sum_pair hab, ha, hb] at h
  linarith

/-- On K, Σ M² = n exactly at the permutation matrices: the completed registrations. -/
theorem sumSq_eq_card_iff {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n) :
    sumSq M = Fintype.card n ↔ ∃ σ : Equiv.Perm n, M = σ.permMatrix ℝ := by
  constructor
  · intro h
    have h0 : ∀ i j, 0 ≤ M i j := fun i j => nonneg_of_mem_doublyStochastic hM
    have h1 : ∀ i j, M i j ≤ 1 := fun i j => le_one_of_mem_doublyStochastic hM
    -- every entry is 0 or 1
    have hsum : ∑ i, ∑ j, (M i j - M i j ^ 2) = 0 := by
      simp only [Finset.sum_sub_distrib]
      rw [← sumSq, h, sum_entries hM, sub_self]
    have hterm : ∀ i j, M i j - M i j ^ 2 = 0 := by
      have hnn : ∀ i j, 0 ≤ M i j - M i j ^ 2 := fun i j => by nlinarith [h0 i j, h1 i j]
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => hnn i j)).1 hsum
      intro i j
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).1
        (hrow i (Finset.mem_univ _)) j (Finset.mem_univ _)
    have h01 : ∀ i j, M i j = 0 ∨ M i j = 1 := fun i j => by
      have := hterm i j
      have : M i j * (1 - M i j) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hex : ∀ i, ∃ j, M i j = 1 := by
      intro i
      by_contra hno
      push Not at hno
      have : ∑ j, M i j = 0 := Finset.sum_eq_zero fun j _ => (h01 i j).resolve_right (hno j)
      rw [sum_row_of_mem_doublyStochastic hM] at this
      exact one_ne_zero this
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro i i' hii'
      by_contra hne
      have := two_le_sum (v := fun r => M r (f i)) (fun r => h0 r _) hne (hf i)
        (by simpa [hii'] using hf i')
      rw [sum_col_of_mem_doublyStochastic hM] at this
      norm_num at this
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), ?_⟩
    ext i j
    rw [permMatrix_entry, Equiv.ofBijective_apply]
    split_ifs with hij
    · rw [← hij]; exact hf i
    · rcases h01 i j with h | h
      · exact h
      · exfalso
        have := two_le_sum (v := fun r => M i r) (fun r => h0 i r) hij (hf i) h
        rw [sum_row_of_mem_doublyStochastic hM] at this
        norm_num at this
  · rintro ⟨σ, rfl⟩
    exact sumSq_perm σ

/-- Σ (M − J/n)² = Σ M² − 1 on K. -/
theorem sum_sub_uniform_sq [Nonempty n] {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n) :
    ∑ i, ∑ j, (M i j - 1 / (Fintype.card n : ℝ)) ^ 2 = sumSq M - 1 := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∀ i, ∑ j, (M i j - 1 / (Fintype.card n : ℝ)) ^ 2 =
      ∑ j, M i j ^ 2 - 2 / (Fintype.card n : ℝ) * ∑ j, M i j +
        (Fintype.card n : ℝ) * (1 / (Fintype.card n : ℝ)) ^ 2 := by
    intro i
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have : (Fintype.card n : ℝ) * (1 / (Fintype.card n : ℝ)) ^ 2 =
        ∑ _j : n, (1 / (Fintype.card n : ℝ)) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e, sum_row_of_mem_doublyStochastic hM, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sumSq]
  field_simp
  ring

/-- On K, Σ M² ≥ 1. -/
theorem one_le_sumSq [Nonempty n] {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n) :
    1 ≤ sumSq M := by
  have h := sum_sub_uniform_sq hM
  have : 0 ≤ ∑ i, ∑ j, (M i j - 1 / (Fintype.card n : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- On K, Σ M² = 1 exactly at the uniform matrix J/n: the undifferentiated state. -/
theorem sumSq_eq_one_iff [Nonempty n] {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n) :
    sumSq M = 1 ↔ M = uniform n := by
  constructor
  · intro h1
    have h := sum_sub_uniform_sq hM
    rw [h1, sub_self] at h
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (M i j - 1 / (Fintype.card n : ℝ)))).1 h
    ext i j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1
      (hrow i (Finset.mem_univ _)) j (Finset.mem_univ _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    simp only [uniform, Matrix.of_apply]
    linarith
  · rintro rfl; exact sumSq_uniform

/-- With α > 0, the least burden on K is at J/n and only there. -/
theorem least_on_K_iff_uniform [Nonempty n] {α : ℝ} (hα : 0 < α) (d : ℝ)
    {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n) :
    (∀ M' ∈ doublyStochastic ℝ n, α * sumSq M + d ≤ α * sumSq M' + d) ↔ M = uniform n := by
  constructor
  · intro h
    have h1 := h _ uniform_mem
    rw [sumSq_uniform] at h1
    have : sumSq M ≤ 1 := by
      by_contra hc; push Not at hc; nlinarith
    exact (sumSq_eq_one_iff hM).1 (le_antisymm this (one_le_sumSq hM))
  · rintro rfl M' hM'
    rw [sumSq_uniform]
    nlinarith [one_le_sumSq hM']

/-- With α > 0, the greatest burden on K is at the completed registrations and only there. -/
theorem greatest_on_K_iff_completed {α : ℝ} (hα : 0 < α) (d : ℝ)
    {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n) :
    (∀ M' ∈ doublyStochastic ℝ n, α * sumSq M' + d ≤ α * sumSq M + d) ↔
      ∃ σ : Equiv.Perm n, M = σ.permMatrix ℝ := by
  rw [← sumSq_eq_card_iff hM]
  constructor
  · intro h
    have h1 := h _ (permMatrix_mem_doublyStochastic (σ := Equiv.refl n))
    rw [sumSq_perm] at h1
    have : (Fintype.card n : ℝ) ≤ sumSq M := by
      by_contra hc; push Not at hc; nlinarith
    exact le_antisymm (sumSq_le_card hM) this
  · intro h M' hM'
    rw [h]
    nlinarith [sumSq_le_card hM']

/-- If least burden on K selected a completed registration (with n ≥ 2), α ≤ 0. -/
theorem least_at_completed_forces_nonpos [Nontrivial n] {α d : ℝ} (σ : Equiv.Perm n)
    (h : ∀ M' ∈ doublyStochastic ℝ n, α * sumSq (σ.permMatrix ℝ) + d ≤ α * sumSq M' + d) :
    α ≤ 0 := by
  have h1 := h _ uniform_mem
  rw [sumSq_perm, sumSq_uniform] at h1
  have hN : (1 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.one_lt_card
  nlinarith


/-- On a 0/1 registration, the burden α Σ x² is α times the record count of `RecordBurden`. -/
theorem binary_burden_eq_count (α : ℝ) (r : n → Finset n) :
    α * ∑ p : n × n, (if p.2 ∈ r p.1 then (1 : ℝ) else 0) ^ 2 =
      α * (ToE.RecordBurden.burden r : ℝ) := by
  congr 1
  rw [Fintype.sum_prod_type, ToE.RecordBurden.burden, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ j : n, (if j ∈ r i then (1 : ℝ) else 0) ^ 2 = if j ∈ r i then 1 else 0 := fun j => by
    split_ifs <;> simp
  simp only [this, Finset.sum_boole]
  congr 2
  ext j; simp

end Range

/-! ## 2. The sign of α -/

section Replay

variable {n : Type} [Fintype n]

/-- The quadratic burden of `BurdenCoverage.iso_burden_quadratic`. -/
def quadB (α β d : ℝ) (z : n × n → ℝ) : ℝ := α * ∑ p, z p ^ 2 + β * ∑ p, z p + d

theorem tauC_skew_coord (σ : Equiv.Perm n) (y : n × n → ℝ) :
    ∑ p, tauC σ y p * y p = 0 := by
  simp only [tauC_apply, sub_mul, Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp (relabel σ) (fun p => y ((relabel σ).symm p) * y p)]
  simp only [Equiv.symm_apply_apply]
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem tauC_mass (σ : Equiv.Perm n) (y : n × n → ℝ) : ∑ p, tauC σ y p = 0 := by
  simp only [tauC_apply, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (relabel σ).symm y, Equiv.sum_comp (relabel σ) y, sub_self]

/-- The replay step x = y + λ τσ y changes the quadratic burden by exactly α λ² ‖τσ y‖². -/
theorem replay_burden_change (α β d : ℝ) (σ : Equiv.Perm n) (x y : n × n → ℝ) (l : ℝ)
    (h : x = y + l • tauC σ y) :
    quadB α β d x = quadB α β d y + α * l ^ 2 * ∑ p, tauC σ y p ^ 2 := by
  subst h
  have e1 : ∑ p, (y p + l * tauC σ y p) ^ 2 =
      ∑ p, y p ^ 2 + 2 * l * ∑ p, tauC σ y p * y p + l ^ 2 * ∑ p, tauC σ y p ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e2 : ∑ p, (y p + l * tauC σ y p) = ∑ p, y p + l * ∑ p, tauC σ y p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [quadB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [e1, e2, tauC_skew_coord, tauC_mass]
  ring

theorem exists_moved (σ : Equiv.Perm n) (hσ : tauC σ ≠ 0) :
    ∃ y : n × n → ℝ, 0 < ∑ p, tauC σ y p ^ 2 := by
  by_contra hno
  push Not at hno
  apply hσ
  refine ContinuousLinearMap.ext fun y => funext fun p => ?_
  have hz := le_antisymm (hno y) (Finset.sum_nonneg fun q _ => sq_nonneg (tauC σ y q))
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg (tauC σ y q))).1 hz p
    (Finset.mem_univ _)
  simpa using this

/-- **Replay fixes the sign.** For a non-zero coupling, the quadratic burden never increases
along replay steps iff α ≥ 0. -/
theorem replay_nonincrease_iff (α β d : ℝ) (σ : Equiv.Perm n) (hσ : tauC σ ≠ 0) :
    (∀ x y : n × n → ℝ, ∀ l : ℝ, x = y + l • tauC σ y → quadB α β d y ≤ quadB α β d x) ↔
      0 ≤ α := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_moved σ hσ
    have := h _ y 1 rfl
    rw [replay_burden_change α β d σ _ y 1 rfl] at this
    by_contra hα
    push Not at hα
    have : α * 1 ^ 2 * ∑ p, tauC σ y p ^ 2 < 0 := by
      rw [one_pow, mul_one]; exact mul_neg_of_neg_of_pos hα hy
    linarith
  · intro hα x y l h
    rw [replay_burden_change α β d σ x y l h]
    have : 0 ≤ α * l ^ 2 * ∑ p, tauC σ y p ^ 2 :=
      mul_nonneg (mul_nonneg hα (sq_nonneg l)) (Finset.sum_nonneg fun p _ => sq_nonneg _)
    linarith

/-- Some replay step strictly lowers the burden iff α > 0. -/
theorem replay_strict_iff (α β d : ℝ) (σ : Equiv.Perm n) (hσ : tauC σ ≠ 0) :
    (∃ x y : n × n → ℝ, ∃ l : ℝ, x = y + l • tauC σ y ∧ quadB α β d y < quadB α β d x) ↔
      0 < α := by
  constructor
  · rintro ⟨x, y, l, h, hlt⟩
    rw [replay_burden_change α β d σ x y l h] at hlt
    by_contra hα
    push Not at hα
    have : α * l ^ 2 * ∑ p, tauC σ y p ^ 2 ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg hα
        (mul_nonneg (sq_nonneg l) (Finset.sum_nonneg fun p _ => sq_nonneg _))
    linarith
  · intro hα
    obtain ⟨y, hy⟩ := exists_moved σ hσ
    refine ⟨_, y, 1, rfl, ?_⟩
    rw [replay_burden_change α β d σ _ y 1 rfl, one_pow, mul_one]
    linarith [mul_pos hα hy]

end Replay

section Counts

/-- A quadratic that is nonnegative everywhere and vanishes at 0 has no linear term and a
nonnegative leading coefficient. -/
theorem quad_nonneg {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t) : b = 0 ∧ 0 ≤ a := by
  have hb : b = 0 := by
    by_contra hb
    set s : ℝ := 1 / (|a| + 1) with hs
    have hs0 : 0 < s := by positivity
    have has : a * s < 1 := by
      have : a * s ≤ |a| * s := mul_le_mul_of_nonneg_right (le_abs_self a) hs0.le
      have : |a| * s < 1 := by
        rw [hs, mul_one_div, div_lt_one (by positivity)]; linarith
      linarith
    have hval : a * (-b * s) ^ 2 + b * (-b * s) = b ^ 2 * s * (a * s - 1) := by ring
    have := h (-b * s)
    rw [hval] at this
    have : b ^ 2 * s * (a * s - 1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by positivity) hs0) (by linarith)
    linarith
  refine ⟨hb, ?_⟩
  have := h 1
  rw [hb] at this
  linarith

variable {ι : Type} [Fintype ι]

/-- **Counts fix the sign and the constant.** A burden of the form α Σ x² + β Σ x + d that is
nonnegative (a record count) and zero at the zero state (NULL's empty record) has d = 0, β = 0
and α ≥ 0. -/
theorem count_sign [Nonempty ι] (B : (ι → ℝ) → ℝ) (α β d : ℝ)
    (hB : ∀ x, B x = α * ∑ p, x p ^ 2 + β * ∑ p, x p + d) (hnn : ∀ x, 0 ≤ B x) (h0 : B 0 = 0) :
    d = 0 ∧ β = 0 ∧ 0 ≤ α := by
  have hd : d = 0 := by
    have := hB 0; simp at this; linarith
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hq : ∀ t : ℝ, 0 ≤ (α * Fintype.card ι) * t ^ 2 + (β * Fintype.card ι) * t := by
    intro t
    have := hnn fun _ => t
    rw [hB] at this
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hd, add_zero] at this
    linarith
  obtain ⟨hb, ha⟩ := quad_nonneg hq
  refine ⟨hd, ?_, ?_⟩
  · rcases mul_eq_zero.1 hb with h | h
    · exact h
    · exact absurd h hN.ne'
  · exact nonneg_of_mul_nonneg_left (by linarith) hN

/-- … and α > 0 as soon as some state carries burden. -/
theorem count_sign_strict [Nonempty ι] (B : (ι → ℝ) → ℝ) (α β d : ℝ)
    (hB : ∀ x, B x = α * ∑ p, x p ^ 2 + β * ∑ p, x p + d) (hnn : ∀ x, 0 ≤ B x) (h0 : B 0 = 0)
    (hne : ∃ x, B x ≠ 0) : 0 < α := by
  obtain ⟨hd, hb, ha⟩ := count_sign B α β d hB hnn h0
  rcases ha.lt_or_eq with h | h
  · exact h
  · obtain ⟨x, hx⟩ := hne
    rw [hB, hd, hb, ← h] at hx
    simp at hx

variable {Λ : Type}

/-- A scale limit of normalised record counts is nonnegative. -/
theorem scale_limit_nonneg (rec : ℕ → ι → ℝ → Finset Λ) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t)
    (x : ι → ℝ) (b : ℝ) (h : Tendsto (fun t => scaleBurden rec w t x) atTop (𝓝 b)) : 0 ≤ b :=
  ge_of_tendsto' h fun t => div_nonneg (Nat.cast_nonneg _) (hw t).le

/-- If amplitude 0 has the empty record (NULL), the scale-limit burden of the zero state is 0. -/
theorem scale_limit_null (rec : ℕ → ι → ℝ → Finset Λ) (w : ℕ → ℝ)
    (hnull : ∀ t q, rec t q 0 = ∅) (b : ℝ)
    (h : Tendsto (fun t => scaleBurden rec w t 0) atTop (𝓝 b)) : b = 0 := by
  have : ∀ t, scaleBurden rec w t 0 = 0 := fun t => by
    rw [scaleBurden_eq]; simp [hnull]
  simp only [this] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end Counts

section Derived

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **The sign on the derived burden.** The record-level, additive, differentiable burden
conserved along one non-zero coupling, when it is the scale limit of normalised record counts
with NULL unrecorded, is exactly α ‖x‖² with α ≥ 0 (β = d = 0). -/
theorem record_burden_sign [Nonempty n] {Λ : Type} (g : n × n → ℝ → ℝ)
    (hg : ∀ q, Differentiable ℝ (g q)) (hiso : IsoInvariant (addB g)) (σ : Equiv.Perm n)
    (hσ : tauC σ ≠ 0) (hcons : FlowConserved (addB g) (tauC σ))
    (rec : ℕ → n × n → ℝ → Finset Λ) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t)
    (hnull : ∀ t q, rec t q 0 = ∅)
    (hlim : ∀ x, Tendsto (fun t => scaleBurden rec w t x) atTop (𝓝 (addB g x))) :
    ∃ α : ℝ, 0 ≤ α ∧ ∀ x, addB g x = α * ∑ p, x p ^ 2 := by
  obtain ⟨α, β, d, h⟩ := iso_burden_quadratic g hg hiso σ hσ hcons
  obtain ⟨hd, hb, ha⟩ := count_sign (addB g) α β d h
    (fun x => scale_limit_nonneg rec w hw x _ (hlim x)) (scale_limit_null rec w hnull _ (hlim 0))
  exact ⟨α, ha, fun x => by rw [h, hd, hb]; ring⟩

/-- On K that burden is α Σ M² with d = 0, between α (at J/n) and α n (at the completed
registrations). -/
theorem record_burden_on_K [Nonempty n] {Λ : Type} (g : n × n → ℝ → ℝ)
    (hg : ∀ q, Differentiable ℝ (g q)) (hiso : IsoInvariant (addB g)) (σ : Equiv.Perm n)
    (hσ : tauC σ ≠ 0) (hcons : FlowConserved (addB g) (tauC σ))
    (rec : ℕ → n × n → ℝ → Finset Λ) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t)
    (hnull : ∀ t q, rec t q 0 = ∅)
    (hlim : ∀ x, Tendsto (fun t => scaleBurden rec w t x) atTop (𝓝 (addB g x))) :
    ∃ α : ℝ, 0 ≤ α ∧ ∀ M ∈ doublyStochastic ℝ n,
      addB g (fun p => M p.1 p.2) = α * sumSq M ∧
      α ≤ addB g (fun p => M p.1 p.2) ∧ addB g (fun p => M p.1 p.2) ≤ α * Fintype.card n := by
  obtain ⟨α, ha, h⟩ := record_burden_sign g hg hiso σ hσ hcons rec w hw hnull hlim
  refine ⟨α, ha, fun M hM => ?_⟩
  have e : addB g (fun p => M p.1 p.2) = α * sumSq M := by rw [h, sumSq_eq_pairs]
  refine ⟨e, ?_, ?_⟩
  · rw [e]; nlinarith [one_le_sumSq hM]
  · rw [e]; exact mul_le_mul_of_nonneg_left (sumSq_le_card hM) ha

/-- The conflict, exactly: least burden on K at a completed registration together with replay
monotonicity forces α = 0, a burden blind on K. -/
theorem least_at_completed_and_replay [Nontrivial n] (α β d : ℝ) (σ τ : Equiv.Perm n)
    (hτ : tauC τ ≠ 0)
    (hrep : ∀ x y : n × n → ℝ, ∀ l : ℝ, x = y + l • tauC τ y → quadB α β d y ≤ quadB α β d x)
    (hleast : ∀ M' ∈ doublyStochastic ℝ n,
      α * sumSq (σ.permMatrix ℝ) + d ≤ α * sumSq M' + d) : α = 0 :=
  le_antisymm (least_at_completed_forces_nonpos σ hleast)
    ((replay_nonincrease_iff α β d τ hτ).1 hrep)

end Derived

/-! ## 3. n = 2 from joins -/

section Join

variable {m k : Type} [Fintype m] [Fintype k]

/-- Two records side by side: possibilities m ⊕ k, marks m ⊕ k, no cross registrations. -/
def join (x : m × m → ℝ) (y : k × k → ℝ) : (m ⊕ k) × (m ⊕ k) → ℝ
  | (Sum.inl i, Sum.inl j) => x (i, j)
  | (Sum.inr i, Sum.inr j) => y (i, j)
  | _ => 0

theorem sum_join (f : ℝ → ℝ) (hf : f 0 = 0) (x : m × m → ℝ) (y : k × k → ℝ) :
    ∑ p, f (join x y p) = ∑ p, f (x p) + ∑ p, f (y p) := by
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, join, hf]

/-- **The part inherits the whole's form.** If the burden of a join is the sum of the parts'
burdens and the joined burden is α Σ z² + β Σ z + d, the part is α Σ x² + β Σ x + d', same α, β. -/
theorem join_inherits (B : ((m ⊕ k) × (m ⊕ k) → ℝ) → ℝ) (Bm : (m × m → ℝ) → ℝ)
    (Bk : (k × k → ℝ) → ℝ) (α β d : ℝ)
    (hq : ∀ z, B z = α * ∑ p, z p ^ 2 + β * ∑ p, z p + d)
    (hjoin : ∀ x y, B (join x y) = Bm x + Bk y) :
    ∀ x, Bm x = α * ∑ p, x p ^ 2 + β * ∑ p, x p + (d - Bk 0) := by
  intro x
  have h := hjoin x 0
  have e1 : ∑ p, join x (0 : k × k → ℝ) p ^ 2 = ∑ p, x p ^ 2 := by
    have := sum_join (fun a : ℝ => a ^ 2) (by norm_num) x (0 : k × k → ℝ)
    simpa using this
  have e2 : ∑ p, join x (0 : k × k → ℝ) p = ∑ p, x p := by
    have := sum_join (fun a : ℝ => a) rfl x (0 : k × k → ℝ)
    simpa using this
  rw [hq, e1, e2] at h
  linarith

variable [DecidableEq m] [DecidableEq k]

omit [Fintype m] [Fintype k] in
theorem join_single (i j : m) (a : ℝ) :
    join (Pi.single (i, j) a) (0 : k × k → ℝ) = Pi.single (Sum.inl i, Sum.inl j) a := by
  funext p
  rcases p with ⟨_ | _, _ | _⟩ <;> simp [join, Pi.single_apply]

omit [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k] in
theorem join_zero : join (0 : m × m → ℝ) (0 : k × k → ℝ) = 0 := by
  funext p
  rcases p with ⟨_ | _, _ | _⟩ <;> rfl

/-- **One profile across sizes, from join-additivity.** Each per-pair profile of the part equals
the profile of the corresponding pair of the whole. -/
theorem join_profile (g : (m ⊕ k) × (m ⊕ k) → ℝ → ℝ) (gm : m × m → ℝ → ℝ)
    (Bk : (k × k → ℝ) → ℝ) (hjoin : ∀ x y, addB g (join x y) = addB gm x + Bk y)
    (i j : m) (a : ℝ) :
    gm (i, j) a - gm (i, j) 0 = g (Sum.inl i, Sum.inl j) a - g (Sum.inl i, Sum.inl j) 0 := by
  have h1 := hjoin (Pi.single (i, j) a) 0
  have h0 := hjoin 0 0
  rw [join_single, addB_single, addB_single] at h1
  rw [join_zero] at h0
  have hz : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ → ℝ),
      addB f 0 = ∑ q, f q 0 := fun f => rfl
  rw [hz, hz] at h0
  linarith

/-- With the whole record-level, every pair of the part, and every pair of the whole, share one
profile. -/
theorem one_profile_across_sizes (g : (m ⊕ k) × (m ⊕ k) → ℝ → ℝ) (gm : m × m → ℝ → ℝ)
    (Bk : (k × k → ℝ) → ℝ) (hiso : IsoInvariant (addB g))
    (hjoin : ∀ x y, addB g (join x y) = addB gm x + Bk y) (p : m × m) (q : (m ⊕ k) × (m ⊕ k))
    (a : ℝ) : gm p a - gm p 0 = g q a - g q 0 := by
  rw [join_profile g gm Bk hjoin p.1 p.2 a]
  exact iso_common g hiso _ q a

end Join

section Two

/-- A three-cycle on the three possibilities of a join of a 2-record and a 1-record. -/
def cyc3 : Equiv.Perm (Fin 2 ⊕ Fin 1) :=
  Equiv.swap (Sum.inl 0) (Sum.inl 1) * Equiv.swap (Sum.inl 1) (Sum.inr 0)

theorem tauC_ne_zero {n : Type} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) (a : n)
    (ha : σ (σ a) ≠ a) : tauC σ ≠ 0 := by
  intro h
  have := congrArg (fun T : (n × n → ℝ) →L[ℝ] (n × n → ℝ) => T (Pi.single (a, a) 1) (σ a, σ a)) h
  simp [tauC_apply, relabel, Pi.single_apply, ha] at this

theorem cyc3_ne : tauC cyc3 ≠ 0 := tauC_ne_zero cyc3 (Sum.inl 0) (by decide)

/-- **n = 2.** A two-possibility burden that is the part of a join-additive three-record burden
(record-level, additive, differentiable, conserved along the three-cycle coupling) is
α Σ x² + β Σ x + d. -/
theorem two_from_three (g : (Fin 2 ⊕ Fin 1) × (Fin 2 ⊕ Fin 1) → ℝ → ℝ)
    (hg : ∀ q, Differentiable ℝ (g q)) (hiso : IsoInvariant (addB g))
    (hcons : FlowConserved (addB g) (tauC cyc3))
    (B2 : (Fin 2 × Fin 2 → ℝ) → ℝ) (B1 : (Fin 1 × Fin 1 → ℝ) → ℝ)
    (hjoin : ∀ x y, addB g (join x y) = B2 x + B1 y) :
    ∃ α β d : ℝ, ∀ x, B2 x = α * ∑ p, x p ^ 2 + β * ∑ p, x p + d := by
  obtain ⟨α, β, d, h⟩ := iso_burden_quadratic g hg hiso cyc3 cyc3_ne hcons
  exact ⟨α, β, d - B1 0, join_inherits (addB g) B2 B1 α β d h hjoin⟩

/-- … and on K for n = 2 it is α Σ M² + const. -/
theorem two_on_K (g : (Fin 2 ⊕ Fin 1) × (Fin 2 ⊕ Fin 1) → ℝ → ℝ)
    (hg : ∀ q, Differentiable ℝ (g q)) (hiso : IsoInvariant (addB g))
    (hcons : FlowConserved (addB g) (tauC cyc3))
    (B2 : (Fin 2 × Fin 2 → ℝ) → ℝ) (B1 : (Fin 1 × Fin 1 → ℝ) → ℝ)
    (hjoin : ∀ x y, addB g (join x y) = B2 x + B1 y) :
    ∃ α d : ℝ, ∀ M ∈ doublyStochastic ℝ (Fin 2), B2 (fun p => M p.1 p.2) = α * sumSq M + d := by
  obtain ⟨α, β, d, h⟩ := two_from_three g hg hiso hcons B2 B1 hjoin
  refine ⟨α, β * 2 + d, fun M hM => ?_⟩
  rw [h, sumSq_eq_pairs, Fintype.sum_prod_type (fun p : Fin 2 × Fin 2 => M p.1 p.2),
    sum_entries hM]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- The n = 2 countermodel Σ x⁴ is not the part of any such join. -/
theorem quartic_not_join : ¬ ∃ (g : (Fin 2 ⊕ Fin 1) × (Fin 2 ⊕ Fin 1) → ℝ → ℝ)
    (B1 : (Fin 1 × Fin 1 → ℝ) → ℝ), (∀ q, Differentiable ℝ (g q)) ∧ IsoInvariant (addB g) ∧
    FlowConserved (addB g) (tauC cyc3) ∧
    ∀ x y, addB g (join x y) = addB (fun (_ : Fin 2 × Fin 2) (b : ℝ) => b ^ 4) x + B1 y := by
  rintro ⟨g, B1, hg, hiso, hcons, hjoin⟩
  exact fin_two_counter.2.2 (two_from_three g hg hiso hcons _ B1 hjoin)

end Two

/-- The join of two states of K is in K. -/
theorem join_mem_doublyStochastic {m k : Type} [Fintype m] [Fintype k] [DecidableEq m]
    [DecidableEq k] {A : Matrix m m ℝ} {C : Matrix k k ℝ} (hA : A ∈ doublyStochastic ℝ m)
    (hC : C ∈ doublyStochastic ℝ k) :
    Matrix.of (fun i j => join (fun p => A p.1 p.2) (fun p => C p.1 p.2) (i, j)) ∈
      doublyStochastic ℝ (m ⊕ k) := by
  rw [mem_doublyStochastic_iff_sum] at hA hC ⊢
  obtain ⟨hA0, hAr, hAc⟩ := hA
  obtain ⟨hC0, hCr, hCc⟩ := hC
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) (j | j) <;> simp [join, hA0, hC0]
  · rintro (i | i) <;> simp [Fintype.sum_sum_type, join, hAr, hCr]
  · rintro (j | j) <;> simp [Fintype.sum_sum_type, join, hAc, hCc]

end ToE.BurdenSign
