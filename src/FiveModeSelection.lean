import Mathlib
import CycleTable
import MaximalLasting
import LeastDisturbance

/-!
# Five lasting modes select the three-cycle on four possibilities (SYM-2, I5')

`LeastDisturbance.lasting_dim_three_cycle` gives, for every `n`, real lasting dimension `4n - 6`
for a three-cycle, so ten (complex five) at `n = 4`. This file proves the converse over all
settling permutations of all sizes:

* `rank_bound`: `n² ≤ 2·rank(τσ) + g²`, where `g` is the number of fixed points of `σ²`. Kernel
  vectors are constant along `σ² × σ²` orbits (`ker_invariant`, `restrict_injective`), so the
  kernel has dimension at most the number of orbits, and an orbit that is not a single pair has
  at least two pairs (`two_card_Q_le`).
* `three_le_support_sq`: if `σ² ≠ 1` then `σ²` moves at least three possibilities (a square is even,
  so never a transposition).
* `card_le_four_of_ten`: a ten-dimensional lasting sector forces `n ≤ 4`, since otherwise the rank
  is at least `(6n - 9)/2 > 10`.
* `ten_iff`: **the real lasting dimension is ten exactly when `n = 4` and σ is a three-cycle**;
  equivalently the complex lasting dimension is five exactly then.

Reading. With identification I5' (the lasting sector is the minimal faithful carrier, five modes,
`CarrierComposes`), this one condition yields the three settling premises S4, least disturbance and
one retained possibility. I5' itself is a premise and is not proved here. The forward direction
for three-cycles is `LeastDisturbance.lasting_dim_three_cycle`; this file adds the converse over
every permutation of every size. Independent review 19 Dec (Codex, job 20261219T161708-c5f7a9) of the
informal proof: PASS. Classification: exact characterisation.
-/

namespace ToE.FiveModeSelection

open Module
open ToE.SpineJoin (E)
open ToE.NativeComplex (Tσ Tσ_apply fixCount)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The square of the pair relabelling. -/
def ρ (σ : Equiv.Perm ι) : Equiv.Perm (ι × ι) := (σ * σ).prodCongr (σ * σ)

/-- Kernel vectors of `τσ` are invariant under `σ² × σ²`. -/
theorem ker_invariant (σ : Equiv.Perm ι) {x : E ι} (hx : x ∈ LinearMap.ker (Tσ σ))
    (p : ι × ι) : x (ρ σ p) = x p := by
  have h := congrArg (fun y : E ι => y (σ.prodCongr σ p)) (LinearMap.mem_ker.mp hx)
  simp only [Tσ_apply, Equiv.symm_apply_apply] at h
  have e : σ.prodCongr σ (σ.prodCongr σ p) = ρ σ p := by obtain ⟨a, b⟩ := p; rfl
  rw [e] at h
  have h' : x p - x (ρ σ p) = 0 := by simpa using h
  exact (sub_eq_zero.mp h').symm

theorem ker_invariant_zpow (σ : Equiv.Perm ι) {x : E ι} (hx : x ∈ LinearMap.ker (Tσ σ))
    (k : ℤ) (p : ι × ι) : x ((ρ σ ^ k) p) = x p := by
  have hinv : ∀ q, x ((ρ σ)⁻¹ q) = x q := fun q => by
    have := ker_invariant σ hx ((ρ σ)⁻¹ q)
    simpa using this.symm
  induction k using Int.induction_on generalizing p with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, ker_invariant σ hx]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv]

/-- The orbit quotient of pairs under `σ² × σ²`. -/
abbrev Q (σ : Equiv.Perm ι) := MulAction.orbitRel.Quotient (Subgroup.zpowers (ρ σ)) (ι × ι)

noncomputable instance (σ : Equiv.Perm ι) : Fintype (Q σ) := Fintype.ofFinite _

/-- Restriction of a kernel vector to orbit representatives. -/
noncomputable def restrict (σ : Equiv.Perm ι) : LinearMap.ker (Tσ σ) →ₗ[ℝ] (Q σ → ℝ) where
  toFun x q := (x : E ι) q.out
  map_add' x y := by ext q; simp
  map_smul' c x := by ext q; simp

theorem out_rel (σ : Equiv.Perm ι) (p : ι × ι) :
    ∃ k : ℤ, (ρ σ ^ k) (Quotient.mk _ p : Q σ).out = p := by
  have h : (Quotient.mk _ p : Q σ).out ∈ MulAction.orbit (Subgroup.zpowers (ρ σ)) p :=
    Quotient.exact (Quotient.out_eq (Quotient.mk _ p : Q σ))
  obtain ⟨⟨g, hg⟩, hgp⟩ := h
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  refine ⟨-k, ?_⟩
  rw [← hgp]
  show (ρ σ ^ (-k)) ((ρ σ ^ k) p) = p
  rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]

theorem restrict_injective (σ : Equiv.Perm ι) : Function.Injective (restrict σ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  ext p
  obtain ⟨k, hk⟩ := out_rel σ p
  have h1 := congrFun hx (Quotient.mk _ p)
  simp only [restrict, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1
  have h2 := ker_invariant_zpow σ x.2 k (Quotient.mk _ p : Q σ).out
  rw [hk] at h2
  simp [h2, h1]

theorem finrank_ker_le_card (σ : Equiv.Perm ι) :
    finrank ℝ (LinearMap.ker (Tσ σ)) ≤ Fintype.card (Q σ) := by
  have := LinearMap.finrank_le_finrank_of_injective (restrict_injective σ)
  simpa using this

/-- Representatives of distinct orbits are not related by `ρ`. -/
theorem out_eq_of_rho (σ : Equiv.Perm ι) {q q' : Q σ} (h : q.out = ρ σ q'.out) : q = q' := by
  have hq : (Quotient.mk _ q.out : Q σ) = q := Quotient.out_eq q
  have hq' : (Quotient.mk _ q'.out : Q σ) = q' := Quotient.out_eq q'
  rw [← hq, ← hq', h]
  apply Quotient.sound
  exact ⟨⟨ρ σ, Subgroup.mem_zpowers _⟩, rfl⟩

theorem card_fixed_pairs (σ : Equiv.Perm ι) :
    (Finset.univ.filter fun p : ι × ι => ρ σ p = p).card = fixCount (σ * σ) ^ 2 := by
  have : (Finset.univ.filter fun p : ι × ι => ρ σ p = p) =
      (Finset.univ.filter fun a => (σ * σ) a = a) ×ˢ (Finset.univ.filter fun a => (σ * σ) a = a) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, ρ,
      Equiv.prodCongr_apply, Prod.map, Prod.ext_iff]
  rw [this, Finset.card_product, fixCount, sq]

/-- **Orbit count bound.** `2 |Q| ≤ n² + g²`. -/
theorem two_card_Q_le (σ : Equiv.Perm ι) :
    2 * Fintype.card (Q σ) ≤ Fintype.card ι ^ 2 + fixCount (σ * σ) ^ 2 := by
  classical
  set F := Finset.univ.filter fun p : ι × ι => ρ σ p = p
  set M := Finset.univ.filter fun p : ι × ι => ρ σ p ≠ p
  set Q1 := Finset.univ.filter fun q : Q σ => ρ σ q.out = q.out
  set Q2 := Finset.univ.filter fun q : Q σ => ρ σ q.out ≠ q.out
  have hFM : F.card + M.card = Fintype.card ι ^ 2 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_prod, sq]
  have hQ : Q1.card + Q2.card = Fintype.card (Q σ) := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have h1 : Q1.card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun q => q.out) (fun q hq => ?_) ?_
    · simp only [Q1, F, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq ⊢
      exact hq
    · intro a _ b _ h
      exact Quotient.out_injective h
  have h2 : 2 * Q2.card ≤ M.card := by
    have : (Q2 ×ˢ (Finset.univ : Finset Bool)).card ≤ M.card := by
      refine Finset.card_le_card_of_injOn
        (fun qb => if qb.2 then qb.1.out else ρ σ qb.1.out) (fun qb hqb => ?_) ?_
      · rcases qb with ⟨q, b⟩
        simp only [Q2, M, Finset.coe_product, Finset.coe_filter, Finset.coe_univ, Set.mem_prod,
          Set.mem_setOf_eq, Set.mem_univ, and_true, Finset.mem_univ, true_and] at hqb ⊢
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro h
          exact hqb ((ρ σ).injective h)
        · simpa using hqb
      · rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
        simp only [Q2, Finset.coe_product, Finset.coe_filter, Finset.coe_univ, Set.mem_prod,
          Set.mem_setOf_eq, Set.mem_univ, and_true, Finset.mem_univ, true_and] at ha ha'
        cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · have := Quotient.out_injective ((ρ σ).injective h); simp [this]
        · have e : a' = a := out_eq_of_rho σ h.symm
          rw [e] at h; exact absurd h ha
        · have e : a = a' := out_eq_of_rho σ h
          rw [e] at h; exact absurd h.symm ha'
        · have := Quotient.out_injective h; simp [this]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at this
    linarith
  have hF : F.card = fixCount (σ * σ) ^ 2 := card_fixed_pairs σ
  omega

theorem finrank_E : finrank ℝ (E ι) = Fintype.card ι ^ 2 := by
  simp [ToE.SpineJoin.E, Fintype.card_prod, sq]

/-- **Rank bound.** `n² ≤ 2 rank + g²`. -/
theorem rank_bound (σ : Equiv.Perm ι) :
    Fintype.card ι ^ 2 ≤ 2 * finrank ℝ (LinearMap.range (Tσ σ)) + fixCount (σ * σ) ^ 2 := by
  have rn := LinearMap.finrank_range_add_finrank_ker (Tσ σ)
  rw [finrank_E] at rn
  have := finrank_ker_le_card σ
  have := two_card_Q_le σ
  omega

/-- A nontrivial square moves at least three points. -/
theorem three_le_support_sq (σ : Equiv.Perm ι) (h : σ * σ ≠ 1) : 3 ≤ (σ * σ).support.card := by
  have h0 : (σ * σ).support.card ≠ 0 := by
    rw [Ne, Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff]; exact h
  have h1 : (σ * σ).support.card ≠ 1 := Equiv.Perm.card_support_ne_one (σ * σ)
  have h2 : (σ * σ).support.card ≠ 2 := by
    intro h2
    have hs := Equiv.Perm.card_support_eq_two.mp h2
    have := hs.sign_eq
    rw [Equiv.Perm.sign_mul] at this
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e] at this <;> simp at this
  omega

/-- **A ten-dimensional lasting sector forces at most four possibilities.** -/
theorem card_le_four_of_ten (σ : Equiv.Perm ι)
    (h : finrank ℝ (LinearMap.range (Tσ σ)) = 10) : Fintype.card ι ≤ 4 := by
  have hsq : σ * σ ≠ 1 := by
    intro e
    rw [ToE.CycleTable.finrank_involution σ e] at h
    exact absurd h (by norm_num)
  have h3 := three_le_support_sq σ hsq
  have hfs := ToE.LeastDisturbance.fixCount_add_support (σ * σ)
  have hb := rank_bound σ
  rw [h] at hb
  set g := fixCount (σ * σ)
  set n := Fintype.card ι
  have hg : g + 3 ≤ n := by omega
  by_contra hn
  push_neg at hn
  -- n² ≤ 20 + g² with g ≤ n - 3 gives 6n ≤ 29
  have : n ^ 2 ≤ 20 + (n - 3) ^ 2 := le_trans hb (by
    have : g ≤ n - 3 := by omega
    have := Nat.pow_le_pow_left this 2
    omega)
  obtain ⟨m, hm⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [hm, show m + 5 - 3 = m + 2 by omega] at this
  nlinarith

theorem isThreeCycle_of_cube (σ : Equiv.Perm (Fin 4)) (h3 : σ ^ 3 = 1) (h1 : σ ≠ 1) :
    σ.IsThreeCycle := by
  have ho : orderOf σ = 3 := orderOf_eq_prime h3 h1
  obtain ⟨k, hk⟩ := Equiv.Perm.cycleType_prime_order (σ := σ) (by rw [ho]; norm_num)
  rw [ho] at hk
  have hs : σ.cycleType.sum ≤ 4 := by
    rw [Equiv.Perm.sum_cycleType]
    simpa using Finset.card_le_univ σ.support
  rw [hk, Multiset.sum_replicate, smul_eq_mul] at hs
  have hk0 : k = 0 := by omega
  subst hk0
  exact hk

/-- **Five complex lasting modes exactly for a three-cycle on four possibilities.** -/
theorem ten_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    finrank ℝ (LinearMap.range (Tσ σ)) = 10 ↔ n = 4 ∧ σ.IsThreeCycle := by
  constructor
  · intro h
    have hle := card_le_four_of_ten σ h
    rw [Fintype.card_fin] at hle
    have hge : 4 ≤ n := by
      have := Submodule.finrank_le (LinearMap.range (Tσ σ))
      rw [finrank_E, Fintype.card_fin, h] at this
      by_contra hn; push_neg at hn
      interval_cases n <;> norm_num at this
    obtain rfl : n = 4 := le_antisymm hle hge
    obtain ⟨h3, h1⟩ := (ToE.MaximalLasting.lasting_max4 σ).2.mp h
    exact ⟨rfl, isThreeCycle_of_cube σ h3 h1⟩
  · rintro ⟨rfl, h⟩
    exact (ToE.LeastDisturbance.four_three_cycle σ h).2.2

end ToE.FiveModeSelection
