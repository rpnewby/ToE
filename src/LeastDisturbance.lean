import Mathlib
import NativeSigma
import CycleTable
import MaximalLasting

/-!
# Least disturbance with lasting motion selects a three-cycle (NA-G1 variant 2, T4)

Protocol: rpnewby/GRA `docs/NA_G1_PROTOCOL_v2.md`, committed before this file.

The native settling permutation σ (`NativeSigma`) compares the first complete registration `k`
with the settled one `κ`, `κ ∘ σ = k`. The possibilities the history *moves* are those whose
first complete mark is not their settled mark.

* `moved_iff_support`: a possibility is moved exactly when σ moves it, so the number of moved
  possibilities is the size of σ's support.
* `three_le_support`: if σ is not an involution (lasting motion, `NativeComplex.spine_J_ne_zero_iff`)
  it moves at least three possibilities.
* `support_three_iff`: it moves exactly three exactly when it is a three-cycle.
* `three_cycle_attained`: for every `n ≥ 3` some model of the six has a three-cycle as native σ.
* `lasting_dim_three_cycle`: for a three-cycle on `n` possibilities the lasting sector has real
  dimension `4n - 6`.
* `four_three_cycle`: on four possibilities a three-cycle has cycle type (3, 1), the case with
  lasting symmetry U(5) and the U(2) × U(3) block (`NativeComplex.n4_U5`, `NativeColour`).

Reading (prose, corrected after independent review, 19 December 2026). If reality has lasting
motion (the owner's stage S4, σ² ≠ 1) and its history moves as few possibilities as lasting motion
allows (least endpoint disturbance), then σ is a single three-cycle with the other possibilities
fixed; on four possibilities that is the colour case, and the lasting sector, of real dimension
`4n - 6` (half that over the native complex structure), has complex dimension five exactly when
`n = 4`. S4, least disturbance and four possibilities are all premises. Least disturbance is not
derived from the economy that characterises the six: `refSys (1 2 3 4)` and `refSys (1 2 3)` on four
possibilities have the same settled record, satisfy the six and S4, are locally stable at every
replay, and differ on least disturbance. The precise link is that the two endpoint registrations
together use `n + |support σ|` distinct pairs, so least disturbance minimises the pairs used across
the two endpoints; charging for that union and restricting the competitors to S4 are additional
choices. Other minimality notions differ: fewest replays selects nothing (one step suffices for
every σ), and least order agrees with least disturbance only up to five possibilities (from six it
also admits two disjoint three-cycles). Least disturbance and maximal lasting symmetry agree on four
possibilities and disagree from six on.
-/

namespace ToE.LeastDisturbance

open ToE.SixConditions ToE.NativeSigma ToE.ConditionNeighbourhood ToE.NativeComplex
  ToE.CycleTable Module

/-- **A possibility is moved by the history exactly when σ moves it.** -/
theorem moved_iff_support {s : System} {κ k : s.Ω → s.Λ} {t : ℕ}
    (hk : FirstComplete s κ t k) (hκ : Function.Injective κ) [Fintype s.Ω] [DecidableEq s.Ω]
    (x : s.Ω) : k x ≠ κ x ↔ x ∈ (nativeSigma hk hκ).support := by
  rw [Equiv.Perm.mem_support, ← nativeSigma_spec hk hκ x]
  exact ⟨fun h e => h (by rw [e]), fun h e => h (hκ e)⟩

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Lasting motion moves at least three possibilities.** -/
theorem three_le_support (σ : Equiv.Perm α) (h : σ * σ ≠ 1) : 3 ≤ σ.support.card := by
  by_contra hlt
  push Not at hlt
  have h1 : σ.support.card ≠ 1 := Equiv.Perm.card_support_ne_one σ
  interval_cases hc : σ.support.card
  · exact h (by rw [Equiv.Perm.card_support_eq_zero.1 hc, one_mul])
  · exact h1 rfl
  · obtain ⟨x, y, hxy, rfl⟩ := Equiv.Perm.card_support_eq_two.1 hc
    exact h (Equiv.swap_mul_self x y)

/-- **Exactly three are moved exactly for a three-cycle.** -/
theorem support_three_iff (σ : Equiv.Perm α) : σ.support.card = 3 ↔ σ.IsThreeCycle :=
  card_support_eq_three_iff

theorem threeCycle_not_involution {σ : Equiv.Perm α} (h : σ.IsThreeCycle) : σ * σ ≠ 1 := by
  intro h2
  have hd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h2)
  rw [h.orderOf] at hd
  norm_num at hd

/-- **For every `n ≥ 3` a model of the six has a three-cycle as its native σ.** -/
theorem three_cycle_attained {n : ℕ} (hn : 3 ≤ n) :
    ∃ π : Equiv.Perm (Fin n), π.IsThreeCycle ∧ P (refSys π) ∧
      nativeSigma (refSys_first π).2 Function.injective_id = π := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  refine ⟨Equiv.swap a b * Equiv.swap a c, Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hac hbc,
    nativeSigma_any (by omega) _⟩

/-- Fixed points and support are complementary. -/
theorem fixCount_add_support (τ : Equiv.Perm α) :
    fixCount τ + τ.support.card = Fintype.card α := by
  unfold fixCount
  rw [Equiv.Perm.support, ← Finset.card_univ]
  exact Finset.card_filter_add_card_filter_not _

/-- **For a three-cycle on `n` possibilities the lasting sector has real dimension `4n - 6`.** -/
theorem lasting_dim_three_cycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : σ.IsThreeCycle) :
    finrank ℝ (LinearMap.range (Tσ σ)) = 4 * n - 6 := by
  have h3 : σ ^ 3 = 1 := by rw [← h.orderOf]; exact pow_orderOf_eq_one σ
  have h6 : σ ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3, one_pow]
  have hsq : (σ * σ).IsThreeCycle := h.isThreeCycle_sq
  have hfix := fixCount_add_support (σ * σ)
  rw [hsq.card_support, Fintype.card_fin] at hfix
  have key := finrank_div6 σ h6
  rw [Fintype.card_fin] at key
  have hn : 3 ≤ n := by
    have := Finset.card_le_univ σ.support
    rw [h.card_support, Fintype.card_fin] at this
    exact this
  have hf : fixCount (σ * σ) = n - 3 := by omega
  rw [hf] at key
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 3 = m by omega] at key
  have e : finrank ℝ (LinearMap.range (Tσ σ)) = 4 * m + 6 := by
    ring_nf at key
    linarith
  rw [e]
  omega

/-- **On four possibilities a three-cycle has cycle type (3, 1) and lasting dimension ten.** -/
theorem four_three_cycle (σ : Equiv.Perm (Fin 4)) (h : σ.IsThreeCycle) :
    σ ^ 3 = 1 ∧ σ ≠ 1 ∧ finrank ℝ (LinearMap.range (Tσ σ)) = 10 := by
  have h3 : σ ^ 3 = 1 := by rw [← h.orderOf]; exact pow_orderOf_eq_one σ
  have h1 : σ ≠ 1 := fun e => by have := h.card_support; rw [e] at this; simp at this
  exact ⟨h3, h1, (ToE.MaximalLasting.lasting_max4 σ).2.2 ⟨h3, h1⟩⟩

end ToE.LeastDisturbance
