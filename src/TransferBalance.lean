import Mathlib
import SpineJoin

/-!
# L12 from the spine: transfers through τ are antisymmetric

L12 stipulated that transfers are antisymmetric, W(x → y) = −W(y → x). The EKOS record gives τ
the role "linear coupling or transport through A and A*", and `SpineJoin.tau_skew` proves the
closure τ is skew. Reading a transfer as the τ-transport from one basis state to another,
W(p → q) = ⟪τ e_p, e_q⟫, antisymmetry is a theorem:

* `skew_antisymm`: any skew linear map satisfies ⟪L x, y⟫ = −⟪L y, x⟫.
* `transfer_antisymm`: W(p → q) = −W(q → p) for the closure τ.
* `transfer_balance`: the transfers sum to zero; `transfer_self`: no state transfers to itself.

So L12 is no longer a stipulation once transfers are identified with τ-transport. With L17 the
total burden is then conserved (`burden_conserved`).
-/

namespace ToE.TransferBalance

open ToE.SpineJoin
open scoped InnerProductSpace

theorem skew_antisymm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : F →L[ℝ] F) (hL : ∀ x, ⟪L x, x⟫_ℝ = 0) (x y : F) : ⟪L x, y⟫_ℝ = -⟪L y, x⟫_ℝ := by
  have h := hL (x + y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hL x, hL y] at h
  linarith

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The τ-transport from basis state p to basis state q. -/
noncomputable def transfer (σ : Equiv.Perm n) (p q : n × n) : ℝ :=
  ⟪tau σ (EuclideanSpace.single p 1), EuclideanSpace.single q 1⟫_ℝ

theorem transfer_antisymm (σ : Equiv.Perm n) (p q : n × n) :
    transfer σ p q = -transfer σ q p :=
  skew_antisymm _ (tau_skew σ) _ _

theorem transfer_self (σ : Equiv.Perm n) (p : n × n) : transfer σ p p = 0 :=
  tau_skew σ _

theorem transfer_balance (σ : Equiv.Perm n) : ∑ p, ∑ q, transfer σ p q = 0 := by
  have h : ∑ p, ∑ q, transfer σ p q = -∑ q, ∑ p, transfer σ q p :=
    calc ∑ p, ∑ q, transfer σ p q = ∑ p, ∑ q, -transfer σ q p :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => transfer_antisymm σ p q
      _ = -∑ p, ∑ q, transfer σ q p := by simp [Finset.sum_neg_distrib]
      _ = -∑ q, ∑ p, transfer σ q p := by rw [Finset.sum_comm]
  linarith

end ToE.TransferBalance
