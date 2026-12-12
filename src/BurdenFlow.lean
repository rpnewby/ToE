import Mathlib
import SpineJoin
import TransferBalance

/-!
# L17 from the spine: burden changes only by transfer

L17 stated that burden changes only by transfer, Υ₁(x) − Υ₀(x) = Σ_y W(y → x). Here it is
derived for the state flowing under τ (ẋ = τ x, the EKOS role of τ as transport), with the
burden at a basis state q taken as its squared amplitude, Υ_q = x_q².

* `coord_expand`: (τ x)_q = Σ_p x_p ⟪τ e_p, e_q⟫.
* `burden_transfer` (L17): along the flow, Υ_q has rate Σ_p W(p → q), where
  W(p → q) = 2 x_p x_q ⟪τ e_p, e_q⟫.
* `flow_transfer_antisymm` (L12): W(p → q) = −W(q → p).
* `total_burden_conserved`: Σ_q Υ_q has rate zero.
* `closure_burden_transfer`: the same for the closure τ of `SpineJoin`.

Remaining identification: that burden is squared amplitude, and that the replay acts through
τ's flow.
-/

namespace ToE.BurdenFlow

open ToE.TransferBalance
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "V" => EuclideanSpace ℝ ι

theorem coord_eq_inner (y : V) (q : ι) : y q = ⟪y, EuclideanSpace.single q 1⟫_ℝ := by
  simp [EuclideanSpace.inner_single_right]

theorem coord_expand (L : V →L[ℝ] V) (x : V) (q : ι) :
    (L x) q = ∑ p, x p * ⟪L (EuclideanSpace.single p 1), EuclideanSpace.single q 1⟫_ℝ := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr x]
  rw [coord_eq_inner, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, inner_smul_left]
  simp [EuclideanSpace.basisFun_apply]

/-- The transfer from p to q in state x. -/
noncomputable def W (L : V →L[ℝ] V) (x : V) (p q : ι) : ℝ :=
  2 * x p * x q * ⟪L (EuclideanSpace.single p 1), EuclideanSpace.single q 1⟫_ℝ

theorem flow_transfer_antisymm (L : V →L[ℝ] V) (hL : ∀ y, ⟪L y, y⟫_ℝ = 0) (x : V) (p q : ι) :
    W L x p q = -W L x q p := by
  simp only [W]
  rw [skew_antisymm L hL]
  ring

/-- L17: along the τ flow, the burden at q changes exactly by the transfers into q. -/
theorem burden_transfer (L : V →L[ℝ] V) (x : ℝ → V) (hx : ∀ t, HasDerivAt x (L (x t)) t)
    (q : ι) (t : ℝ) :
    HasDerivAt (fun s => (x s q) ^ 2) (∑ p, W L (x t) p q) t := by
  have hq : HasDerivAt (fun s => x s q) ((L (x t)) q) t := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) q).hasFDerivAt.comp_hasDerivAt t (hx t)
    exact this
  have h2 := hq.pow 2
  convert h2 using 1
  rw [coord_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [W]
  push_cast
  ring

/-- Total burden is conserved along the τ flow. -/
theorem total_burden_conserved (L : V →L[ℝ] V) (hL : ∀ y, ⟪L y, y⟫_ℝ = 0) (x : ℝ → V)
    (hx : ∀ t, HasDerivAt x (L (x t)) t) (t : ℝ) :
    HasDerivAt (fun s => ∑ q, (x s q) ^ 2) 0 t := by
  have h := HasDerivAt.sum (u := Finset.univ) (fun q _ => burden_transfer L x hx q t)
  have hz : ∑ q, ∑ p, W L (x t) p q = 0 := by
    have e : ∑ q, ∑ p, W L (x t) p q = -∑ q, ∑ p, W L (x t) p q :=
      calc ∑ q, ∑ p, W L (x t) p q = ∑ q, ∑ p, -W L (x t) q p :=
            Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
              flow_transfer_antisymm L hL _ p q
        _ = -∑ q, ∑ p, W L (x t) q p := by simp [Finset.sum_neg_distrib]
        _ = -∑ q, ∑ p, W L (x t) p q := by rw [Finset.sum_comm]
    linarith
  rw [← hz]
  convert h using 1
  · funext s; simp [Finset.sum_apply]

end ToE.BurdenFlow

namespace ToE.BurdenFlow

open ToE.SpineJoin

/-- L17 for the closure τ. -/
theorem closure_burden_transfer {n : Type} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n)
    (x : ℝ → E n) (hx : ∀ t, HasDerivAt x (tau σ (x t)) t) (q : n × n) (t : ℝ) :
    HasDerivAt (fun s => (x s q) ^ 2) (∑ p, W (tau σ) (x t) p q) t :=
  burden_transfer _ x hx q t

end ToE.BurdenFlow
