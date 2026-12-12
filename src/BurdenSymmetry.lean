import Mathlib
import BurdenFlow

/-!
# L9 from the spine: equal burden weights

L9 stated that burden is linear, symmetric in its three components and unit-normalised:
Υ = ΔM + ΔX + ΔE. `UpsilonNorm.norm_not_unique` shows A0 does not fix the weights. Here they
are fixed by the τ flow of `BurdenFlow`.

* `weights_equal_of_coupled`: if the weighted burden Σ_q w_q x_q² is conserved along ẋ = τx for
  every state, and τ couples components i and j, then w_i = w_j.
* `weights_equal_of_connected`: weights are equal across any chain of couplings.
* `three_component_weights`: for three components linked by τ (M–X and X–E), with the scale
  fixed by w_M = 1, all three weights are 1, so Υ = ΔM + ΔX + ΔE.

Remaining identification: that τ couples the three burden components; the unit scale is a
choice of units.
-/

namespace ToE.BurdenSymmetry

open ToE.TransferBalance
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "V" => EuclideanSpace ℝ ι

/-- τ couples j into i. -/
def Coupled (L : V →L[ℝ] V) (i j : ι) : Prop := ⟪L (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫_ℝ ≠ 0

theorem coupled_symm (L : V →L[ℝ] V) (hL : ∀ y, ⟪L y, y⟫_ℝ = 0) {i j : ι}
    (h : Coupled L i j) : Coupled L j i := by
  intro h'
  apply h
  rw [skew_antisymm L hL, h', neg_zero]

theorem weights_equal_of_coupled (L : V →L[ℝ] V) (hL : ∀ y, ⟪L y, y⟫_ℝ = 0) (w : ι → ℝ)
    (hcons : ∀ x : V, ∑ q, w q * x q * (L x) q = 0) {i j : ι} (hij : i ≠ j)
    (hc : Coupled L i j) : w i = w j := by
  have h := hcons (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))
  have hLq : ∀ q, (L (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))) q = ⟪L (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single q (1 : ℝ)⟫_ℝ + ⟪L (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single q (1 : ℝ)⟫_ℝ := by
    intro q
    rw [map_add, BurdenFlow.coord_eq_inner, inner_add_left]
  have hii : ⟪L (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0 := hL _
  have hjj : ⟪L (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 := hL _
  have hji : ⟪L (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = -⟪L (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫_ℝ := skew_antisymm L hL _ _
  rw [Finset.sum_eq_add i j hij (fun c _ hc => ?_) (by simp) (by simp)] at h
  · simp only [hLq, PiLp.add_apply, EuclideanSpace.single_apply, if_pos rfl,
      if_neg hij, if_neg (Ne.symm hij), hii, hjj, hji] at h
    simp only [if_true, add_zero, zero_add, mul_one] at h
    have : (w i - w j) * ⟪L (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact absurd h0 hc
  · simp [EuclideanSpace.single_apply, hc.1, hc.2]

theorem weights_equal_of_connected (L : V →L[ℝ] V) (hL : ∀ y, ⟪L y, y⟫_ℝ = 0) (w : ι → ℝ)
    (hcons : ∀ x : V, ∑ q, w q * x q * (L x) q = 0) {i j : ι}
    (h : Relation.ReflTransGen (fun a b => a ≠ b ∧ Coupled L a b) i j) : w i = w j := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (weights_equal_of_coupled L hL w hcons hbc.1 hbc.2)

/-- Three burden components (M, X, E) linked by τ: unit weights. -/
theorem three_component_weights (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hL : ∀ y, ⟪L y, y⟫_ℝ = 0) (w : Fin 3 → ℝ)
    (hcons : ∀ x : EuclideanSpace ℝ (Fin 3), ∑ q, w q * x q * (L x) q = 0)
    (hMX : Coupled L 0 1) (hXE : Coupled L 1 2) (hunit : w 0 = 1) :
    w 0 = 1 ∧ w 1 = 1 ∧ w 2 = 1 := by
  have h01 := weights_equal_of_coupled L hL w hcons (by decide) hMX
  have h12 := weights_equal_of_coupled L hL w hcons (by decide) hXE
  exact ⟨hunit, h01 ▸ hunit, h12 ▸ h01 ▸ hunit⟩

end ToE.BurdenSymmetry
