import Mathlib
import TransferBalance

/-!
# L2 from the spine: the exchange sign is −1

`NativeLaws` derives the exclusion half of L2 (under R, C and F every mark is a two-state
mode) and leaves the exchange sign open: fermionic −1 or hard-core bosonic +1. Here the sign is
fixed by τ. Take the two-mode amplitude carried by τ to be its matrix element,
ψ(p, q) = ⟪τ e_p, e_q⟫. Then
* `exchange_antisymm`: ψ(q, p) = −ψ(p, q), sign −1 under exchange;
* `pauli`: ψ(p, p) = 0, no two quanta in one mode, agreeing with the exclusion of `NativeLaws`;
* `no_bosonic_pair`: a pair amplitude that is also symmetric (+1) vanishes, so a skew τ carries
  no bosonic pair at all;
* `exchange_sign_unique`: if ψ(q, p) = s · ψ(p, q) with ψ(p, q) ≠ 0, then s = −1.

Remaining identification: that two-mode amplitudes are τ's matrix elements.
-/

namespace ToE.PairExchange

open ToE.TransferBalance
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "V" => EuclideanSpace ℝ ι

/-- The two-mode amplitude carried by L. -/
noncomputable def psi (L : V →L[ℝ] V) (p q : ι) : ℝ :=
  ⟪L (EuclideanSpace.single p 1), EuclideanSpace.single q 1⟫_ℝ

theorem exchange_antisymm (L : V →L[ℝ] V) (hL : ∀ y, ⟪L y, y⟫_ℝ = 0) (p q : ι) :
    psi L q p = -psi L p q := by
  simp only [psi]
  exact skew_antisymm L hL _ _

theorem pauli (L : V →L[ℝ] V) (hL : ∀ y, ⟪L y, y⟫_ℝ = 0) (p : ι) : psi L p p = 0 :=
  hL _

theorem no_bosonic_pair (L : V →L[ℝ] V) (hL : ∀ y, ⟪L y, y⟫_ℝ = 0) (p q : ι)
    (hsym : psi L q p = psi L p q) : psi L p q = 0 := by
  have := exchange_antisymm L hL p q
  linarith

theorem exchange_sign_unique (L : V →L[ℝ] V) (hL : ∀ y, ⟪L y, y⟫_ℝ = 0) (p q : ι) (s : ℝ)
    (hs : psi L q p = s * psi L p q) (hne : psi L p q ≠ 0) : s = -1 := by
  have h := exchange_antisymm L hL p q
  rw [h] at hs
  have : (s + 1) * psi L p q = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · exact absurd h0 hne

end ToE.PairExchange
