import Mathlib
import TransferBalance

/-!
# Matrix elements of a skew generator (does not fix L2's exchange sign)

For a skew L (⟪L y, y⟫ = 0) and ψ(p, q) = ⟪L e_p, e_q⟫:
* `exchange_antisymm`: ψ(q, p) = −ψ(p, q);
* `pauli`: ψ(p, p) = 0;
* `no_bosonic_pair`: if also ψ(q, p) = ψ(p, q), then ψ(p, q) = 0;
* `exchange_sign_unique`: if ψ(q, p) = s · ψ(p, q) with ψ(p, q) ≠ 0, then s = −1.

These are correct theorems about a skew operator, but they do not fix L2's exchange sign
(premise P5), and the theorem names overstate them. Corrected 16 Dec 2026.

* ψ is `TransferBalance.transfer` under another name: the one-body amplitude for a single state
  to pass from basis state p to basis state q. Swapping p and q reverses the transition; it does
  not exchange two quanta. Read so, `exchange_antisymm` is L12 (antisymmetric transfers) again,
  and `pauli` says a state does not transfer to itself, not that a mode holds at most one quantum.
* Skewness is norm (burden) conservation, which every quantum system has, whatever its
  statistics: the second-quantised lift Σ τ_pq a_p† a_q of the same skew τ is skew on the bosonic
  Fock space as well as the fermionic one, and the bosonic two-quantum sector is invariant and
  non-empty. In complex form the generator −iH of real hopping H is symmetric, not antisymmetric.
* So a two-quantum amplitude cannot be identified with τ's matrix element: it is a different
  object (a vector in the two-quantum space, not a one-body transition). The identification
  recorded here earlier as "remaining" fails rather than stays open.

P5 stays cited (the spin-statistics theorem). `CrossModeSign` shows the mode algebra alone cannot
fix it. A native route would have to use rotation behaviour (spin), for example Spin(4)
covariance of the P17 carrier together with OS reflection positivity; that is not shown.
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
