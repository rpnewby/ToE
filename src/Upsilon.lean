import Mathlib
import BurdenFamily

/-!
# Υ, the realised norm of the burden family (RTP_UPPER_LINKS, Υ link)

Source meaning (P1422_DELTA_BURDEN_THREE_COORDINATE_RESTORATION_v1): Υ is the same-carrier,
null-separating realised norm of the burden triple (Δ_M, Δ_X, Δ_E); the stated law L9 takes it linear,
symmetric and unit-normalised. With the burden family read as the residuals of C, R and F
(`BurdenFamily.lean`), on a finite set of possibilities:

* `upsilonCount`: the unit-normalised count, |Δ_M| + |Δ_X| + |Δ_E| (pairs counted ordered for Δ_X).
* `upsilon_eq_E`: with persistence from birth and C, R from some replay on, Υ = |Δ_E| at every replay.
* `upsilon_antitone`: with persistence, |Δ_E| never increases, so Υ never increases along a history.
* `upsilon_zero_iff_kappa`: in that regime Υ = 0 at a replay exactly when the registration there is an
  injective κ. Υ is null-separating and is a Lyapunov function of the history, reaching zero exactly
  at closure.

What this does and does not show. In the persistent regime the three components do not compete: only
Δ_E is ever nonzero, so the linear symmetric form of L9 and any other null-separating, increasing
function of the counts give the same zero set and the same ordering of replays. L9's specific weights
are therefore not tested in that regime; they matter only in a pre-persistence epoch, where Δ_M and
Δ_X can be nonzero (`mx_needs_late_persistence`), and there they remain a stated law.
-/

namespace ToE.Upsilon

open ToE.SixConditions ToE.BurdenFamily Classical

variable (s : System) [Fintype s.Ω]

noncomputable def cardE (t : Nat) : ℕ := (Finset.univ.filter fun x => resE s t x).card
noncomputable def cardM (t : Nat) : ℕ := (Finset.univ.filter fun x => resM s t x).card
noncomputable def cardX (t : Nat) : ℕ :=
  (Finset.univ.filter fun p : s.Ω × s.Ω => resX s t p.1 p.2).card

noncomputable def upsilonCount (t : Nat) : ℕ := cardM s t + cardX s t + cardE s t

theorem upsilon_eq_E (hS : Always (SAt s)) (hC : Eventually (CAt s)) (hR : Eventually (RAt s))
    (t : Nat) : upsilonCount s t = cardE s t := by
  obtain ⟨hM, hX⟩ := only_E_under_birth_persistence s hS hC hR t
  have h1 : cardM s t = 0 := by
    simp only [cardM, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x _ => hM x
  have h2 : cardX s t = 0 := by
    simp only [cardX, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun p _ => hX p.1 p.2
  simp [upsilonCount, h1, h2]

theorem cardE_antitone (hS : Always (SAt s)) (t : Nat) : cardE s (t + 1) ≤ cardE s t := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact resE_shrinks s (hS t) x hx

theorem upsilon_antitone (hS : Always (SAt s)) (hC : Eventually (CAt s)) (hR : Eventually (RAt s))
    (t : Nat) : upsilonCount s (t + 1) ≤ upsilonCount s t := by
  rw [upsilon_eq_E s hS hC hR, upsilon_eq_E s hS hC hR]
  exact cardE_antitone s hS t

theorem upsilon_zero_iff_kappa (hS : Always (SAt s)) (hC : Eventually (CAt s))
    (hR : Eventually (RAt s)) (t : Nat) :
    upsilonCount s t = 0 ↔
      ∃ κ : s.Ω → s.Λ, (∀ a b, κ a = κ b → a = b) ∧ ∀ x l, s.reg x l t ↔ κ x = l := by
  rw [upsilon_eq_E s hS hC hR, ← burden_zero_iff_kappa s t]
  obtain ⟨hM, hX⟩ := only_E_under_birth_persistence s hS hC hR t
  simp only [cardE, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
  exact ⟨fun h => ⟨hM, hX, h⟩, fun h => h.2.2⟩

end ToE.Upsilon
