import Mathlib
import SixConditions
import TauCircle

/-!
# The bridge, A and U(1): no continuum can be registered

The bridge law requires every physical registration to satisfy all six conditions at every
replay. `TauCircle` showed that under A the group of κ's self-action is the cyclic ℤ_m, never
U(1). Here the tension is located exactly.

* `finite_of_RAF`: separation R, finiteness A and completion F at one replay force the
  registered domain to be finite.
* `finite_of_history`: the weaker, history-based reading forces it too. Suppose persistence S
  and single-valuedness C hold always, completion F and A hold at one replay N, and possibilities
  are separated only by their whole history of records. The domain is still finite: each
  possibility is fixed by its mark and the replay at which it was first registered.
* `circle_unregistrable`, `circle_unregistrable_history`: so no registration of U(1) (the
  circle group) satisfies either set of conditions.

Consequence for the bridge as stated: every registration it governs has a finite domain. A
faithful, complete registration of U(1), of a continuous state space (L5's complex amplitudes)
or of ℝ⁴ (L10, L18) violates it at some replay. To register a continuum, the bridge must give up
one of: A (as `GeneratorDrops.drop_A` does, coherently); S or C at some replay (registration at
increasing resolution, refining marks); F; or separation, even by history. The U(1) limit
premise of `TauCircle` is exactly such a relaxation.
-/

namespace ToE.ContinuumBarrier

open ToE.SixConditions

theorem finite_of_RAF (s : System) (t : Nat) (hR : RAt s t) (hA : AAt s t) (hF : FAt s t) :
    Finite s.Ω := by
  classical
  obtain ⟨L, hL⟩ := hA
  choose κ hκ using hF
  exact Finite.of_injective (β := L.toFinset)
    (fun x => ⟨κ x, List.mem_toFinset.2 (hL x (κ x) (hκ x))⟩)
    (fun x y h => hR x y (κ x) (hκ x) (by
      have : κ x = κ y := congrArg Subtype.val h
      rw [this]; exact hκ y))

theorem persist (s : System) (hS : Always (SAt s)) {x : s.Ω} {l : s.Λ} {a b : Nat}
    (h : s.reg x l a) (hab : a ≤ b) : s.reg x l b := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact hS n x l ih

/-- Separation by the whole history of records. -/
def HistorySeparates (s : System) : Prop :=
  ∀ x y : s.Ω, (∀ t l, s.reg x l t ↔ s.reg y l t) → x = y

theorem finite_of_history (s : System) (hS : Always (SAt s)) (hC : Always (CAt s))
    (N : Nat) (hF : FAt s N) (hA : AAt s N) (hsep : HistorySeparates s) : Finite s.Ω := by
  classical
  obtain ⟨L, hL⟩ := hA
  choose κ hκ using hF
  have hex : ∀ x, ∃ t, ∃ l, s.reg x l t := fun x => ⟨N, κ x, hκ x⟩
  let ft : s.Ω → Nat := fun x => Nat.find (hex x)
  have hft : ∀ x, ft x ≤ N := fun x => Nat.find_min' (hex x) ⟨κ x, hκ x⟩
  -- every mark x ever carries is κ x
  have hmark : ∀ x t l, s.reg x l t → l = κ x := by
    intro x t l h
    rcases le_total t N with htN | hNt
    · exact hC N x l (κ x) (persist s hS h htN) (hκ x)
    · exact hC t x l (κ x) h (persist s hS (hκ x) hNt)
  -- the record of x at t is {κ x} from ft x on, and empty before
  have hrec : ∀ x t l, s.reg x l t ↔ (ft x ≤ t ∧ l = κ x) := by
    intro x t l
    constructor
    · intro h
      exact ⟨Nat.find_min' (hex x) ⟨l, h⟩, hmark x t l h⟩
    · rintro ⟨ht, rfl⟩
      obtain ⟨l0, hl0⟩ := Nat.find_spec (hex x)
      have := hmark x _ l0 hl0
      rw [this] at hl0
      exact persist s hS hl0 ht
  refine Finite.of_injective (β := L.toFinset × Fin (N + 1))
    (fun x => (⟨κ x, List.mem_toFinset.2 (hL x (κ x) (hκ x))⟩,
      ⟨ft x, Nat.lt_succ_of_le (hft x)⟩)) ?_
  intro x y h
  simp only [Prod.mk.injEq, Subtype.mk.injEq, Fin.mk.injEq] at h
  apply hsep
  intro t l
  rw [hrec x, hrec y, h.1, h.2]

theorem circle_unregistrable (s : System) (hΩ : s.Ω = Circle) (t : Nat) :
    ¬ (RAt s t ∧ AAt s t ∧ FAt s t) := by
  rintro ⟨hR, hA, hF⟩
  have hfin := finite_of_RAF s t hR hA hF
  have hinf := ToE.TauCircle.circle_infinite
  rw [← hΩ] at hinf
  exact not_finite s.Ω

theorem circle_unregistrable_history (s : System) (hΩ : s.Ω = Circle) (N : Nat) :
    ¬ (Always (SAt s) ∧ Always (CAt s) ∧ FAt s N ∧ AAt s N ∧ HistorySeparates s) := by
  rintro ⟨hS, hC, hF, hA, hsep⟩
  have hfin := finite_of_history s hS hC N hF hA hsep
  have hinf := ToE.TauCircle.circle_infinite
  rw [← hΩ] at hinf
  exact not_finite s.Ω

end ToE.ContinuumBarrier
