import ConditionLattice

/-!
# What A and O add between the rungs of the ladder (GCPU-03, G03)

`ConditionLattice` gives a ladder of guaranteed structure: every model is eventually settled
(each possibility on one fixed mark) exactly when S, C and F are in the subset (8 subsets); settled
with different possibilities on different marks exactly when R, S, C and F are (4 subsets); and
the retained finite count `Q` exactly on the full set (1 subset). This file fills the gap between
the last two rungs, the open GCPU-03 item "what A and O add".

* `SettledInjFin`, `SettledInjTwo`: settled and injective, with finitely many marks in use, or
  with at least two.
* `holds_A_of_fin`, `holds_O_of_two`: each extra property already gives its condition.
* `settledInjFin_iff`: every model is settled, injective and finite exactly when R, A, S, C and F
  are in the subset.
* `settledInjTwo_iff`: every model is settled, injective and has two marks exactly when O, R, S,
  C and F are in the subset.
* `settled_mark_unique`: the eventual mark of a settled system is unique, so
  `Q_iff_fin_two`: `Q` is exactly the conjunction of the two new rungs.
* `card_rungs`: each new rung holds on 2 subsets.

Classification for G03: exact characterisation. Above "settled and injective", A adds exactly
finiteness (finitely many possibilities, equivalently marks) and O adds exactly non-triviality
(at least two). The two are independent: each holds on two subsets, and `Q` needs both. The
ladder is 8 ⊃ 4 ⊃ {2, 2} ⊃ 1.
-/

namespace ToE.LadderRungs

open ToE.SixConditions ToE.ConditionLattice

/-- Settled and injective, with finitely many marks in use. -/
def SettledInjFin (s : System) : Prop :=
  ∃ N, ∃ κ : s.Ω → s.Λ, (∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x) ∧
    (∀ x y, κ x = κ y → x = y) ∧ ∃ L : List s.Λ, ∀ x, κ x ∈ L

/-- Settled and injective, with at least two marks in use. -/
def SettledInjTwo (s : System) : Prop :=
  ∃ N, ∃ κ : s.Ω → s.Λ, (∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x) ∧
    (∀ x y, κ x = κ y → x = y) ∧ ∃ x y, κ x ≠ κ y

/-- **Finitely many settled marks give A.** -/
theorem holds_A_of_fin {s : System} (h : SettledInjFin s) : Holds .A s := by
  obtain ⟨N, κ, hN, -, L, hL⟩ := h
  exact ⟨N, fun t ht => ⟨L, fun x l hr => ((hN t ht x l).1 hr) ▸ hL x⟩⟩

/-- **Two settled marks give O.** -/
theorem holds_O_of_two {s : System} (h : SettledInjTwo s) : Holds .O s := by
  obtain ⟨N, κ, -, -, x, y, hxy⟩ := h
  exact ⟨x, y, fun he => hxy (he ▸ rfl)⟩

theorem settledInj_of_fin {s : System} (h : SettledInjFin s) : SettledInj s := by
  obtain ⟨N, κ, hN, hi, -⟩ := h
  exact ⟨N, κ, hN, hi⟩

theorem settledInj_of_two {s : System} (h : SettledInjTwo s) : SettledInj s := by
  obtain ⟨N, κ, hN, hi, -⟩ := h
  exact ⟨N, κ, hN, hi⟩

/-- **Settled, injective and finite exactly with R, A, S, C, F.** -/
theorem settledInjFin_iff (T : Finset Cond) :
    (∀ s, SatSet T s → SettledInjFin s) ↔
      Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.S ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T := by
  constructor
  · intro h
    obtain ⟨hR, hS, hC, hF⟩ := (settledInj_iff T).1 fun s hs => settledInj_of_fin (h s hs)
    have hA : ({Cond.A} : Finset Cond) ⊆ T := (implies_iff T {Cond.A}).1 fun s hs c hc => by
      rw [Finset.mem_singleton.1 hc]
      exact holds_A_of_fin (h s hs)
    exact ⟨hR, hA (Finset.mem_singleton_self _), hS, hC, hF⟩
  · rintro ⟨hR, hA, hS, hC, hF⟩ s hs
    obtain ⟨N, κ, hN, hi⟩ := (settledInj_iff T).2 ⟨hR, hS, hC, hF⟩ s hs
    obtain ⟨NA, hAt⟩ := hs _ hA
    obtain ⟨L, hL⟩ := hAt (N + NA) (by omega)
    exact ⟨N, κ, hN, hi, L, fun x => hL x _ ((hN _ (by omega) x _).2 rfl)⟩

/-- **Settled, injective and with two marks exactly with O, R, S, C, F.** -/
theorem settledInjTwo_iff (T : Finset Cond) :
    (∀ s, SatSet T s → SettledInjTwo s) ↔
      Cond.O ∈ T ∧ Cond.R ∈ T ∧ Cond.S ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T := by
  constructor
  · intro h
    obtain ⟨hR, hS, hC, hF⟩ := (settledInj_iff T).1 fun s hs => settledInj_of_two (h s hs)
    have hO : ({Cond.O} : Finset Cond) ⊆ T := (implies_iff T {Cond.O}).1 fun s hs c hc => by
      rw [Finset.mem_singleton.1 hc]
      exact holds_O_of_two (h s hs)
    exact ⟨hO (Finset.mem_singleton_self _), hR, hS, hC, hF⟩
  · rintro ⟨hO, hR, hS, hC, hF⟩ s hs
    obtain ⟨N, κ, hN, hi⟩ := (settledInj_iff T).2 ⟨hR, hS, hC, hF⟩ s hs
    obtain ⟨a, b, hab⟩ := (hs _ hO : CondO s)
    exact ⟨N, κ, hN, hi, a, b, fun he => hab (hi a b he)⟩

/-- **The eventual mark of a settled system is unique.** -/
theorem settled_mark_unique {s : System} {N N' : ℕ} {κ κ' : s.Ω → s.Λ}
    (h : ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x)
    (h' : ∀ t, N' ≤ t → ∀ x l, s.reg x l t ↔ l = κ' x) : κ = κ' :=
  funext fun x => (h' (N + N') (by omega) x (κ x)).1 ((h _ (by omega) x _).2 rfl)

/-- **`Q` is exactly the two new rungs together.** -/
theorem Q_iff_fin_two (s : System) : Q s ↔ SettledInjFin s ∧ SettledInjTwo s := by
  constructor
  · rintro ⟨N, κ, hN, hi, hL, h2⟩
    exact ⟨⟨N, κ, hN, hi, hL⟩, ⟨N, κ, hN, hi, h2⟩⟩
  · rintro ⟨⟨N, κ, hN, hi, hL⟩, ⟨N', κ', hN', -, h2⟩⟩
    have := settled_mark_unique hN hN'
    subst this
    exact ⟨N, κ, hN, hi, hL, h2⟩

/-- **Each new rung holds on 2 subsets.** -/
theorem card_rungs :
    (Finset.univ.filter fun T : Finset Cond =>
      Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.S ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T).card = 2 ∧
    (Finset.univ.filter fun T : Finset Cond =>
      Cond.O ∈ T ∧ Cond.R ∈ T ∧ Cond.S ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T).card = 2 := by
  decide

end ToE.LadderRungs
