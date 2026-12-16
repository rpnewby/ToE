import ConditionMultiplicity
import ConditionLattice

/-!
# The eventual universes of the R-multiplicity alternatives (G03, GCPU-09)

`ConditionLattice` classifies the eventual universes of the six by one number, the count of
possibilities `n ≥ 2` (`six_eventual_classes`). `ConditionMultiplicity` replaced R by "every used
mark carried by exactly `k` possibilities" (`PRk k`). This file classifies the eventual universes
of each `PRk k`.

* `Tail`, `tail_of_PRk`: from some replay on, a `PRk k` model sits each possibility on one fixed
  mark `κ x`, every mark in use carries exactly `k` possibilities, and finitely many marks are in
  use.
* `tail_finite`: so it has finitely many possibilities.
* `split`, `split_fst`: the possibilities are the marks in use times `k`, compatibly with `κ`.
* `card_split`: `|Ω| = #marks · k`.
* `evEquiv_of_card`: two such tails with the same number of possibilities have identical eventual
  behaviour.
* `PRk_eventual_classes`: for every `k`, two `PRk k` models have identical eventual behaviour
  exactly when they have the same number of possibilities; that number is at least 2 and a
  multiple of `k`; and every such number occurs.

Classification for G03: exact characterisation. The eventual universes of `PRk k` are indexed by
the multiples of `k` that are at least 2, one universe each; `k = 1` recovers the six.
-/

namespace ToE.MultiplicityClasses

open ToE.SixConditions ToE.ConditionLattice ToE.ConditionMultiplicity

variable {k : ℕ}

/-- A tail of an R-multiplicity model from replay `N` on. -/
structure Tail (s : System) (k N : ℕ) where
  κ : s.Ω → s.Λ
  reg : ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x
  fib : ∀ x, ∃ X : Finset s.Ω, X.card = k ∧ ∀ z, κ z = κ x ↔ z ∈ X
  fin : ∃ L : List s.Λ, ∀ x, κ x ∈ L

/-- **Every `PRk k` model has a tail.** -/
theorem tail_of_PRk {s : System} (h : PRk k s) : ∃ N, Nonempty (Tail s k N) := by
  obtain ⟨-, ⟨N1, hR⟩, ⟨N2, hA⟩, hC, hF, hS⟩ := h
  obtain ⟨N0, κ, hN⟩ := settled_of_SCF hS hC hF
  refine ⟨N0 + N1 + N2, ⟨κ, fun t ht => hN t (by omega), fun x => ?_, ?_⟩⟩
  · obtain ⟨X, hX, hz⟩ := hR (N0 + N1 + N2) (by omega) (κ x) ⟨x, (hN _ (by omega) x _).2 rfl⟩
    exact ⟨X, hX, fun z => by rw [← hz, hN _ (by omega) z (κ x)]; exact eq_comm⟩
  · obtain ⟨L, hL⟩ := hA (N0 + N1 + N2) (by omega)
    exact ⟨L, fun x => hL x _ ((hN _ (by omega) x _).2 rfl)⟩

variable {s : System} {N : ℕ}

/-- The marks in use. -/
abbrev Used (T : Tail s k N) : Type := {l : s.Λ // ∃ x, T.κ x = l}

/-- Each possibility's mark, as a mark in use. -/
def Tail.κu (T : Tail s k N) (x : s.Ω) : Used T := ⟨T.κ x, x, rfl⟩

/-- **A tail has finitely many possibilities.** -/
theorem tail_finite (T : Tail s k N) : Finite s.Ω := by
  classical
  obtain ⟨L, hL⟩ := T.fin
  have hfin : ∀ l, {z | T.κ z = l}.Finite := fun l => by
    by_cases h : ∃ x, T.κ x = l
    · obtain ⟨x, rfl⟩ := h
      obtain ⟨X, -, hz⟩ := T.fib x
      exact X.finite_toSet.subset fun z hz' => (hz z).1 hz'
    · push Not at h
      have : {z | T.κ z = l} = ∅ := Set.eq_empty_of_forall_notMem fun z hz => h z hz
      rw [this]
      exact Set.finite_empty
  have hsub : (Set.univ : Set s.Ω) ⊆ ⋃ l ∈ (L.toFinset : Set s.Λ), {z | T.κ z = l} :=
    fun x _ => Set.mem_iUnion₂.2 ⟨T.κ x, Finset.mem_coe.2 (List.mem_toFinset.2 (hL x)), rfl⟩
  exact Set.finite_univ_iff.1 ((L.toFinset.finite_toSet.biUnion fun l _ => hfin l).subset hsub)

theorem used_finite (T : Tail s k N) [Finite s.Ω] : Finite (Used T) :=
  Finite.of_surjective T.κu fun ⟨_, x, h⟩ => ⟨x, Subtype.ext h⟩

/-- **Every mark in use carries `k` possibilities.** -/
theorem fiber_card (T : Tail s k N) (u : Used T) : Nat.card {x // T.κu x = u} = k := by
  obtain ⟨l, x, rfl⟩ := u
  obtain ⟨X, hX, hz⟩ := T.fib x
  calc Nat.card {z // T.κu z = ⟨T.κ x, x, rfl⟩}
      = Nat.card {z // z ∈ X} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun z => Subtype.ext_iff.trans (hz z))
    _ = X.card := Nat.card_eq_finsetCard X
    _ = k := hX

/-- **The possibilities are the marks in use times `k`.** -/
noncomputable def split (T : Tail s k N) [Finite s.Ω] : s.Ω ≃ Used T × Fin k :=
  (Equiv.sigmaFiberEquiv T.κu).symm.trans
    ((Equiv.sigmaCongrRight fun u => Finite.equivFinOfCardEq (fiber_card T u)).trans
      (Equiv.sigmaEquivProd _ _))

theorem split_fst (T : Tail s k N) [Finite s.Ω] (x : s.Ω) : (split T x).1 = T.κu x := rfl

/-- **`|Ω| = #marks · k`.** -/
theorem card_split (T : Tail s k N) [Finite s.Ω] : Nat.card s.Ω = Nat.card (Used T) * k := by
  rw [Nat.card_congr (split T), Nat.card_prod, Nat.card_fin]

theorem k_pos (T : Tail s k N) (x : s.Ω) : 0 < k := by
  have : Finite s.Ω := tail_finite T
  have : Nonempty {z // T.κu z = T.κu x} := ⟨⟨x, rfl⟩⟩
  exact (fiber_card T (T.κu x)) ▸ Nat.card_pos

/-- The marks used from replay `N` on are the marks in use. -/
def usedEquiv (T : Tail s k N) : usedFrom s N ≃ Used T :=
  Equiv.subtypeEquivRight fun l =>
    ⟨fun ⟨x, t, ht, hr⟩ => ⟨x, ((T.reg t ht x l).1 hr).symm⟩,
      fun ⟨x, h⟩ => ⟨x, N, le_rfl, (T.reg N le_rfl x l).2 h.symm⟩⟩

/-- **Same number of possibilities, identical eventual behaviour.** -/
theorem evEquiv_of_card {s' : System} {N' : ℕ} (T : Tail s k N) (T' : Tail s' k N') (x : s.Ω)
    (hc : Nat.card s.Ω = Nat.card s'.Ω) : EvEquiv s s' := by
  have := tail_finite T
  have := tail_finite T'
  have := used_finite T
  have := used_finite T'
  have hU : Nat.card (Used T) = Nat.card (Used T') := by
    have h1 := card_split T
    have h2 := card_split T'
    exact Nat.eq_of_mul_eq_mul_right (k_pos T x) (h1.symm.trans (hc.trans h2))
  let eU : Used T ≃ Used T' := (Finite.equivFinOfCardEq hU).trans (Finite.equivFin (Used T')).symm
  let eΩ : s.Ω ≃ s'.Ω := (split T).trans ((Equiv.prodCongr eU (Equiv.refl _)).trans (split T').symm)
  have hκ : ∀ y, T'.κu (eΩ y) = eU (T.κu y) := fun y => by
    rw [← split_fst T', ← split_fst T]
    simp [eΩ]
  refine ⟨N, N', ⟨eΩ, (usedEquiv T).trans (eU.trans (usedEquiv T').symm), fun y l t => ?_⟩⟩
  rw [T.reg (N + t) (by omega), T'.reg (N' + t) (by omega)]
  change l.1 = T.κ y ↔ (eU (usedEquiv T l)).1 = (T'.κu (eΩ y)).1
  rw [hκ]
  have key : usedEquiv T l = T.κu y ↔ l.1 = T.κ y :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [← key]
  constructor
  · intro h
    rw [h]
  · intro h
    exact eU.injective (Subtype.ext h)

/-- `m` marks, each carrying `k` possibilities. -/
abbrev starModel (m k : ℕ) : System where
  Ω := Fin m × Fin k
  Λ := Fin m
  reg z l _ := l = z.1

theorem starModel_PRk {m : ℕ} (h2 : 2 ≤ m * k) : PRk k (starModel m k) := by
  have hn : 1 < Nat.card (Fin m × Fin k) := by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]; omega
  obtain ⟨a, b, hab⟩ := (Finite.one_lt_card_iff_nontrivial.1 hn).exists_pair_ne
  refine ⟨⟨a, b, hab⟩, ⟨0, fun t _ l _ => ?_⟩,
    ⟨0, fun t _ => ⟨(Finset.univ : Finset (Fin m)).toList,
      fun _ _ _ => Finset.mem_toList.2 (Finset.mem_univ _)⟩⟩,
    ⟨0, fun t _ x l l' hl hl' => hl.trans hl'.symm⟩, ⟨0, fun t _ x => ⟨x.1, rfl⟩⟩,
    ⟨0, fun t _ _ _ h => h⟩⟩
  refine ⟨Finset.univ.map ⟨fun i => (l, i), fun i j h => (Prod.mk.inj h).2⟩, by simp,
    fun z => ⟨fun hz => Finset.mem_map.2 ⟨z.2, Finset.mem_univ _, ?_⟩, fun hz => ?_⟩⟩
  · exact Prod.ext hz rfl
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hz
    rfl

/-- **The eventual universes of `PRk k`: one for each multiple of `k` that is at least 2.** -/
theorem PRk_eventual_classes (k : ℕ) :
    (∀ s s', PRk k s → PRk k s' → (EvEquiv s s' ↔ Nat.card s.Ω = Nat.card s'.Ω)) ∧
    (∀ s, PRk k s → 2 ≤ Nat.card s.Ω ∧ k ∣ Nat.card s.Ω) ∧
    (∀ n, 2 ≤ n → k ∣ n → ∃ s, PRk k s ∧ Nat.card s.Ω = n) := by
  refine ⟨fun s s' h h' => ⟨fun ⟨N, N', ⟨e⟩⟩ => Nat.card_congr e.eΩ, fun hc => ?_⟩,
    fun s h => ?_, fun n hn hk => ?_⟩
  · obtain ⟨N, ⟨T⟩⟩ := tail_of_PRk h
    obtain ⟨N', ⟨T'⟩⟩ := tail_of_PRk h'
    obtain ⟨⟨a, -, -⟩, -⟩ := h
    exact evEquiv_of_card T T' a hc
  · obtain ⟨N, ⟨T⟩⟩ := tail_of_PRk h
    have := tail_finite T
    obtain ⟨⟨a, b, hab⟩, -⟩ := h
    refine ⟨Finite.one_lt_card_iff_nontrivial.2 ⟨⟨a, b, hab⟩⟩, ?_⟩
    rw [card_split T]
    exact Dvd.intro_left _ rfl
  · obtain ⟨m, rfl⟩ := hk
    refine ⟨starModel m k, starModel_PRk (by rw [mul_comm]; exact hn), ?_⟩
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm]

end ToE.MultiplicityClasses
