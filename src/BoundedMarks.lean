import RulesetModelUniverse

/-!
# A bounded alternative to A (G03, GCPU-02)

GCPU-02 asks for further alternatives to the six. `ConditionMultiplicity` replaced C and R by
multiplicity versions. This module replaces A ("finitely many marks are registered") by "at most
`k` marks are registered" (`AkAt`, `PAk`).

* `ak_imp_a`: at most `k` marks implies finitely many.
* `card_le_of_P`: in a model of the six whose registered marks eventually fit in `k`, there are
  at most `k` possibilities.
* `PAk_iff`: a system satisfies the six with A replaced by the bound exactly when it satisfies the
  six and has at most `k` possibilities.
* `PAk_universes`: its universes correspond to the numbers `n` with `2 ≤ n ≤ k`; for `k < 2`
  there are none (`PAk_empty`).

Classification for G03: exact characterisation. The bound on marks becomes a bound on
possibilities, and the alternative ruleset keeps exactly the universes of the six with at most
`k` possibilities, so for every `k` it has finitely many universes (`k - 1` of them for `k ≥ 2`).
-/

namespace ToE.BoundedMarks

open ToE.SixConditions ToE.ConditionLattice ToE.RulesetModelUniverse

/-- At most `k` marks registered. -/
def AkAt (k : ℕ) (s : System) (t : ℕ) : Prop :=
  ∃ L : Finset s.Λ, L.card ≤ k ∧ ∀ x l, s.reg x l t → l ∈ L

/-- The six with A replaced by `AkAt k`. -/
def PAk (k : ℕ) (s : System) : Prop :=
  CondO s ∧ Eventually (RAt s) ∧ Eventually (AkAt k s) ∧ Eventually (CAt s) ∧
    Eventually (FAt s) ∧ Eventually (SAt s)

/-- **At most `k` marks is finitely many.** -/
theorem ak_imp_a {k : ℕ} {s : System} {t : ℕ} (h : AkAt k s t) : AAt s t := by
  obtain ⟨L, -, hL⟩ := h
  exact ⟨L.toList, fun x l hr => Finset.mem_toList.2 (hL x l hr)⟩

/-- **Marks bounded by `k` bound the possibilities by `k`, in a model of the six.** -/
theorem card_le_of_P {k : ℕ} {s : System} (hP : P s) (hA : Eventually (AkAt k s)) :
    Finite s.Ω ∧ Nat.card s.Ω ≤ k := by
  obtain ⟨N, κ, hreg, hinj, ⟨L, hL⟩, -⟩ := (P_iff_Q s).1 hP
  obtain ⟨M, hM⟩ := hA
  obtain ⟨B, hB, hBin⟩ := hM (N + M) (by omega)
  have hfin : Finite s.Ω := by
    have : Finite {l // l ∈ L} := (List.finite_toSet L).to_subtype
    exact Finite.of_injective (fun x => (⟨κ x, hL x⟩ : {l // l ∈ L}))
      fun x y h => hinj x y (congrArg Subtype.val h)
  refine ⟨hfin, ?_⟩
  have hmem : ∀ x, κ x ∈ B := fun x => hBin x (κ x) ((hreg (N + M) (by omega) x (κ x)).2 rfl)
  calc Nat.card s.Ω ≤ Nat.card B :=
        Nat.card_le_card_of_injective (fun x => (⟨κ x, hmem x⟩ : B))
          fun x y h => hinj x y (congrArg Subtype.val h)
    _ = B.card := Nat.card_eq_finsetCard B
    _ ≤ k := hB

/-- **The bounded alternative is the six with at most `k` possibilities.** -/
theorem PAk_iff (k : ℕ) (s : System) : PAk k s ↔ P s ∧ Nat.card s.Ω ≤ k := by
  constructor
  · intro h
    obtain ⟨hO, hR, ⟨M, hA⟩, hC, hF, hS⟩ := h
    have hP : P s := ⟨hO, hR, ⟨M, fun t ht => ak_imp_a (hA t ht)⟩, hC, hF, hS⟩
    exact ⟨hP, (card_le_of_P hP ⟨M, hA⟩).2⟩
  · rintro ⟨hP, hk⟩
    classical
    obtain ⟨N, κ, hreg, hinj, ⟨L, hL⟩, -⟩ := (P_iff_Q s).1 hP
    have : Finite {l // l ∈ L} := (List.finite_toSet L).to_subtype
    have : Finite s.Ω := Finite.of_injective (fun x => (⟨κ x, hL x⟩ : {l // l ∈ L}))
      fun x y h => hinj x y (congrArg Subtype.val h)
    have := Fintype.ofFinite s.Ω
    obtain ⟨hO, hR, -, hC, hF, hS⟩ := hP
    refine ⟨hO, hR, ⟨N, fun t ht => ⟨Finset.univ.image κ, ?_, fun x l hr => ?_⟩⟩, hC, hF, hS⟩
    · calc (Finset.univ.image κ).card ≤ Finset.univ.card := Finset.card_image_le
        _ = Nat.card s.Ω := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
        _ ≤ k := hk
    · rw [(hreg t ht x l).1 hr]
      exact Finset.mem_image_of_mem κ (Finset.mem_univ x)

/-- **The universes of the bounded alternative: one for each `n` with `2 ≤ n ≤ k`.** -/
theorem PAk_universes (k : ℕ) :
    Nonempty (Universe (PAk k) ≃ {n : ℕ | 2 ≤ n ∧ n ≤ k}) := by
  obtain ⟨h1, h2, h3⟩ := six_eventual_classes
  refine universes_by_card (fun s s' h h' => h1 s s' ((PAk_iff k s).1 h).1 ((PAk_iff k s').1 h').1)
    (fun s h => ⟨h2 s ((PAk_iff k s).1 h).1, ((PAk_iff k s).1 h).2⟩) fun n hn => ?_
  obtain ⟨s, hs, hc⟩ := h3 n hn.1
  exact ⟨s, (PAk_iff k s).2 ⟨hs, hc ▸ hn.2⟩, hc⟩

/-- **Below two marks there is no universe.** -/
theorem PAk_empty {k : ℕ} (hk : k < 2) : IsEmpty (Universe (PAk k)) := by
  obtain ⟨e⟩ := PAk_universes k
  exact ⟨fun u => by
    have h : 2 ≤ (e u).1 ∧ (e u).1 ≤ k := (e u).2
    omega⟩

end ToE.BoundedMarks
