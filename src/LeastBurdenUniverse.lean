import Mathlib
import ConditionLattice
import Upsilon
import RecordBurden

/-!
# Does least burden select n = 5 among the six's universes? (NA-S1)

Protocol: rpnewby/GRA `docs/NA_S1_PROTOCOL.md`, committed before this file. The six's eventual classes
are labelled by the number of possibilities n ≥ 2 (`ConditionLattice.six_eventual_classes`), so a
functional that respects eventual equivalence is a function of n (`class_functional_of_card`).
The five functionals fixed in the protocol, using only native quantities:

* B1, eventual Υ: Υ is zero at any replay where R, C and F hold (`upsilon_zero_at_closure`), so every
  system with P has Υ = 0 from some replay on (`upsilon_eventually_zero`). Constant: no selection.
* B2, least closure record burden over separating, complete records on n possibilities: exactly n
  (`B2_eq`). Its unique minimiser is n = 2 (`B2_min_two`), and 5 is not a minimiser (`B2_not_five`).
* B3, B2 per possibility: 1 for every n (`B3_const`). Constant: no selection.
* B4, least cumulative Υ: `canon n` is in the class of n and has Υ = 0 at every replay
  (`canon_upsilon_zero`), and Υ is never negative, so the least is 0 for every n. Constant.
* B5, least record burden with a NULL possibility recorded empty and separation over all n + 1:
  exactly n (`B5_eq`); unique minimiser n = 2 (`B5_min_two`).

Structural result: record burden never increases when possibilities are dropped
(`burden_restrict_le`), and dropping preserves separation and completeness (`restrict_injective`,
`restrict_nonempty`). Any functional that is monotone in this sense has f 2 ≤ f 5, so 5 is never its
unique minimiser (`monotone_not_unique_five`).

Scope: these are the five functionals of the protocol and the monotone class. A functional that is
not monotone under dropping possibilities is not covered.
-/

namespace ToE.LeastBurdenUniverse

open ToE.SixConditions ToE.ConditionLattice ToE.BurdenFamily Classical

/-! ## Class functionals are functions of n -/

theorem class_functional_of_card {α : Type} (F : System → α)
    (hF : ∀ s s', P s → P s' → EvEquiv s s' → F s = F s') {s s' : System} (hs : P s)
    (hs' : P s') (h : Nat.card s.Ω = Nat.card s'.Ω) : F s = F s' :=
  hF s s' hs hs' ((six_eventual_classes.1 s s' hs hs').2 h)

/-! ## B1: eventual Υ -/

theorem upsilon_zero_at_closure (s : System) [Fintype s.Ω] (t : ℕ) (hR : RAt s t)
    (hC : CAt s t) (hF : FAt s t) : Upsilon.upsilonCount s t = 0 := by
  have hM : Upsilon.cardM s t = 0 := by
    simp only [Upsilon.cardM, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨l, m, hl, hm, hlm⟩
    exact hlm (hC x l m hl hm)
  have hX : Upsilon.cardX s t = 0 := by
    simp only [Upsilon.cardX, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ - ⟨hxy, l, hx, hy⟩
    exact hxy (hR x y l hx hy)
  have hE : Upsilon.cardE s t = 0 := by
    simp only [Upsilon.cardE, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ h
    obtain ⟨l, hl⟩ := hF x
    exact h l hl
  simp [Upsilon.upsilonCount, hM, hX, hE]

theorem upsilon_eventually_zero (s : System) [Fintype s.Ω] (h : P s) :
    ∃ N, ∀ t, N ≤ t → Upsilon.upsilonCount s t = 0 := by
  obtain ⟨-, ⟨NR, hR⟩, -, ⟨NC, hC⟩, ⟨NF, hF⟩, -⟩ := h
  refine ⟨max NR (max NC NF), fun t ht => upsilon_zero_at_closure s t (hR t ?_) (hC t ?_)
    (hF t ?_)⟩ <;> omega

/-! ## B2 and B3: least closure record burden -/

/-- A separating record of every one of `n` possibilities with burden `b`. -/
def Admissible (n b : ℕ) : Prop :=
  ∃ r : Fin n → Finset ℕ, Function.Injective r ∧ (∀ x, (r x).Nonempty) ∧
    RecordBurden.burden r = b

noncomputable def B2 (n : ℕ) : ℕ := sInf {b | Admissible n b}

theorem single_admissible (n : ℕ) : Admissible n n := by
  refine ⟨fun x => {x.val}, fun x y h => Fin.ext (Finset.singleton_injective h),
    fun x => Finset.singleton_nonempty _, ?_⟩
  simp [RecordBurden.burden]

theorem B2_eq (n : ℕ) : B2 n = n := by
  apply le_antisymm (Nat.sInf_le (single_admissible n))
  apply le_csInf ⟨n, single_admissible n⟩
  rintro b ⟨r, -, hF, rfl⟩
  simpa using RecordBurden.burden_ge r hF

theorem B2_min_two (n : ℕ) (hn : 2 < n) : B2 2 < B2 n := by
  rw [B2_eq, B2_eq]; exact hn

theorem B2_not_five : ¬ ∀ n, 2 ≤ n → n ≠ 5 → B2 5 < B2 n := fun h => by
  have := h 2 le_rfl (by decide)
  rw [B2_eq, B2_eq] at this
  omega

theorem B3_const (n : ℕ) (hn : 2 ≤ n) : (B2 n : ℚ) / n = 1 := by
  rw [B2_eq]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact div_self this

/-! ## B4: least cumulative Υ -/

theorem canon_upsilon_zero (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    Upsilon.upsilonCount (canon n) t = 0 := by
  have h := PBirth_canon n hn
  exact upsilon_zero_at_closure (canon n) t (h.2.1 t) (h.2.2.2.1 t) (fun x => ⟨x, rfl⟩)

theorem canon_in_class (n : ℕ) (hn : 2 ≤ n) : P (canon n) ∧ Nat.card (canon n).Ω = n :=
  ⟨PBirth_imp_P _ (PBirth_canon n hn), by simp⟩

/-! ## B5: NULL separation -/

/-- A record of `n` possibilities and NULL, NULL recorded empty, separating all `n + 1`. -/
def AdmissibleNull (n b : ℕ) : Prop :=
  ∃ r : Option (Fin n) → Finset ℕ, Function.Injective r ∧ r none = ∅ ∧
    RecordBurden.burden r = b

noncomputable def B5 (n : ℕ) : ℕ := sInf {b | AdmissibleNull n b}

theorem burden_option (r : Option (Fin n) → Finset ℕ) :
    RecordBurden.burden r = (r none).card + RecordBurden.burden (fun x : Fin n => r (some x)) := by
  simp [RecordBurden.burden, Fintype.sum_option]

theorem single_admissibleNull (n : ℕ) : AdmissibleNull n n := by
  refine ⟨fun o => o.elim ∅ fun x => {x.val}, ?_, rfl, ?_⟩
  · rintro (_ | x) (_ | y) h
    · rfl
    · exact absurd h.symm (Finset.singleton_ne_empty _)
    · exact absurd h (Finset.singleton_ne_empty _)
    · exact congrArg some (Fin.ext (Finset.singleton_injective h))
  · rw [burden_option]; simp [RecordBurden.burden]

theorem B5_eq (n : ℕ) : B5 n = n := by
  apply le_antisymm (Nat.sInf_le (single_admissibleNull n))
  apply le_csInf ⟨n, single_admissibleNull n⟩
  rintro b ⟨r, hinj, hnull, rfl⟩
  have hF : ∀ x : Fin n, (r (some x)).Nonempty := fun x =>
    Finset.nonempty_iff_ne_empty.2 fun h => Option.some_ne_none x (hinj (h.trans hnull.symm))
  rw [burden_option]
  have := RecordBurden.burden_ge (fun x : Fin n => r (some x)) hF
  simp at this
  omega

theorem B5_min_two (n : ℕ) (hn : 2 < n) : B5 2 < B5 n := by
  rw [B5_eq, B5_eq]; exact hn

/-! ## Structural: burden is monotone under dropping possibilities -/

section Restrict

variable {Ω Λ : Type}

theorem burden_restrict_le [Fintype Ω] (r : Ω → Finset Λ) (p : Ω → Prop) [DecidablePred p] :
    RecordBurden.burden (fun x : {x // p x} => r x) ≤ RecordBurden.burden r := by
  unfold RecordBurden.burden
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) (fun x => (r x).card)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem restrict_injective (r : Ω → Finset Λ) (h : Function.Injective r) (p : Ω → Prop) :
    Function.Injective (fun x : {x // p x} => r x) :=
  fun _ _ hxy => Subtype.ext (h hxy)

theorem restrict_nonempty (r : Ω → Finset Λ) (h : ∀ x, (r x).Nonempty) (p : Ω → Prop) :
    ∀ x : {x // p x}, (r x).Nonempty :=
  fun x => h x

end Restrict

theorem monotone_not_unique_five {α : Type} [LinearOrder α] (f : ℕ → α)
    (hf : ∀ n, 2 ≤ n → f n ≤ f (n + 1)) : ¬ ∀ n, 2 ≤ n → n ≠ 5 → f 5 < f n := fun h => by
  have h25 : f 2 ≤ f 5 :=
    (hf 2 le_rfl).trans ((hf 3 (by omega)).trans (hf 4 (by omega)))
  exact absurd (h 2 le_rfl (by decide)) (not_lt.2 h25)

theorem B2_monotone : ∀ n, 2 ≤ n → B2 n ≤ B2 (n + 1) := fun n _ => by
  rw [B2_eq, B2_eq]; omega

end ToE.LeastBurdenUniverse
