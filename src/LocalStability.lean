import Mathlib
import DistinctRows

/-!
# Economy is not derivable from persistence; local stability is equivalent to it (NA-F1, E7)

Protocol: rpnewby/GRA `docs/NA_F1_PROTOCOL_v5.md`, committed before this file.

Question 1. `economy_independent`: a settled system with two possibilities, distinct nonempty
rows {0} and {0, 1} on a finite supply with capacity, fails C and is not of least burden. So
least burden does not follow from the other clauses of E6 (`DistinctRows.Rows`); any derivation
of economy must add a new principle.

Question 2. E7 replaces global least burden by local stability: no single possibility can move
to another nonempty set of available marks, keeping all rows distinct, with fewer marks.

* `free_singleton`: with capacity, if one row is not a singleton, some available mark `a` is
  not the whole row of any other possibility.
* `localStable_C`: local stability gives C; `C_localStable`: C gives local stability.
* `localStable_iff_least`: under the row clauses and capacity, local stability is equivalent to
  least burden.
* `stable_iff_P`: **E7 holds exactly when the six hold.**

Scope. E7 is a stability principle and says nothing about why reality is stable in this sense;
that is a premise. Stability against deletion alone (removing marks from one row) is weaker: with
rows {a}, {b}, {a, b} and a fourth mark c available, no deletion keeps the rows distinct and
nonempty, yet C fails (the reviewer's example, not formalised here).

Corrections after independent review (19 December 2026). The no-go of Question 1 is relative to
E6 without economy: `ex` also fails R, which is not among those clauses, and even imposing R
separately leaves the disjoint rows {a}, {b, c} at three pairs where two suffice. The reviewer
also found a relaxation dynamics whose fixed points are exactly the E7 records: repeatedly replace
any non-singleton row by a free singleton (one exists by `free_singleton`); each step keeps the
row clauses and removes one non-singleton, so the record settles after finitely many steps. That
reads economy as the end-point of a relaxation, but the availability of free marks, the detection
of collisions and the progress of the dynamics would each need an independent justification
(not formalised here).
-/

namespace ToE.LocalStability

open ToE.SixConditions ToE.EconomicalRecord ToE.DistinctRows

variable {Ω Λ : Type}

open Classical in
/-- The row of `x`: the available marks it carries. -/
noncomputable def row (r : Ω → Λ → Prop) (A : Finset Λ) (x : Ω) : Finset Λ :=
  A.filter fun l => r x l

theorem mem_row {r : Ω → Λ → Prop} {A : Finset Λ} (h : ∀ x l, r x l → l ∈ A) {x : Ω} {l : Λ} :
    l ∈ row r A x ↔ r x l := by
  classical
  unfold row
  rw [Finset.mem_filter]
  exact ⟨fun h' => h'.2, fun h' => ⟨h x l h', h'⟩⟩

/-- Local stability: no single possibility can re-register more cheaply. -/
def LocalStable (r : Ω → Λ → Prop) (A : Finset Λ) : Prop :=
  ∀ x (S : Finset Λ), S ⊆ A → S.Nonempty → (∀ y, y ≠ x → row r A y ≠ S) →
    (row r A x).card ≤ S.card

theorem free_singleton {r : Ω → Λ → Prop} {A : Finset Λ} (h : RowsOK r A)
    (hcap : Nat.card Ω ≤ A.card) (x : Ω) :
    ∃ a ∈ A, ∀ y, y ≠ x → row r A y ≠ {a} := by
  classical
  by_contra hne
  push_neg at hne
  have := finite_of_rows h
  haveI := Fintype.ofFinite Ω
  choose f hf using fun a : A => hne a.1 a.2
  have hinj : Function.Injective f := by
    intro a b hab
    have ha := (hf a).2
    have hb := (hf b).2
    rw [hab] at ha
    rw [ha] at hb
    exact Subtype.ext (Finset.singleton_injective hb)
  have hx : x ∉ Set.range f := by
    rintro ⟨a, ha⟩
    exact (hf a).1 ha
  have hlt := Fintype.card_lt_of_injective_of_notMem f hinj hx
  rw [Fintype.card_coe, ← Nat.card_eq_fintype_card] at hlt
  omega

theorem localStable_C {r : Ω → Λ → Prop} {A : Finset Λ} (h : RowsOK r A)
    (hcap : Nat.card Ω ≤ A.card) (hs : LocalStable r A) :
    ∀ x l m, r x l → r x m → l = m := by
  classical
  intro x l m hl hm
  by_contra hlm
  obtain ⟨a, haA, hfree⟩ := free_singleton h hcap x
  have hle := hs x {a} (Finset.singleton_subset_iff.2 haA) (Finset.singleton_nonempty a) hfree
  have htwo : 2 ≤ (row r A x).card := by
    have hsub : ({l, m} : Finset Λ) ⊆ row r A x := by
      intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact (mem_row h.1).2 hl
      · rw [Finset.mem_singleton.1 hk]; exact (mem_row h.1).2 hm
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hlm] at this
    exact this
  rw [Finset.card_singleton] at hle
  omega

theorem C_localStable {r : Ω → Λ → Prop} {A : Finset Λ} (h : RowsOK r A)
    (hC : ∀ x l m, r x l → r x m → l = m) : LocalStable r A := by
  intro x S _ hS _
  refine le_trans (Finset.card_le_one.2 fun a ha b hb => ?_) (Finset.card_pos.2 hS)
  exact hC x a b ((mem_row h.1).1 ha) ((mem_row h.1).1 hb)

theorem C_least {r : Ω → Λ → Prop} {A : Finset Λ} (h : RowsOK r A)
    (hC : ∀ x l m, r x l → r x m → l = m) : LeastRows r A := by
  have := finite_of_rows h
  intro r' hr'
  refine le_trans ?_ (card_le_burden (mem_toList hr'.1) hr'.2.1)
  haveI := finite_pairs (r := r) (mem_toList h.1)
  refine Nat.card_le_card_of_injective (fun p : {p : Ω × Λ // r p.1 p.2} => p.1.1)
    fun p q hpq => ?_
  obtain ⟨⟨x, l⟩, hl⟩ := p
  obtain ⟨⟨y, m⟩, hm⟩ := q
  simp only at hpq hl hm
  subst hpq
  have := hC x l m hl hm
  subst this
  rfl

theorem localStable_iff_least {r : Ω → Λ → Prop} {A : Finset Λ} (h : RowsOK r A)
    (hcap : Nat.card Ω ≤ A.card) : LocalStable r A ↔ LeastRows r A :=
  ⟨fun hs => C_least h (localStable_C h hcap hs),
    fun hl => C_localStable h (rows_C h hcap hl)⟩

/-- E7: E6 with local stability in place of least burden. -/
def Stable (s : System) : Prop :=
  CondO s ∧ ∃ (N : ℕ) (A : Finset s.Λ),
    (∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ s.reg x l N) ∧
      RowsOK (fun x l => s.reg x l N) A ∧ Nat.card s.Ω ≤ A.card ∧
        LocalStable (fun x l => s.reg x l N) A

/-- **E7 holds exactly when the six hold.** -/
theorem stable_iff_P (s : System) : Stable s ↔ P s := by
  rw [← distinctRows_iff_P]
  constructor
  · rintro ⟨hO, N, A, hst, hrows, hcap, hs⟩
    exact ⟨hO, N, A, hst, hrows, hcap, (localStable_iff_least hrows hcap).1 hs⟩
  · rintro ⟨hO, N, A, hst, hrows, hcap, hl⟩
    exact ⟨hO, N, A, hst, hrows, hcap, (localStable_iff_least hrows hcap).2 hl⟩

/-! ## Question 1: economy is independent of the other clauses -/

/-- Two possibilities with rows {0} and {0, 1}, constant in time. -/
abbrev ex : System where
  Ω := Fin 2
  Λ := Fin 2
  reg x l _ := (x = 0 ∧ l = 0) ∨ x = 1

theorem ex_rows : RowsOK (fun (x : ex.Ω) (l : ex.Λ) => ex.reg x l 0) Finset.univ := by
  refine ⟨fun _ _ _ => Finset.mem_univ _, fun x => ⟨0, ?_⟩, fun x y hxy => ?_⟩
  · show (x = 0 ∧ (0 : Fin 2) = 0) ∨ x = 1
    fin_cases x <;> simp
  · have h1 := hxy 1
    change ((x = 0 ∧ (1 : Fin 2) = 0) ∨ x = 1) ↔ ((y = 0 ∧ (1 : Fin 2) = 0) ∨ y = 1) at h1
    fin_cases x <;> fin_cases y <;> simp_all

theorem ex_not_C : ∀ t, ¬ CAt ex t := by
  intro t hC
  have := hC 1 0 1 (Or.inr rfl) (Or.inr rfl)
  exact absurd this (by decide)

/-- **Economy does not follow from the other clauses of E6.** -/
theorem economy_independent :
    CondO ex ∧ ∃ (N : ℕ) (A : Finset ex.Λ),
      (∀ t, N ≤ t → ∀ x l, ex.reg x l t ↔ ex.reg x l N) ∧
        RowsOK (fun x l => ex.reg x l N) A ∧ Nat.card ex.Ω ≤ A.card ∧
          ¬ LeastRows (fun x l => ex.reg x l N) A := by
  refine ⟨⟨0, 1, by decide⟩, 0, Finset.univ, fun _ _ _ _ => Iff.rfl, ex_rows, ?_, fun hl => ?_⟩
  · show Nat.card (Fin 2) ≤ (Finset.univ : Finset (Fin 2)).card
    simp
  · have hP : P ex := (distinctRows_iff_P ex).1
      ⟨⟨0, 1, by decide⟩, 0, Finset.univ, fun _ _ _ _ => Iff.rfl, ex_rows, by simp, hl⟩
    obtain ⟨M, hM⟩ := hP.2.2.2.1
    exact ex_not_C M (hM M le_rfl)

end ToE.LocalStability
