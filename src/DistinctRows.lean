import Mathlib
import EconomicalRecord

/-!
# Economy of distinct rows, without a reader, gives exactly the six (NA-F1, E6)

Protocol: rpnewby/GRA `docs/NA_F1_PROTOCOL_v4.md`, committed before this file. The variant was
proposed by the independent review of E5 (`EconomicalRecord`): drop the reader, so that economy
has to produce R as well as C.

E6: from some replay on the record is unchanged; there are at least two possibilities; every
possibility carries at least one mark, all from a finite set `A` of available marks; distinct
possibilities carry distinct sets of marks (rows); `A` has at least as many marks as there are
possibilities; and the number of registered pairs is least among all records with these
properties on the same possibilities and `A`.

* `finite_of_rows`: distinct rows inside a finite `A` make the possibilities finite.
* `rows_C`, `rows_R`: least burden gives single-valued rows, and distinct single-valued rows give
  R.
* `distinctRows_iff_P`: **E6 holds exactly when the six hold.**

Scope. Without the capacity clause the result fails: three possibilities on two marks have the
three distinct nonempty rows {a}, {b}, {a, b} as their least choice (four pairs), violating C and R
(stated by the reviewer; computed, not formalised here). So E6 trades the reader of E5 for a
capacity clause. Economy now produces both R and C, but distinct rows, totality, finiteness and
capacity are premises, and why reality minimises burden is not explained.

Corrections after independent review (19 December 2026). The finite common supply `A` is
essential: the protocol's wording ("each row finite") is weaker, and on natural possibilities the
rows {n} have capacity, distinct finite nonempty rows and least cardinal burden, yet fail A; with
`A` finite, row finiteness is automatic. Under `RowsOK` and capacity the marginal content of
`LeastRows` is exactly C; R then follows jointly with distinct rows (`rows_R`), which is weaker
than R (the rows {a}, {a, b} are distinct but share a mark). The reviewer found each clause of
E6 independent of the others by countermodels (not formalised here), and that one-row local
optimality is already equivalent to the global least burden used here.
-/

namespace ToE.DistinctRows

open ToE.SixConditions ToE.EconomicalRecord

variable {Ω Λ : Type}

/-- Records on the available marks `A`: every row nonempty, inside `A`, and rows distinct. -/
def RowsOK (r : Ω → Λ → Prop) (A : Finset Λ) : Prop :=
  (∀ x l, r x l → l ∈ A) ∧ (∀ x, ∃ l, r x l) ∧ (∀ x y, (∀ l, r x l ↔ r y l) → x = y)

/-- Least burden among such records. -/
def LeastRows (r : Ω → Λ → Prop) (A : Finset Λ) : Prop :=
  ∀ r' : Ω → Λ → Prop, RowsOK r' A → burden r ≤ burden r'

/-- E6. -/
def Rows (s : System) : Prop :=
  CondO s ∧ ∃ (N : ℕ) (A : Finset s.Λ),
    (∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ s.reg x l N) ∧
      RowsOK (fun x l => s.reg x l N) A ∧ Nat.card s.Ω ≤ A.card ∧
        LeastRows (fun x l => s.reg x l N) A

theorem finite_of_rows {r : Ω → Λ → Prop} {A : Finset Λ} (h : RowsOK r A) : Finite Ω := by
  refine Finite.of_injective (fun x => fun a : A => r x a.1) fun x y hxy => h.2.2 x y fun l => ?_
  constructor
  · intro hl
    exact cast (congrFun hxy ⟨l, h.1 x l hl⟩) hl
  · intro hl
    exact cast (congrFun hxy ⟨l, h.1 y l hl⟩).symm hl

theorem mem_toList {A : Finset Λ} {r : Ω → Λ → Prop} (h : ∀ x l, r x l → l ∈ A) :
    ∀ x l, r x l → l ∈ A.toList := fun x l hl => Finset.mem_toList.2 (h x l hl)

/-- With capacity, some record on `A` has one pair per possibility. -/
theorem exists_section {A : Finset Λ} [Finite Ω] (hcap : Nat.card Ω ≤ A.card) :
    ∃ r : Ω → Λ → Prop, RowsOK r A ∧ burden r ≤ Nat.card Ω := by
  classical
  haveI := Fintype.ofFinite Ω
  have hle : Fintype.card Ω ≤ Fintype.card A := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_coe]; exact hcap
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun x l => l = (e x).1, ⟨fun x l hl => hl ▸ (e x).2, fun x => ⟨_, rfl⟩,
    fun x y hxy => e.injective (Subtype.ext ((hxy _).1 rfl))⟩, ?_⟩
  unfold burden
  refine le_of_eq (Nat.card_congr ⟨fun p => p.1.1, fun x => ⟨(x, (e x).1), rfl⟩, ?_, ?_⟩)
  · rintro ⟨⟨x, l⟩, hl⟩
    simp only at hl
    subst hl
    rfl
  · intro x; rfl

theorem rows_C {r : Ω → Λ → Prop} {A : Finset Λ} (h : RowsOK r A) (hcap : Nat.card Ω ≤ A.card)
    (hl : LeastRows r A) : ∀ x l m, r x l → r x m → l = m := by
  have := finite_of_rows h
  obtain ⟨r', hr', hb⟩ := exists_section (Ω := Ω) hcap
  exact single_of_burden (mem_toList h.1) h.2.1 ((hl r' hr').trans hb)

theorem rows_R {r : Ω → Λ → Prop} {A : Finset Λ} (h : RowsOK r A)
    (hC : ∀ x l m, r x l → r x m → l = m) : ∀ x y l, r x l → r y l → x = y := by
  intro x y l hx hy
  refine h.2.2 x y fun m => ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [hC x m l hm hx]; exact hy
  · rw [hC y m l hm hy]; exact hx

/-- **E6 holds exactly when the six hold.** -/
theorem distinctRows_iff_P (s : System) : Rows s ↔ P s := by
  classical
  constructor
  · rintro ⟨hO, N, A, hst, hrows, hcap, hleast⟩
    have hC := rows_C hrows hcap hleast
    have hR := rows_R hrows hC
    refine ⟨hO, ⟨N, fun t ht x y l hx hy => hR x y l (((hst t ht) x l).1 hx)
      (((hst t ht) y l).1 hy)⟩, ⟨N, fun t ht => ⟨A.toList, fun x l hl =>
        Finset.mem_toList.2 (hrows.1 x l (((hst t ht) x l).1 hl))⟩⟩,
      ⟨N, fun t ht x l m hl hm => hC x l m (((hst t ht) x l).1 hl) (((hst t ht) x m).1 hm)⟩,
      ⟨N, fun t ht x => by obtain ⟨l, hl⟩ := hrows.2.1 x; exact ⟨l, ((hst t ht) x l).2 hl⟩⟩,
      ⟨N, fun t ht x l hl => ((hst (t + 1) (Nat.le_succ_of_le ht)) x l).2 (((hst t ht) x l).1 hl)⟩⟩
  · intro hP
    obtain ⟨N, κ, hg, hinj, ⟨L, hL⟩, hO⟩ := P_imp_Q s hP
    have hst : ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ s.reg x l N := fun t ht x l => by
      rw [hg t ht x l, hg N le_rfl x l]
    let A : Finset s.Λ := L.toFinset
    have hrows : RowsOK (fun x l => s.reg x l N) A := by
      refine ⟨fun x l hl => ?_, fun x => ⟨κ x, (hg N le_rfl x _).2 rfl⟩, fun x y hxy => ?_⟩
      · rw [(hg N le_rfl x l).1 hl]; exact List.mem_toFinset.2 (hL x)
      · exact hinj x y ((hg N le_rfl y (κ x)).1 ((hxy (κ x)).1 ((hg N le_rfl x _).2 rfl)))
    have := finite_of_rows hrows
    have hcap : Nat.card s.Ω ≤ A.card := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_le_card_of_injective (fun x => (⟨κ x, List.mem_toFinset.2 (hL x)⟩ : A))
        fun x y h => hinj x y (congrArg Subtype.val h)
    refine ⟨hP.1, N, A, hst, hrows,
      hcap, fun r' hr' => ?_⟩
    refine le_trans ?_ (card_le_burden (mem_toList hr'.1) hr'.2.1)
    haveI := finite_pairs (r := fun x l => s.reg x l N) (mem_toList hrows.1)
    refine Nat.card_le_card_of_injective (fun p : {p : s.Ω × s.Λ // s.reg p.1 p.2 N} => p.1.1)
      fun p q hpq => ?_
    obtain ⟨⟨x, l⟩, hl⟩ := p
    obtain ⟨⟨y, m⟩, hm⟩ := q
    simp only at hpq hl hm
    subst hpq
    have hl' := (hg N le_rfl x l).1 hl
    have hm' := (hg N le_rfl x m).1 hm
    subst hl' hm'
    rfl

end ToE.DistinctRows
