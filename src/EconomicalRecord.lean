import Mathlib
import FaithfulReadback

/-!
# The economical readable record gives exactly the six (NA-F1, E5)

Protocol: rpnewby/GRA `docs/NA_F1_PROTOCOL_v3.md`, committed before this file.

`FaithfulReadback` showed that a readable record (E1) forces O and, from some replay on, R, A,
F and S, but not C. Here E1 is strengthened by a variational clause stated without C: from the
same replay on, the record's burden (the number of registered pairs of a possibility and a mark)
is least among all total records on the same possibilities, using the same marks, that some
reader reads back without error.

* `finite_of_clauses`: E1 already makes the possibilities finite.
* `economical_C`: E5 gives C from that replay on.
* `economical_iff_P`: **E5 holds exactly when the six hold.**

Scope (corrected after independent review, 19 December 2026). For a record satisfying
`Clauses D L` at a replay, `Least` with that `L` is equivalent to C at that replay: a total record
has at least one pair per possibility, with equality exactly when it is single-valued. F alone is
not enough for that equivalence (with too few marks no readable alternative exists and `Least`
is vacuous). There is no circular inference, but C is exactly the marginal content of the
economy clause. So the result is conditional: assuming E5, the six follow, and conversely. It
does not show independently that existence requires the six.
-/

namespace ToE.EconomicalRecord

open ToE.SixConditions ToE.FaithfulReadback

variable {Ω Λ : Type}

/-- The burden of a record: the number of registered pairs. -/
noncomputable def burden (r : Ω → Λ → Prop) : ℕ := Nat.card {p : Ω × Λ // r p.1 p.2}

/-- Least burden among total, readable records using marks from `L`. -/
def Least (r : Ω → Λ → Prop) (L : List Λ) : Prop :=
  ∀ r' : Ω → Λ → Prop, (∀ x, ∃ l, r' x l) → (∃ D' : Λ → Ω, ∀ x l, r' x l → D' l = x) →
    (∀ x l, r' x l → l ∈ L) → burden r ≤ burden r'

/-- The readable-record clauses of `Readback` at one replay. -/
def Clauses (s : System) (D : s.Λ → s.Ω) (L : List s.Λ) (t : ℕ) : Prop :=
  (∀ x, ∃ l, s.reg x l t) ∧ (∀ x l, s.reg x l t → D l = x) ∧ (∀ x l, s.reg x l t → l ∈ L)

/-- E5: a readable record whose burden is least among readable records. -/
def Economical (s : System) : Prop :=
  CondO s ∧ ∃ (N : ℕ) (D : s.Λ → s.Ω) (L : List s.Λ),
    (∀ t, N ≤ t → (∀ x l, s.reg x l t ↔ s.reg x l N) ∧ Clauses s D L t) ∧
      Least (fun x l => s.reg x l N) L

theorem finite_of_clauses (s : System) {D : s.Λ → s.Ω} {L : List s.Λ} {t : ℕ}
    (h : Clauses s D L t) : Finite s.Ω := by
  haveI : Finite {l // l ∈ L} := (List.finite_toSet L).to_subtype
  refine Finite.of_surjective (fun i : {l // l ∈ L} => D i.1) fun x => ?_
  obtain ⟨l, hl⟩ := h.1 x
  exact ⟨⟨l, h.2.2 x l hl⟩, h.2.1 x l hl⟩

theorem finite_pairs [Finite Ω] {r : Ω → Λ → Prop} {L : List Λ} (hL : ∀ x l, r x l → l ∈ L) :
    Finite {p : Ω × Λ // r p.1 p.2} := by
  haveI : Finite {l // l ∈ L} := (List.finite_toSet L).to_subtype
  refine Finite.of_injective (fun p : {p : Ω × Λ // r p.1 p.2} =>
    ((p.1.1, ⟨p.1.2, hL _ _ p.2⟩) : Ω × {l // l ∈ L})) fun p q h => ?_
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Subtype.ext (Prod.ext h.1 h.2)

/-- A total record has at least one pair per possibility. -/
theorem card_le_burden [Finite Ω] {r : Ω → Λ → Prop} {L : List Λ} (hL : ∀ x l, r x l → l ∈ L)
    (hT : ∀ x, ∃ l, r x l) : Nat.card Ω ≤ burden r := by
  haveI := finite_pairs hL
  refine Nat.card_le_card_of_surjective (fun p : {p : Ω × Λ // r p.1 p.2} => p.1.1) fun x => ?_
  obtain ⟨l, hl⟩ := hT x
  exact ⟨⟨(x, l), hl⟩, rfl⟩

/-- A total record with burden at most one pair per possibility is single-valued. -/
theorem single_of_burden [Finite Ω] {r : Ω → Λ → Prop} {L : List Λ} (hL : ∀ x l, r x l → l ∈ L)
    (hT : ∀ x, ∃ l, r x l) (hb : burden r ≤ Nat.card Ω) :
    ∀ x l m, r x l → r x m → l = m := by
  haveI := finite_pairs hL
  have hs : Function.Surjective (fun p : {p : Ω × Λ // r p.1 p.2} => p.1.1) := fun x => by
    obtain ⟨l, hl⟩ := hT x
    exact ⟨⟨(x, l), hl⟩, rfl⟩
  have hbij := hs.bijective_of_nat_card_le hb
  intro x l m hl hm
  have := hbij.1 (a₁ := ⟨(x, l), hl⟩) (a₂ := ⟨(x, m), hm⟩) rfl
  simp only [Subtype.mk.injEq, Prod.mk.injEq] at this
  exact this.2

/-- **E5 gives C from the settling replay on.** -/
theorem economical_C (s : System) (h : Economical s) : Eventually (CAt s) := by
  classical
  obtain ⟨-, N, D, L, hr, hleast⟩ := h
  have hN := (hr N le_rfl).2
  haveI := finite_of_clauses s hN
  -- A section: one registered mark per possibility.
  choose sel hsel using hN.1
  have hcmp := hleast (fun y k => k = sel y) (fun y => ⟨sel y, rfl⟩)
    ⟨D, fun y k hk => hk ▸ hN.2.1 y (sel y) (hsel y)⟩
    (fun y k hk => hk ▸ hN.2.2 y (sel y) (hsel y))
  have hsec : burden (fun (y : s.Ω) (k : s.Λ) => k = sel y) ≤ Nat.card s.Ω := by
    unfold burden
    refine le_of_eq (Nat.card_congr ⟨fun p => p.1.1, fun y => ⟨(y, sel y), rfl⟩, ?_, ?_⟩)
    · rintro ⟨⟨y, k⟩, hk⟩
      simp only at hk
      subst hk
      rfl
    · intro y; rfl
  have hsingle := single_of_burden (r := fun x l => s.reg x l N) (L := L) hN.2.2 hN.1
    (hcmp.trans hsec)
  refine ⟨N, fun t ht x l m hl hm => ?_⟩
  exact hsingle x l m (((hr t ht).1 x l).1 hl) (((hr t ht).1 x m).1 hm)

/-- **E5 holds exactly when the six hold.** -/
theorem economical_iff_P (s : System) : Economical s ↔ P s := by
  constructor
  · intro h
    have hC := economical_C s h
    obtain ⟨hO, N, D, L, hr, -⟩ := h
    have hRb : Readback s := ⟨hO, N, D, L, fun t ht =>
      ⟨(hr t ht).1, (hr t ht).2.1, (hr t ht).2.2.1, (hr t ht).2.2.2⟩⟩
    obtain ⟨-, hR, hA, hF, hS⟩ := readback_five s hRb
    exact ⟨hO, hR, hA, hC, hF, hS⟩
  · intro hP
    obtain ⟨⟨hO, N₀, D, L, hr⟩, ⟨M, hC⟩⟩ := (Q_iff_readback_C s).1 (P_imp_Q s hP)
    set N := max N₀ M
    have hrN : ∀ t, N ≤ t → (∀ x l, s.reg x l t ↔ s.reg x l N) ∧ Clauses s D L t := by
      intro t ht
      refine ⟨fun x l => ?_, (hr t (le_trans (le_max_left _ _) ht)).2.1,
        (hr t (le_trans (le_max_left _ _) ht)).2.2.1, (hr t (le_trans (le_max_left _ _) ht)).2.2.2⟩
      rw [(hr t (le_trans (le_max_left _ _) ht)).1, (hr N (le_max_left _ _)).1]
    refine ⟨hO, N, D, L, hrN, ?_⟩
    have hN := (hrN N le_rfl).2
    haveI := finite_of_clauses s hN
    intro r' hT' ⟨D', hD'⟩ hL'
    refine le_trans ?_ (card_le_burden hL' hT')
    -- The record at N is single-valued and total, so it has exactly one pair per possibility.
    haveI := finite_pairs (r := fun x l => s.reg x l N) hN.2.2
    refine Nat.card_le_card_of_injective (fun p : {p : s.Ω × s.Λ // s.reg p.1 p.2 N} => p.1.1)
      fun p q hpq => ?_
    obtain ⟨⟨x, l⟩, hl⟩ := p
    obtain ⟨⟨y, m⟩, hm⟩ := q
    simp only at hpq hl hm
    subst hpq
    have := hC N (le_max_right _ _) x l m hl hm
    subst this
    rfl

end ToE.EconomicalRecord
