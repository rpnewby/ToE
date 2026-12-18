import Upsilon
import BoundedMarks

/-!
# The proportions-to-burden law: how O, A and F set a floor under Δ_X (RTP_GENERATOR_PROPORTIONS)

`BurdenNotDetermined` shows the burden is not a function of the six truth values. The owner's
claim is that all six generators contribute to the burden in different *proportions*. This file
states the law with the graded forms of the conditions already in the repository and proves it.

Graded inputs at one replay t, on a finite set of possibilities:
* O graded: `n = Fintype.card s.Ω`, the number of possibilities;
* A graded: `AkAt k s t` (`BoundedMarks`), at most `k` marks in use;
* F graded: `|Δ_E|` = `cardE s t`, the possibilities left unregistered, so `N = n - |Δ_E|`
  possibilities are registered (`card_registered`).

Results.
* `collision_floor` (the law): `N² ≤ k (|Δ_X| + N)`. Registering `N` possibilities with at most
  `k` marks forces at least `N²/k - N` ordered pairs of distinct possibilities to share a mark:
  distinction-preservation burden is forced by the ratio of registered possibilities to marks.
* `kappa_needs_marks`: zero Δ_E and zero Δ_X need `n ≤ k`; a burden-free κ needs at least as many
  marks as possibilities.
* `floor_attained`: the floor is exact. For every `k` and `q`, a registration of `k q`
  possibilities on `k` marks (each mark carrying `q`) has `|Δ_M| = |Δ_E| = 0` and
  `N² = k (|Δ_X| + N)`.

Reading for the generators. At one replay the burden triple is (|Δ_M|, |Δ_X|, |Δ_E|), the residuals
of C, R and F (`BurdenFamily`). The law adds the dependence on O and A: they do not appear in the
residuals' definitions, yet their grades bound Δ_X from below through Δ_E. S fixes the direction
along a history (`resE_shrinks`, `resM_grows`, `resX_grows`). So each of the six enters the burden,
with different roles: C, R, F as the residuals, O and A as the floor, S as the arrow.
Classification: derivation (exact inequality with attainment).
-/

namespace ToE.BurdenProportions

open ToE.SixConditions ToE.BurdenFamily ToE.Upsilon ToE.BoundedMarks Classical
open Finset

variable (s : System) [Fintype s.Ω]

/-- The possibilities registered at replay `t` (complement of Δ_E). -/
noncomputable def registered (t : ℕ) : Finset s.Ω := univ.filter fun x => ¬ resE s t x

theorem card_registered (t : ℕ) : (registered s t).card + cardE s t = Fintype.card s.Ω := by
  rw [registered, cardE, add_comm]
  exact card_filter_add_card_filter_not (s := univ) (fun x => resE s t x)

/-- A chosen mark for each registered possibility. -/
noncomputable def pick (t : ℕ) (x : s.Ω) : Option s.Λ :=
  if h : ∃ l, s.reg x l t then some (Classical.choose h) else none

theorem pick_reg {t : ℕ} {x : s.Ω} {l : s.Λ} (h : pick s t x = some l) : s.reg x l t := by
  unfold pick at h
  split_ifs at h with hx
  · cases h; exact Classical.choose_spec hx

theorem pick_some {t : ℕ} {x : s.Ω} (hx : x ∈ registered s t) : ∃ l, pick s t x = some l := by
  have : ∃ l, s.reg x l t := by
    simp only [registered, mem_filter, mem_univ, true_and, resE, not_forall, not_not] at hx
    exact hx
  exact ⟨_, dif_pos this⟩

/-- **The proportions-to-burden law.** With at most `k` marks in use, the `N` registered
possibilities carry at least `N²/k - N` ordered pairs of distinction-preservation burden. -/
theorem collision_floor {k t : ℕ} (hA : AkAt k s t) :
    (registered s t).card ^ 2 ≤ k * (cardX s t + (registered s t).card) := by
  obtain ⟨L, hLk, hL⟩ := hA
  set R := registered s t with hRdef
  set g := pick s t
  set L' : Finset (Option s.Λ) := L.image some
  have hmaps : ∀ x ∈ R, g x ∈ L' := by
    intro x hx
    obtain ⟨l, hl⟩ := pick_some s hx
    show pick s t x ∈ L'
    rw [hl]
    exact mem_image_of_mem _ (hL x l (pick_reg s hl))
  set D := (R ×ˢ R).filter fun p => g p.1 = g p.2
  set c : Option s.Λ → ℕ := fun b => (R.filter fun x => g x = b).card
  -- N is the sum of the fibre sizes, |D| the sum of their squares.
  have hN : R.card = ∑ b ∈ L', c b := card_eq_sum_card_fiberwise hmaps
  have hD : D.card = ∑ b ∈ L', c b ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : s.Ω × s.Ω => g p.1) (t := L')]
    · refine sum_congr rfl fun b _ => ?_
      rw [sq, ← card_product]
      congr 1
      ext ⟨x, y⟩
      simp only [D, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hb⟩
        exact ⟨⟨hx, hb⟩, hy, hxy ▸ hb⟩
      · rintro ⟨⟨hx, hb⟩, hy, hb'⟩
        exact ⟨⟨⟨hx, hy⟩, hb.trans hb'.symm⟩, hb⟩
    · intro p hp
      simp only [D, coe_filter, Set.mem_setOf_eq, mem_product] at hp
      exact hmaps p.1 hp.1.1
  -- Off the diagonal, D is distinction-preservation burden.
  have hDX : D.card ≤ cardX s t + R.card := by
    have hsub : D ⊆ (univ.filter fun p : s.Ω × s.Ω => resX s t p.1 p.2) ∪ R.image fun x => (x, x) := by
      rintro ⟨x, y⟩ hp
      simp only [D, mem_filter, mem_product] at hp
      obtain ⟨⟨hx, hy⟩, hxy⟩ := hp
      by_cases he : x = y
      · subst he; exact mem_union_right _ (mem_image_of_mem _ hx)
      · obtain ⟨l, hl⟩ := pick_some s hx
        refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, he, l, pick_reg s hl, ?_⟩)
        exact pick_reg s (show pick s t y = some l from hxy.symm.trans hl)
    calc D.card ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ cardX s t + R.card := by
        rw [cardX]; exact Nat.add_le_add_left card_image_le _
  have hL'k : L'.card ≤ k := card_image_le.trans hLk
  calc R.card ^ 2 = (∑ b ∈ L', c b) ^ 2 := by rw [hN]
    _ ≤ L'.card * ∑ b ∈ L', c b ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ k * D.card := by rw [hD]; exact Nat.mul_le_mul_right _ hL'k
    _ ≤ k * (cardX s t + R.card) := Nat.mul_le_mul_left _ hDX

/-- **A burden-free κ needs as many marks as possibilities.** -/
theorem kappa_needs_marks {k t : ℕ} (hA : AkAt k s t) (hE : cardE s t = 0) (hX : cardX s t = 0) :
    Fintype.card s.Ω ≤ k := by
  have hc := card_registered s t
  rw [hE, add_zero] at hc
  have h := collision_floor s hA
  rw [hX, zero_add, hc, sq] at h
  rcases Nat.eq_zero_or_pos (Fintype.card s.Ω) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · exact Nat.le_of_mul_le_mul_right h hpos

/-! ## The floor is exact -/

/-- `k` marks, each carrying `q` possibilities. -/
abbrev balanced (k q : ℕ) : System where
  Ω := Fin k × Fin q
  Λ := Fin k
  reg x l _ := x.1 = l

theorem balanced_A (k q t : ℕ) : AkAt k (balanced k q) t :=
  ⟨(univ : Finset (Fin k)), by simp, fun _ _ _ => mem_univ _⟩

theorem balanced_E (k q t : ℕ) : cardE (balanced k q) t = 0 := by
  simp only [cardE, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies]
  exact fun x h => h x.1 rfl

theorem balanced_M (k q t : ℕ) : cardM (balanced k q) t = 0 := by
  simp only [cardM, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies]
  rintro x ⟨l, m, hl, hm, hne⟩
  exact hne (hl.symm.trans hm)

theorem balanced_registered (k q t : ℕ) : (registered (balanced k q) t).card = k * q := by
  have := card_registered (balanced k q) t
  rw [balanced_E, add_zero] at this
  rw [this]
  show Fintype.card (Fin k × Fin q) = k * q
  simp

theorem balanced_X (k q t : ℕ) : cardX (balanced k q) t + k * q = k * (q * q) := by
  let S : Finset ((balanced k q).Ω × (balanced k q).Ω) := univ.filter fun p => p.1.1 = p.2.1
  have hS : S.card = k * (q * q) := by
    have : S = (univ : Finset (Fin k × Fin q × Fin q)).image
        (fun z => ((z.1, z.2.1), (z.1, z.2.2))) := by
      ext ⟨⟨i, a⟩, ⟨j, b⟩⟩
      simp only [S, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, Prod.exists]
      constructor
      · rintro rfl; exact ⟨i, a, b, ⟨rfl, rfl⟩, rfl, rfl⟩
      · rintro ⟨i', a', b', ⟨rfl, rfl⟩, rfl, rfl⟩; rfl
    rw [this, card_image_of_injective]
    · simp
    · rintro ⟨i, a, b⟩ ⟨i', a', b'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ := h
      rfl
  have hsplit : S = (univ.filter fun p : (balanced k q).Ω × (balanced k q).Ω =>
      resX (balanced k q) t p.1 p.2) ∪ (univ : Finset (balanced k q).Ω).image fun x => (x, x) := by
    ext ⟨x, y⟩
    rw [mem_union, mem_filter, mem_filter, mem_image]
    simp only [mem_univ, true_and, resX]
    constructor
    · intro h
      by_cases he : x = y
      · exact Or.inr ⟨x, by rw [he]⟩
      · exact Or.inl ⟨he, x.1, rfl, h.symm⟩
    · rintro (⟨-, l, hx, hy⟩ | ⟨z, hz⟩)
      · exact (show x.1 = l from hx).trans (show y.1 = l from hy).symm
      · rw [Prod.mk.injEq] at hz; rw [← hz.1, ← hz.2]
  have hdisj : Disjoint (univ.filter fun p : (balanced k q).Ω × (balanced k q).Ω =>
      resX (balanced k q) t p.1 p.2) ((univ : Finset (balanced k q).Ω).image fun x => (x, x)) := by
    rw [disjoint_left]
    rintro ⟨x, y⟩ hp hd
    obtain ⟨z, -, hz⟩ := mem_image.1 hd
    rw [Prod.mk.injEq] at hz
    exact (mem_filter.1 hp).2.1 (hz.1.symm.trans hz.2)
  have hdiag : ((univ : Finset (balanced k q).Ω).image fun x => (x, x)).card = k * q := by
    rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    simp
  rw [← hS, hsplit, card_union_of_disjoint hdisj, hdiag]
  rfl

/-- **The floor is attained**: `k q` possibilities balanced over `k` marks meet it with equality,
with no multiplicity or external-discrimination burden. -/
theorem floor_attained (k q t : ℕ) :
    AkAt k (balanced k q) t ∧ cardM (balanced k q) t = 0 ∧ cardE (balanced k q) t = 0 ∧
      (registered (balanced k q) t).card ^ 2 =
        k * (cardX (balanced k q) t + (registered (balanced k q) t).card) := by
  refine ⟨balanced_A k q t, balanced_M k q t, balanced_E k q t, ?_⟩
  rw [balanced_registered, balanced_X]
  ring

end ToE.BurdenProportions
