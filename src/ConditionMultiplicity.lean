import Mathlib
import SixConditions

/-!
# Multiplicity alternatives to C and R, classified (G03, GCPU-04, -05, -07)

`GeneratorExtensions` gives two alternative selections: C replaced by "exactly two marks per
possibility" and R by "every used mark carried by exactly two possibilities", each nonempty and
disjoint from the models of the six. GCPU-05 asks for the classes of the alternatives and
GCPU-07 for equivalences with them. This file treats every multiplicity `k` at once.

* `CkAt k`, `RkAt k`: exactly `k` marks per possibility; every used mark carried by exactly `k`
  possibilities. `PCk k`, `PRk k`: the six with C, resp. R, replaced.
* `c1_iff`, `r1_iff`: multiplicity one is the original condition (`CkAt 1` is C together with F;
  `RkAt 1` is R), so `PC1_iff_P`, `PR1_iff_P`: the `k = 1` selections are exactly `P`.
* `ck_unique`, `rk_unique`, `PCk_disjoint`, `PRk_disjoint`: different multiplicities never hold
  together, so the selections for different `k` are pairwise disjoint.
* `PCk_model`, `PRk_model`: every `k ≥ 1` has a model.
* `ck_card`, `rk_card`: on finitely many possibilities, `R` with `k` marks each uses exactly
  `k · |Ω|` marks, and `C`, `F` with `k` possibilities per used mark give `|Ω| = k · #marks`.

Classification for G03: exact characterisation of these two families of alternatives. Each is
a chain of pairwise disjoint nonempty classes indexed by `k ≥ 1`, with `k = 1` the six themselves
and no other member equivalent to them; the multiplicity is read off by counting.
-/

namespace ToE.ConditionMultiplicity

open ToE.SixConditions

/-- Exactly `k` marks per possibility. -/
def CkAt (k : ℕ) (s : System) (t : ℕ) : Prop :=
  ∀ x, ∃ L : Finset s.Λ, L.card = k ∧ ∀ l, s.reg x l t ↔ l ∈ L

/-- Every used mark carried by exactly `k` possibilities. -/
def RkAt (k : ℕ) (s : System) (t : ℕ) : Prop :=
  ∀ l, (∃ x, s.reg x l t) → ∃ X : Finset s.Ω, X.card = k ∧ ∀ z, s.reg z l t ↔ z ∈ X

/-- The six with C replaced by `CkAt k`. -/
def PCk (k : ℕ) (s : System) : Prop :=
  CondO s ∧ Eventually (RAt s) ∧ Eventually (AAt s) ∧ Eventually (CkAt k s) ∧
    Eventually (FAt s) ∧ Eventually (SAt s)

/-- The six with R replaced by `RkAt k`. -/
def PRk (k : ℕ) (s : System) : Prop :=
  CondO s ∧ Eventually (RkAt k s) ∧ Eventually (AAt s) ∧ Eventually (CAt s) ∧
    Eventually (FAt s) ∧ Eventually (SAt s)

/-- **One mark per possibility is C together with F.** -/
theorem c1_iff (s : System) (t : ℕ) : CkAt 1 s t ↔ CAt s t ∧ FAt s t := by
  constructor
  · intro h
    refine ⟨fun x l m hl hm => ?_, fun x => ?_⟩
    · obtain ⟨L, hL, hx⟩ := h x
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hL
      rw [Finset.mem_singleton.1 ((hx l).1 hl), Finset.mem_singleton.1 ((hx m).1 hm)]
    · obtain ⟨L, hL, hx⟩ := h x
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hL
      exact ⟨a, (hx a).2 (Finset.mem_singleton_self a)⟩
  · rintro ⟨hC, hF⟩ x
    obtain ⟨a, ha⟩ := hF x
    refine ⟨{a}, Finset.card_singleton a, fun l => ⟨fun hl => Finset.mem_singleton.2
      (hC x l a hl ha), fun hl => ?_⟩⟩
    rw [Finset.mem_singleton.1 hl]
    exact ha

/-- **One possibility per used mark is R.** -/
theorem r1_iff (s : System) (t : ℕ) : RkAt 1 s t ↔ RAt s t := by
  constructor
  · intro h x y l hx hy
    obtain ⟨X, hX, hz⟩ := h l ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hX
    rw [Finset.mem_singleton.1 ((hz x).1 hx), Finset.mem_singleton.1 ((hz y).1 hy)]
  · rintro hR l ⟨x, hx⟩
    exact ⟨{x}, Finset.card_singleton x, fun z => ⟨fun hz => Finset.mem_singleton.2
      (hR z x l hz hx), fun hz => by rw [Finset.mem_singleton.1 hz]; exact hx⟩⟩

theorem ck_unique {s : System} {t k k' : ℕ} (x : s.Ω) (h : CkAt k s t) (h' : CkAt k' s t) :
    k = k' := by
  obtain ⟨L, hL, hx⟩ := h x
  obtain ⟨L', hL', hx'⟩ := h' x
  have : L = L' := Finset.ext fun l => (hx l).symm.trans (hx' l)
  rw [← hL, ← hL', this]

theorem rk_unique {s : System} {t k k' : ℕ} {l : s.Λ} (hl : ∃ x, s.reg x l t)
    (h : RkAt k s t) (h' : RkAt k' s t) : k = k' := by
  obtain ⟨X, hX, hz⟩ := h l hl
  obtain ⟨X', hX', hz'⟩ := h' l hl
  have : X = X' := Finset.ext fun z => (hz z).symm.trans (hz' z)
  rw [← hX, ← hX', this]

/-- **Different multiplicities give disjoint selections (C).** -/
theorem PCk_disjoint {k k' : ℕ} (hk : k ≠ k') (s : System) : PCk k s → ¬ PCk k' s := by
  rintro ⟨⟨a, -, -⟩, -, -, ⟨N, h⟩, -, -⟩ ⟨-, -, -, ⟨N', h'⟩, -, -⟩
  exact hk (ck_unique a (h (N + N') (by omega)) (h' (N + N') (by omega)))

/-- **Different multiplicities give disjoint selections (R).** -/
theorem PRk_disjoint {k k' : ℕ} (hk : k ≠ k') (s : System) : PRk k s → ¬ PRk k' s := by
  rintro ⟨⟨a, -, -⟩, ⟨N, h⟩, -, -, ⟨K, hF⟩, -⟩ ⟨-, ⟨N', h'⟩, -, -, -, -⟩
  obtain ⟨l, hl⟩ := hF (N + N' + K) (by omega) a
  exact hk (rk_unique ⟨a, hl⟩ (h (N + N' + K) (by omega)) (h' (N + N' + K) (by omega)))

/-- **Multiplicity one is the six (C).** -/
theorem PC1_iff_P (s : System) : PCk 1 s ↔ P s := by
  unfold PCk P
  constructor
  · rintro ⟨hO, hR, hA, ⟨N, h⟩, hF, hS⟩
    exact ⟨hO, hR, hA, ⟨N, fun t ht => ((c1_iff s t).1 (h t ht)).1⟩, hF, hS⟩
  · rintro ⟨hO, hR, hA, ⟨N, hC⟩, ⟨M, hF⟩, hS⟩
    exact ⟨hO, hR, hA, ⟨N + M, fun t ht => (c1_iff s t).2 ⟨hC t (by omega), hF t (by omega)⟩⟩,
      ⟨M, hF⟩, hS⟩

/-- **Multiplicity one is the six (R).** -/
theorem PR1_iff_P (s : System) : PRk 1 s ↔ P s := by
  unfold PRk P
  constructor
  · rintro ⟨hO, ⟨N, h⟩, hA, hC, hF, hS⟩
    exact ⟨hO, ⟨N, fun t ht => (r1_iff s t).1 (h t ht)⟩, hA, hC, hF, hS⟩
  · rintro ⟨hO, ⟨N, h⟩, hA, hC, hF, hS⟩
    exact ⟨hO, ⟨N, fun t ht => (r1_iff s t).2 (h t ht)⟩, hA, hC, hF, hS⟩

/-- Two possibilities, each with `k` marks of its own. -/
abbrev ckModel (k : ℕ) : System where
  Ω := Bool
  Λ := Bool × Fin k
  reg x l _ := l.1 = x

/-- **Every `k ≥ 1` has a model (C).** -/
theorem PCk_model {k : ℕ} (hk : 0 < k) : PCk k (ckModel k) := by
  refine ⟨⟨false, true, Bool.false_ne_true⟩, ⟨0, fun t _ x y l hx hy => hx.symm.trans hy⟩,
    ⟨0, fun t _ => ⟨(Finset.univ : Finset (Bool × Fin k)).toList,
      fun _ _ _ => Finset.mem_toList.2 (Finset.mem_univ _)⟩⟩, ⟨0, fun t _ x => ?_⟩,
    ⟨0, fun t _ x => ⟨(x, ⟨0, hk⟩), rfl⟩⟩, ⟨0, fun t _ _ _ h => h⟩⟩
  refine ⟨Finset.univ.map ⟨fun i => (x, i), fun i j h => (Prod.mk.inj h).2⟩, by simp,
    fun l => ⟨fun hl => Finset.mem_map.2 ⟨l.2, Finset.mem_univ _, ?_⟩, fun hl => ?_⟩⟩
  · exact Prod.ext hl.symm rfl
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
    rfl

/-- `k` possibilities on each of two marks. -/
abbrev rkModel (k : ℕ) : System where
  Ω := Bool × Fin k
  Λ := Bool
  reg z l _ := l = z.1

/-- **Every `k ≥ 1` has a model (R).** -/
theorem PRk_model {k : ℕ} (hk : 0 < k) : PRk k (rkModel k) := by
  refine ⟨⟨(false, ⟨0, hk⟩), (true, ⟨0, hk⟩), by simp⟩, ⟨0, fun t _ l _ => ?_⟩,
    ⟨0, fun t _ => ⟨[false, true], fun _ l _ => by cases l <;> simp⟩⟩,
    ⟨0, fun t _ x l m hl hm => hl.trans hm.symm⟩, ⟨0, fun t _ x => ⟨x.1, rfl⟩⟩,
    ⟨0, fun t _ _ _ h => h⟩⟩
  refine ⟨Finset.univ.map ⟨fun i => (l, i), fun i j h => (Prod.mk.inj h).2⟩, by simp,
    fun z => ⟨fun hz => Finset.mem_map.2 ⟨z.2, Finset.mem_univ _, ?_⟩, fun hz => ?_⟩⟩
  · exact Prod.ext hz rfl
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hz
    rfl

/-- **Counting (C): with R and `k` marks per possibility, exactly `k · |Ω|` marks are used.** -/
theorem ck_card {s : System} [Fintype s.Ω] [DecidableEq s.Λ] {t k : ℕ} (hR : RAt s t)
    (hCk : CkAt k s t) :
    ∃ U : Finset s.Λ, (∀ l, l ∈ U ↔ ∃ x, s.reg x l t) ∧ U.card = k * Fintype.card s.Ω := by
  choose L hL hx using hCk
  refine ⟨Finset.univ.biUnion L, fun l => ?_, ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hx]
  · rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun x _ => hL x), Finset.sum_const, smul_eq_mul,
        Finset.card_univ, mul_comm]
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro l hlx hly
      exact hxy (hR x y l ((hx x l).2 hlx) ((hx y l).2 hly))

/-- **Counting (R): with C, F and `k` possibilities per used mark, `|Ω| = k · #marks`.** -/
theorem rk_card {s : System} [Fintype s.Ω] [DecidableEq s.Λ] {t k : ℕ} (hC : CAt s t)
    (hF : FAt s t) (hRk : RkAt k s t) :
    ∃ U : Finset s.Λ, (∀ l, l ∈ U ↔ ∃ x, s.reg x l t) ∧ Fintype.card s.Ω = k * U.card := by
  choose κ hκ using hF
  have hreg : ∀ z l, s.reg z l t ↔ κ z = l := fun z l =>
    ⟨fun h => (hC z l (κ z) h (hκ z)).symm, fun h => h ▸ hκ z⟩
  refine ⟨Finset.univ.image κ, fun l => ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, hreg]
  · rw [← Finset.card_univ, Finset.card_eq_sum_card_image κ Finset.univ,
      Finset.sum_const_nat (m := k), mul_comm]
    intro l hl
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨X, hX, hz⟩ := hRk (κ x) ⟨x, hκ x⟩
    rw [← hX]
    congr 1
    ext z
    rw [Finset.mem_filter, ← hz, hreg]
    simp only [Finset.mem_univ, true_and]

end ToE.ConditionMultiplicity
