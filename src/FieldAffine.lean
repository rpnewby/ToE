import AffineCriterion
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Complex.Cardinality

/-!
# Robust affine maps of ℝ (G11)

G11, the class the owner chose on 18 December 2026 (affine maps of ℝ). The integer and rational
cases (`IntAffine`, `RatAffine`, `RatAffineSlopes`) avoided coincidences with a lattice. Over an
uncountable field a counting argument does it instead, and it needs no bound on slopes or offsets.

Let `g z = A * z + B` be a word that is no iterate of a member. Take `x = t` and `y = t + δ`.
A chain of links from `g x` to `g y` would make `g x` an endpoint of a link
(`AffineCriterion.chain_ends`), so `g t = f^[n] (t + e)` for a member `f`, some `n` and
`e ∈ {0, δ}`. Write `f^[n] z = a ^ n * z + c`. If `a ^ n ≠ A`, this pins `t` to one value.
If `a ^ n = A`, then `e = 0` would make `g = f^[n]`, and `e = δ` pins `δ` to one value.
With countably many members, only countably many `δ` and then countably many `t` are excluded,
so in an uncountable field both can be chosen.

* `iterate_affK`: an iterate of a member is affine with slope `a ^ n`.
* `covered_of_robust`, `robust_iff`: over an uncountable field, a countable family with nonzero
  slopes is robust exactly when it is covered.
* `robust_iff_all`: every slope allowed, constant maps included.
* `robust_iff_real`, `robust_iff_complex`: the criterion for ℝ and ℂ.

Classification for G11, affine maps of ℝ: an exact criterion for every countable family, finite
families included.
-/

namespace ToE.FieldAffine

open ToE.Composition ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion
open ToE.AffineCriterion (chain_ends)
open Function

universe u

variable {K ι : Type*} [Field K]

/-- Affine maps of a field with slopes `a` and offsets `b`. -/
def affK (a b : ι → K) : ι → K → K := fun i z => a i * z + b i

/-- **A word is affine, with nonzero slope when every slope is nonzero.** -/
theorem run_affK {a b : ι → K} (ha : ∀ i, a i ≠ 0) (w : List ι) :
    ∃ A B : K, A ≠ 0 ∧ ∀ z, run (affK a b) w z = A * z + B := by
  induction w with
  | nil => exact ⟨1, 0, one_ne_zero, fun z => by simp [run]⟩
  | cons i w ih =>
    obtain ⟨A, B, hA, h⟩ := ih
    refine ⟨A * a i, A * b i + B, mul_ne_zero hA (ha i), fun z => ?_⟩
    rw [run_cons, h]
    simp only [affK]
    ring

/-- **An iterate of a member is affine with slope `a ^ n`.** -/
theorem iterate_affK (a b : ι → K) (i : ι) (n : ℕ) (z : K) :
    (affK a b i)^[n] z = a i ^ n * z + (affK a b i)^[n] 0 := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih z]
    simp only [affK]
    ring

omit [Field K] in
/-- **A countable set misses a point of an uncountable field.** -/
theorem exists_not_mem (hK : ¬ (Set.univ : Set K).Countable) {S : Set K} (hS : S.Countable) :
    ∃ t, t ∉ S := by
  by_contra h
  push Not at h
  exact hK (hS.mono fun t _ => h t)

/-- **Robust affine families with nonzero slopes are covered.** Over an uncountable field, every
word of a robust countable family is an iterate of one member. -/
theorem covered_of_robust [Countable ι] (hK : ¬ (Set.univ : Set K).Countable) {a b : ι → K}
    (ha : ∀ i, a i ≠ 0) (h : Robust.{u} (affK a b)) : Covered (affK a b) := by
  classical
  intro w
  by_contra hw
  push Not at hw
  obtain ⟨A, B, hA, hg⟩ := run_affK (b := b) ha w
  obtain ⟨δ, hδ⟩ := exists_not_mem hK
    ((Set.countable_range fun p : ι × ℕ => (B - (affK a b p.1)^[p.2] 0) / A).insert 0)
  obtain ⟨t, ht⟩ := exists_not_mem hK (Set.countable_range fun p : ι × ℕ × Bool =>
    (a p.1 ^ p.2.1 * (if p.2.2 then δ else 0) + (affK a b p.1)^[p.2.1] 0 - B) /
      (A - a p.1 ^ p.2.1))
  have hδ0 : δ ≠ 0 := fun h0 => hδ (Set.mem_insert_iff.2 (Or.inl h0))
  have miss : ∀ i n (e : Bool),
      run (affK a b) w t ≠ (affK a b i)^[n] (t + if e then δ else 0) := by
    intro i n e he
    rw [hg, iterate_affK] at he
    by_cases hAn : A = a i ^ n
    · subst hAn
      cases e with
      | false =>
        have hB : B = (affK a b i)^[n] 0 := by simpa using he
        apply hw i n
        funext z
        rw [hg, iterate_affK, hB]
      | true =>
        apply hδ
        refine Set.mem_insert_iff.2 (Or.inr ⟨(i, n), ?_⟩)
        dsimp only
        rw [div_eq_iff hA]
        simp only [ite_true] at he
        linear_combination he
    · apply ht
      refine ⟨(i, n, e), ?_⟩
      dsimp only
      rw [div_eq_iff (sub_ne_zero.2 hAn)]
      linear_combination -he
  rcases chain_ends (connected_of_robust h t (t + δ) w) with he | ⟨⟨i, n, hx | hy⟩, _⟩
  · rw [hg, hg] at he
    have h0 : A * δ = 0 := by linear_combination -he
    exact hδ0 ((mul_eq_zero.1 h0).resolve_left hA)
  · exact miss i n false (by rw [hx]; simp)
  · exact miss i n true (by rw [hy]; simp)

/-- **Robust affine maps of an uncountable field, nonzero slopes.** A countable family is robust
exactly when it is covered: every word is an iterate of one member. -/
theorem robust_iff [Countable ι] (hK : ¬ (Set.univ : Set K).Countable) {a : ι → K} (b : ι → K)
    (ha : ∀ i, a i ≠ 0) : Robust.{u} (affK a b) ↔ Covered (affK a b) :=
  ⟨covered_of_robust hK ha, robust_of_cover⟩

/-! ## Constant maps included -/

/-- The non-constant part: the members with nonzero slope. -/
abbrev sub (a b : ι → K) : {i // a i ≠ 0} → K → K := affK (fun i => a i.1) (fun i => b i.1)

/-- **A word through a constant member sends `x` and `y` to the same value.** -/
theorem run_eq_of_const {a b : ι → K} {w : List ι} (h : ∃ i ∈ w, a i = 0) (x y : K) :
    run (affK a b) w x = run (affK a b) w y := by
  induction w generalizing x y with
  | nil => simp at h
  | cons i w ih =>
    rw [run_cons, run_cons]
    by_cases hi : a i = 0
    · simp [affK, hi]
    · obtain ⟨j, hj, hj0⟩ := h
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact absurd hj0 hi
      · exact ih ⟨j, hj', hj0⟩ _ _

theorem run_sub (a b : ι → K) (w : List {i // a i ≠ 0}) (z : K) :
    run (sub a b) w z = run (affK a b) (w.map Subtype.val) z := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih => rw [run_cons, ih]; rfl

theorem lift {a : ι → K} (w : List ι) (h : ∀ i ∈ w, a i ≠ 0) :
    ∃ w' : List {i // a i ≠ 0}, w'.map Subtype.val = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons i w ih =>
    obtain ⟨w', hw'⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨⟨i, h i (by simp)⟩ :: w', by simp [hw']⟩

theorem chain_to_sub {a b : ι → K} (i₀ : {i // a i ≠ 0}) {x y u v : K}
    (h : Relation.EqvGen (Link (affK a b) x y) u v) :
    Relation.EqvGen (Link (sub a b) x y) u v := by
  induction h with
  | rel _ _ hl =>
    obtain ⟨i, n, rfl, rfl⟩ := hl
    by_cases hi : a i ≠ 0
    · exact Relation.EqvGen.rel _ _ ⟨⟨i, hi⟩, n, rfl, rfl⟩
    · cases n with
      | zero => exact Relation.EqvGen.rel _ _ ⟨i₀, 0, rfl, rfl⟩
      | succ n =>
        have : (affK a b i)^[n + 1] x = (affK a b i)^[n + 1] y := by
          rw [iterate_succ_apply, iterate_succ_apply]
          congr 1
          simp [affK, show a i = 0 from not_not.1 hi]
        rw [this]
        exact Relation.EqvGen.refl _
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

theorem chain_of_sub {a b : ι → K} {x y u v : K}
    (h : Relation.EqvGen (Link (sub a b) x y) u v) :
    Relation.EqvGen (Link (affK a b) x y) u v := by
  induction h with
  | rel _ _ hl =>
    obtain ⟨i, n, h1, h2⟩ := hl
    exact Relation.EqvGen.rel _ _ ⟨i.1, n, h1, h2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- **With a non-constant member, the family is robust exactly when its non-constant part is.** -/
theorem robust_iff_sub {a b : ι → K} (i₀ : {i // a i ≠ 0}) :
    Robust.{u} (affK a b) ↔ Robust.{u} (sub a b) := by
  rw [robust_iff_connected, robust_iff_connected]
  constructor
  · intro hF x y w'
    have := hF x y (w'.map Subtype.val)
    rw [← run_sub, ← run_sub] at this
    exact chain_to_sub i₀ this
  · intro hF x y w
    by_cases hc : ∃ i ∈ w, a i = 0
    · rw [run_eq_of_const hc x y]
      exact Relation.EqvGen.refl _
    · obtain ⟨w', rfl⟩ := lift (a := a) w fun i hi => by
        by_contra h0
        exact hc ⟨i, hi, h0⟩
      have := hF x y w'
      rw [run_sub, run_sub] at this
      exact chain_of_sub this

/-- **Robust affine maps of an uncountable field, every slope allowed.** A countable family is
robust exactly when it is nonempty with every member constant, or every word avoiding constant
members is an iterate of one non-constant member. -/
theorem robust_iff_all [Countable ι] (hK : ¬ (Set.univ : Set K).Countable) (a b : ι → K) :
    Robust.{u} (affK a b) ↔ (Nonempty ι ∧ ∀ i, a i = 0) ∨
      ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affK a b) w = (affK a b i)^[n] := by
  classical
  by_cases hne : Nonempty {i // a i ≠ 0}
  · obtain ⟨i₀⟩ := hne
    rw [robust_iff_sub i₀, robust_iff hK (a := fun i : {i // a i ≠ 0} => a i.1) _ (fun i => i.2)]
    have hno : ¬ (Nonempty ι ∧ ∀ i, a i = 0) := fun ⟨_, h⟩ => i₀.2 (h i₀.1)
    simp only [hno, false_or]
    constructor
    · intro hC w hw
      obtain ⟨w', rfl⟩ := lift w hw
      obtain ⟨i, n, h⟩ := hC w'
      exact ⟨i.1, i.2, n, funext fun z => by rw [← run_sub]; exact congrFun h z⟩
    · intro hC w'
      obtain ⟨i, hi, n, h⟩ := hC (w'.map Subtype.val) fun i hi => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hi
        exact j.2
      exact ⟨⟨i, hi⟩, n, funext fun z => by rw [run_sub]; exact congrFun h z⟩
  · have h0 : ∀ i, a i = 0 := fun i => by
      by_contra h
      exact hne ⟨⟨i, h⟩⟩
    have hnc : ¬ ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affK a b) w = (affK a b i)^[n] := fun h => by
      obtain ⟨i, hi, _⟩ := h [] (by simp)
      exact hi (h0 i)
    rw [or_iff_left hnc,
      show (Nonempty ι ∧ ∀ i, a i = 0) ↔ Nonempty ι from ⟨And.left, fun h => ⟨h, h0⟩⟩]
    rw [robust_iff_connected]
    constructor
    · intro h
      rcases chain_ends (h 0 1 []) with h01 | ⟨⟨i, _⟩, _⟩
      · exact absurd h01 (by simp [run])
      · exact ⟨i⟩
    · rintro ⟨i⟩ x y w
      cases w with
      | nil => exact Relation.EqvGen.rel _ _ ⟨i, 0, rfl, rfl⟩
      | cons j w =>
        rw [run_eq_of_const ⟨j, by simp, h0 j⟩ x y]
        exact Relation.EqvGen.refl _

/-- **Robust affine maps of ℝ.** A countable family, finite families included, is robust exactly
when it is nonempty with every member constant, or every word avoiding constant members is an
iterate of one non-constant member. -/
theorem robust_iff_real [Countable ι] (a b : ι → ℝ) :
    Robust.{u} (affK a b) ↔ (Nonempty ι ∧ ∀ i, a i = 0) ∨
      ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affK a b) w = (affK a b i)^[n] :=
  robust_iff_all Cardinal.not_countable_real a b

/-- **Robust affine maps of ℂ**, by the same criterion. -/
theorem robust_iff_complex [Countable ι] (a b : ι → ℂ) :
    Robust.{u} (affK a b) ↔ (Nonempty ι ∧ ∀ i, a i = 0) ∨
      ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affK a b) w = (affK a b i)^[n] :=
  robust_iff_all not_countable_complex a b

end ToE.FieldAffine
