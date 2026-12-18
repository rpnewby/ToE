import AffineCriterion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Robust affine maps of finite order, and the algebraic closure of 𝔽_p (G11)

G11, the class the owner chose on 18 December 2026 (positive characteristic). Over the algebraic
closure of 𝔽_p every nonzero slope is a root of unity and every translation has order p, so every
non-constant affine map has finite order. Then a member has finitely many distinct iterates, and
the coincidences that a robust family would need are finitely many: over any infinite field a
finite choice is always avoidable.

Let `g z = A * z + B` be a word that is no iterate of a member. Take `x = t` and `y = t + δ`.
A chain of links from `g x` to `g y` needs `g t = f^[n] (t + e)` for a member `f`, some `n` and
`e ∈ {0, δ}` (`AffineCriterion.chain_ends`), and `f^[n] = f^[n % m]` for the order `m`
(`iterate_mod`). Write `f^[k] z = a ^ k * z + c`. If `a ^ k ≠ A`, this pins `t` to one value;
if `a ^ k = A`, then `e = 0` would make `g = f^[k]`, and `e = δ` pins `δ` to one value.

* `covered_of_robust`, `robust_iff`: over an infinite field, a finite family whose members all have
  finite order is robust exactly when covered.
* `robust_iff_all`: constant maps included, every non-constant member of finite order.
* `pow_eq_one_of_algebraic`, `finite_order_of_algebraic`: over a field algebraic over `ZMod p`,
  every map `z ↦ a * z + b` with `a ≠ 0` has finite order.
* `robust_iff_algebraic`, `robust_iff_closure`: the criterion for every infinite field algebraic
  over `ZMod p`, and for the algebraic closure of 𝔽_p.

Not covered: fields of positive characteristic with a transcendental element, such as 𝔽_p(x),
where the slope `x` has infinite order.
-/

namespace ToE.FiniteOrderAffine

open ToE.Composition ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion
open ToE.AffineCriterion (chain_ends)
open Function IntermediateField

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

/-- **A map of order `m` has its iterates repeat with period `m`.** -/
theorem iterate_mod {X : Type*} {f : X → X} {m : ℕ} (hm : f^[m] = id) (n : ℕ) :
    f^[n] = f^[n % m] := by
  conv_lhs => rw [← Nat.mod_add_div n m]
  rw [iterate_add, iterate_mul, hm, iterate_id, comp_id]

omit [Field K] in
/-- **A finite set misses a point of an infinite type.** -/
theorem exists_not_mem [Infinite K] {S : Set K} (hS : S.Finite) : ∃ t, t ∉ S :=
  hS.infinite_compl.nonempty

/-- **Robust affine families of finite order are covered.** Over an infinite field, every word
of a robust finite family whose members have finite order is an iterate of one member. -/
theorem covered_of_robust [Fintype ι] [Infinite K] {a b : ι → K} (ha : ∀ i, a i ≠ 0)
    (hfin : ∀ i, ∃ m, 0 < m ∧ (affK a b i)^[m] = id) (h : Robust.{u} (affK a b)) :
    Covered (affK a b) := by
  classical
  choose m hm0 hm using hfin
  intro w
  by_contra hw
  push Not at hw
  obtain ⟨A, B, hA, hg⟩ := run_affK (b := b) ha w
  obtain ⟨δ, hδ⟩ := exists_not_mem
    ((Set.finite_range fun p : (i : ι) × Fin (m i) =>
      (B - (affK a b p.1)^[(p.2 : ℕ)] 0) / A).insert 0)
  obtain ⟨t, ht⟩ := exists_not_mem (Set.finite_range fun p : ((i : ι) × Fin (m i)) × Bool =>
    (a p.1.1 ^ (p.1.2 : ℕ) * (if p.2 then δ else 0) + (affK a b p.1.1)^[(p.1.2 : ℕ)] 0 - B) /
      (A - a p.1.1 ^ (p.1.2 : ℕ)))
  have hδ0 : δ ≠ 0 := fun h0 => hδ (Set.mem_insert_iff.2 (Or.inl h0))
  have miss : ∀ i n (e : Bool),
      run (affK a b) w t ≠ (affK a b i)^[n] (t + if e then δ else 0) := by
    intro i n e he
    obtain ⟨k, hk, hkn⟩ : ∃ k, k < m i ∧ (affK a b i)^[n] = (affK a b i)^[k] :=
      ⟨n % m i, Nat.mod_lt _ (hm0 i), iterate_mod (hm i) n⟩
    rw [hkn, hg, iterate_affK] at he
    by_cases hAn : A = a i ^ k
    · subst hAn
      cases e with
      | false =>
        have hB : B = (affK a b i)^[k] 0 := by simpa using he
        apply hw i k
        funext z
        rw [hg, iterate_affK, hB]
      | true =>
        apply hδ
        refine Set.mem_insert_iff.2 (Or.inr ⟨⟨i, ⟨k, hk⟩⟩, ?_⟩)
        dsimp only
        rw [div_eq_iff hA]
        simp only [ite_true] at he
        linear_combination he
    · apply ht
      refine ⟨(⟨i, ⟨k, hk⟩⟩, e), ?_⟩
      dsimp only
      rw [div_eq_iff (sub_ne_zero.2 hAn)]
      linear_combination -he
  rcases chain_ends (connected_of_robust h t (t + δ) w) with he | ⟨⟨i, n, hx | hy⟩, _⟩
  · rw [hg, hg] at he
    have h0 : A * δ = 0 := by linear_combination -he
    exact hδ0 ((mul_eq_zero.1 h0).resolve_left hA)
  · exact miss i n false (by rw [hx]; simp)
  · exact miss i n true (by rw [hy]; simp)

/-- **Robust affine maps of finite order.** Over an infinite field, a finite family whose members
have nonzero slopes and finite order is robust exactly when it is covered. -/
theorem robust_iff [Fintype ι] [Infinite K] {a : ι → K} (b : ι → K) (ha : ∀ i, a i ≠ 0)
    (hfin : ∀ i, ∃ m, 0 < m ∧ (affK a b i)^[m] = id) :
    Robust.{u} (affK a b) ↔ Covered (affK a b) :=
  ⟨covered_of_robust ha hfin, robust_of_cover⟩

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

/-- **Robust affine maps of finite order, every slope allowed.** Over an infinite field, a finite
family whose non-constant members have finite order is robust exactly when it is nonempty with
every member constant, or every word avoiding constant members is an iterate of one non-constant
member. -/
theorem robust_iff_all [Fintype ι] [Infinite K] (a b : ι → K)
    (hfin : ∀ i, a i ≠ 0 → ∃ m, 0 < m ∧ (affK a b i)^[m] = id) :
    Robust.{u} (affK a b) ↔ (Nonempty ι ∧ ∀ i, a i = 0) ∨
      ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affK a b) w = (affK a b i)^[n] := by
  classical
  by_cases hne : Nonempty {i // a i ≠ 0}
  · obtain ⟨i₀⟩ := hne
    rw [robust_iff_sub i₀, robust_iff (a := fun i : {i // a i ≠ 0} => a i.1) _ (fun i => i.2)
      (fun i => hfin i.1 i.2)]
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

/-! ## Fields algebraic over 𝔽_p -/

/-- **Over a field algebraic over `ZMod p`, every nonzero element is a root of unity.** -/
theorem pow_eq_one_of_algebraic (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] {x : K} (hx : x ≠ 0) : ∃ k, 0 < k ∧ x ^ k = 1 := by
  have hint : IsIntegral (ZMod p) x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have := IntermediateField.adjoin.finiteDimensional hint
  have : Finite (ZMod p)⟮x⟯ := Module.finite_of_finite (ZMod p)
  let := Fintype.ofFinite (ZMod p)⟮x⟯
  let y : (ZMod p)⟮x⟯ := ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  refine ⟨Fintype.card (ZMod p)⟮x⟯ - 1, ?_, ?_⟩
  · have := Fintype.one_lt_card (α := (ZMod p)⟮x⟯)
    omega
  · have := congrArg (fun z : (ZMod p)⟮x⟯ => (z : K)) (FiniteField.pow_card_sub_one_eq_one y hy)
    simpa [y] using this

theorem iter_one (b : K) (n : ℕ) (z : K) : (fun z : K => 1 * z + b)^[n] z = z + n * b := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih]; push_cast; ring

theorem iter_fix (a b : K) (ha : a ≠ 1) (n : ℕ) (z : K) :
    (fun z : K => a * z + b)^[n] z = b / (1 - a) + a ^ n * (z - b / (1 - a)) := by
  have h1 : (1 - a) ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have hθ : a * (b / (1 - a)) + b = b / (1 - a) := by field_simp; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, pow_succ]
    linear_combination hθ

/-- **Over a field algebraic over `ZMod p`, every map `z ↦ a * z + b` with `a ≠ 0` has finite
order**: a root of unity `a ≠ 1` fixes `b / (1 - a)` and turns around it, and a translation has
order `p`. -/
theorem finite_order_of_algebraic (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] {a : K} (b : K) (ha : a ≠ 0) :
    ∃ m, 0 < m ∧ (fun z : K => a * z + b)^[m] = id := by
  by_cases h1 : a = 1
  · subst h1
    refine ⟨p, (Fact.out : p.Prime).pos, funext fun z => ?_⟩
    have hp : (p : K) = 0 := by
      rw [← map_natCast (algebraMap (ZMod p) K), ZMod.natCast_self, map_zero]
    rw [iter_one, hp, zero_mul, add_zero, id]
  · obtain ⟨k, hk, hak⟩ := pow_eq_one_of_algebraic p ha
    refine ⟨k, hk, funext fun z => ?_⟩
    rw [iter_fix a b h1, hak, one_mul, id]
    ring

/-- **Robust affine maps of a field algebraic over 𝔽_p.** Over an infinite field algebraic over
`ZMod p`, a finite family is robust exactly when it is nonempty with every member constant, or
every word avoiding constant members is an iterate of one non-constant member. -/
theorem robust_iff_algebraic (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra.IsAlgebraic (ZMod p) K] [Infinite K] [Fintype ι] (a b : ι → K) :
    Robust.{u} (affK a b) ↔ (Nonempty ι ∧ ∀ i, a i = 0) ∨
      ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affK a b) w = (affK a b i)^[n] :=
  robust_iff_all a b fun i hi => finite_order_of_algebraic p (b i) hi

/-- **Robust affine maps of the algebraic closure of 𝔽_p**, by the same criterion. -/
theorem robust_iff_closure (p : ℕ) [Fact p.Prime] [Fintype ι]
    (a b : ι → AlgebraicClosure (ZMod p)) :
    Robust.{u} (affK a b) ↔ (Nonempty ι ∧ ∀ i, a i = 0) ∨
      ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affK a b) w = (affK a b i)^[n] :=
  robust_iff_algebraic p a b

end ToE.FiniteOrderAffine
