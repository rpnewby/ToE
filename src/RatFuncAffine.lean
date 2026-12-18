import AffineCriterion
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.Finite.Basic

/-!
# Robust affine maps of 𝔽_q(x) with constant or non-constant-degree slopes (G11)

G11, the class the owner chose on 18 December 2026 (positive characteristic, after the algebraic
closure of 𝔽_p in `FiniteOrderAffine`). Over the rational function field `RatFunc F` of a finite
field `F`, a slope `x` has infinite order, so finitely many exclusions no longer suffice. The degree
plays the part the absolute value played for ℝ: for a slope `a` of nonzero degree, the degree of
`a ^ n - A` is bounded below over all `n` with `a ^ n ≠ A` (`deg_far_from_pow`), so a coincidence
`g t = f^[n] (t + e)` bounds the degree of `t` (`member_avoid_deg`). A constant slope `c ∈ F` has
finite order (`finite_order_const`), and gives finitely many exclusions (`member_avoid_fin`).
The points `X ^ k` have every large degree, and avoid any finite set.

* `covered_of_robust`, `robust_iff`: a finite family over `RatFunc F` with nonzero slopes, each
  slope constant or of nonzero degree, is robust exactly when covered.
* `robust_iff_all`: constant maps included.

Not covered: slopes of degree zero that are not constant, such as `x / (x + 1)`. Such a slope has
nonzero valuation at some finite place, and the same argument would need the test points large
at several places at once.
-/

namespace ToE.RatFuncAffine

open ToE.Composition ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion
open ToE.AffineCriterion (chain_ends)
open Function

universe u

variable {F ι : Type*} [Field F]

local notation "K" => RatFunc F
local notation "deg" => RatFunc.intDegree

/-! ## Degree -/

theorem deg_add_of_lt {x y : K} (hx : x ≠ 0) (h : deg y < deg x) : deg (x + y) = deg x := by
  by_cases hy : y = 0
  · rw [hy, add_zero]
  have hxy : x + y ≠ 0 := by
    intro h0
    have : y = -x := by linear_combination h0
    rw [this, RatFunc.intDegree_neg] at h
    exact lt_irrefl _ h
  apply le_antisymm
  · exact (RatFunc.intDegree_add_le hy hxy).trans (max_le le_rfl h.le)
  · have h2 := RatFunc.intDegree_add_le (x := x + y) (y := -y) (neg_ne_zero.2 hy)
      (by simpa using hx)
    rw [add_neg_cancel_right, RatFunc.intDegree_neg] at h2
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 h)

/-- **Unequal degrees: the difference has at least the degree of the subtrahend.** -/
theorem deg_sub_ge {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : deg x ≠ deg y) :
    deg y ≤ deg (x - y) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [sub_eq_add_neg, add_comm, deg_add_of_lt (neg_ne_zero.2 hy) (by rwa [RatFunc.intDegree_neg]),
      RatFunc.intDegree_neg]
  · rw [sub_eq_add_neg, deg_add_of_lt hx (by rwa [RatFunc.intDegree_neg])]
    exact h.le

theorem deg_pow {a : K} (ha : a ≠ 0) (n : ℕ) : deg (a ^ n) = n * deg a := by
  induction n with
  | zero => simp [RatFunc.intDegree_one]
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

/-- **Powers of a slope of nonzero degree stay a bounded degree from any other value.** -/
theorem deg_far_from_pow {a A : K} (ha : a ≠ 0) (hd : deg a ≠ 0) (hA : A ≠ 0) :
    ∃ L : ℤ, ∀ n : ℕ, a ^ n ≠ A → L ≤ deg (a ^ n - A) := by
  have fin : ∀ N : ℕ, ∃ L : ℤ, ∀ n < N, a ^ n ≠ A → L ≤ deg (a ^ n - A) := by
    intro N
    induction N with
    | zero => exact ⟨0, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
    | succ N ih =>
      obtain ⟨L, h⟩ := ih
      refine ⟨min L (deg (a ^ N - A)), fun n hn hne => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · exact le_trans (min_le_left _ _) (h n hn hne)
      · exact min_le_right _ _
  obtain ⟨L, hL⟩ := fin ((deg A).natAbs + 1)
  refine ⟨min L (deg A), fun n hne => ?_⟩
  rcases lt_or_ge n ((deg A).natAbs + 1) with hn | hn
  · exact le_trans (min_le_left _ _) (hL n hn hne)
  · refine le_trans (min_le_right _ _) (deg_sub_ge (pow_ne_zero n ha) hA ?_)
    rw [deg_pow ha]
    intro h
    have h1 := congrArg Int.natAbs h
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have h2 : n ≤ n * (deg a).natAbs := Nat.le_mul_of_pos_right n (Int.natAbs_pos.2 hd)
    omega

/-! ## Iterates of one member -/

theorem iterate_aff (a b : K) (n : ℕ) (z : K) :
    (fun z : K => a * z + b)^[n] z = a ^ n * z + (fun z : K => a * z + b)^[n] 0 := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih z]
    ring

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

theorem iterate_mod {X : Type*} {f : X → X} {m : ℕ} (hm : f^[m] = id) (n : ℕ) :
    f^[n] = f^[n % m] := by
  conv_lhs => rw [← Nat.mod_add_div n m]
  rw [iterate_add, iterate_mul, hm, iterate_id, comp_id]

/-- **A constant slope gives a map of finite order** over a finite field of constants. -/
theorem finite_order_const [Fintype F] {c : F} (hc : c ≠ 0) (b : K) :
    ∃ m, 0 < m ∧ (fun z : K => RatFunc.C c * z + b)^[m] = id := by
  by_cases h1 : RatFunc.C c = (1 : K)
  · rw [h1]
    refine ⟨Fintype.card F, Fintype.card_pos, funext fun z => ?_⟩
    have hq : ((Fintype.card F : ℕ) : K) = 0 := by
      rw [← map_natCast (RatFunc.C : F →+* K), FiniteField.cast_card_eq_zero, map_zero]
    rw [iter_one, hq, zero_mul, add_zero, id]
  · have hq : 1 < Fintype.card F := Fintype.one_lt_card
    refine ⟨Fintype.card F - 1, by omega, funext fun z => ?_⟩
    rw [iter_fix _ b h1, ← map_pow, FiniteField.pow_card_sub_one_eq_one c hc, map_one, one_mul, id]
    ring

/-! ## One member misses `g t` -/

/-- **A member of finite order misses `g t` off a finite set**, unless a shifted iterate is `g`. -/
theorem member_avoid_fin {a b A B e : K} {m : ℕ} (hm0 : 0 < m)
    (hm : (fun z : K => a * z + b)^[m] = id)
    (H : ∀ n : ℕ, ¬ ∀ t : K, A * t + B = (fun z : K => a * z + b)^[n] (t + e)) :
    ∃ S : Finset K, ∀ t, t ∉ S → ∀ n : ℕ, A * t + B ≠ (fun z : K => a * z + b)^[n] (t + e) := by
  classical
  refine ⟨(Finset.range m).image fun k =>
    (a ^ k * e + (fun z : K => a * z + b)^[k] 0 - B) / (A - a ^ k), fun t ht n heq => ?_⟩
  rw [iterate_mod hm n] at heq
  have hk : n % m < m := Nat.mod_lt _ hm0
  by_cases hAk : A = a ^ (n % m)
  · apply H (n % m)
    intro s
    rw [iterate_aff] at heq ⊢
    rw [← hAk] at heq ⊢
    linear_combination heq
  · apply ht
    refine Finset.mem_image.2 ⟨n % m, Finset.mem_range.2 hk, ?_⟩
    rw [iterate_aff] at heq
    rw [div_eq_iff (sub_ne_zero.2 hAk)]
    linear_combination -heq

/-- **A member whose slope has nonzero degree misses `g t` once `t` has large degree**, unless a
shifted iterate is `g`. -/
theorem member_avoid_deg {a b A B e : K} (ha : a ≠ 0) (hd : deg a ≠ 0) (hA : A ≠ 0)
    (H : ∀ n : ℕ, ¬ ∀ t : K, A * t + B = (fun z : K => a * z + b)^[n] (t + e)) :
    ∃ (R : ℤ) (s : K), ∀ t, R < deg t → t ≠ 0 → t ≠ s →
      ∀ n : ℕ, A * t + B ≠ (fun z : K => a * z + b)^[n] (t + e) := by
  have h1 : a ≠ 1 := fun h => hd (by rw [h, RatFunc.intDegree_one])
  obtain ⟨L, hL⟩ := deg_far_from_pow ha hd hA
  set θ := b / (1 - a) with hθdef
  refine ⟨max (deg (e - θ)) (deg (A * (θ - e) + B - θ) - L), θ - e, fun t ht ht0 hts n heq => ?_⟩
  by_cases hp : a ^ n = A
  · apply H n
    intro s
    rw [iter_fix a b h1] at heq ⊢
    rw [hp] at heq ⊢
    linear_combination heq
  rw [iter_fix a b h1] at heq
  have key : (a ^ n - A) * (t + (e - θ)) = A * (θ - e) + B - θ := by linear_combination -heq
  have hw : t + (e - θ) ≠ 0 := fun h => hts (by linear_combination h)
  have hpA : a ^ n - A ≠ 0 := sub_ne_zero.2 hp
  have hC : A * (θ - e) + B - θ ≠ 0 := by rw [← key]; exact mul_ne_zero hpA hw
  have hdeg := congrArg RatFunc.intDegree key
  rw [RatFunc.intDegree_mul hpA hw, deg_add_of_lt ht0 (lt_of_le_of_lt (le_max_left _ _) ht)]
    at hdeg
  have := hL n hp
  have := lt_of_le_of_lt (le_max_right _ _) ht
  linarith

/-- **Shifts making a shifted iterate equal to `g` are finitely many** for a member of finite
order. -/
theorem shift_avoid_fin {a b A B : K} {m : ℕ} (hm0 : 0 < m)
    (hm : (fun z : K => a * z + b)^[m] = id) (hA : A ≠ 0) :
    ∃ S : Finset K, ∀ δ, δ ∉ S →
      ∀ n : ℕ, ¬ ∀ t : K, A * t + B = (fun z : K => a * z + b)^[n] (t + δ) := by
  classical
  refine ⟨(Finset.range m).image fun k => (B - (fun z : K => a * z + b)^[k] 0) / A,
    fun δ hδ n h => hδ ?_⟩
  have h0 := h 0
  have h1 := h 1
  rw [iterate_mod hm n, iterate_aff] at h0 h1
  have hAn : A = a ^ (n % m) := by linear_combination h1 - h0
  refine Finset.mem_image.2 ⟨n % m, Finset.mem_range.2 (Nat.mod_lt _ hm0), ?_⟩
  rw [div_eq_iff hA]
  rw [← hAn] at h0
  linear_combination h0

/-- **Shifts making a shifted iterate equal to `g` are at most one** for a slope of nonzero
degree. -/
theorem shift_avoid_deg {a b A B : K} (ha : a ≠ 0) (hd : deg a ≠ 0) (hA : A ≠ 0) :
    ∃ s : K, ∀ δ, δ ≠ s →
      ∀ n : ℕ, ¬ ∀ t : K, A * t + B = (fun z : K => a * z + b)^[n] (t + δ) := by
  refine ⟨(B - (fun z : K => a * z + b)^[(deg A / deg a).toNat] 0) / A, fun δ hδ n h => hδ ?_⟩
  have h0 := h 0
  have h1 := h 1
  rw [iterate_aff] at h0 h1
  have hAn : A = a ^ n := by linear_combination h1 - h0
  have hn : (deg A / deg a).toNat = n := by
    rw [hAn, deg_pow ha, Int.mul_ediv_cancel _ hd, Int.toNat_natCast]
  rw [hn, eq_div_iff hA]
  rw [← hAn] at h0
  linear_combination -h0

/-! ## Affine maps of `RatFunc F` -/

/-- Affine maps of `RatFunc F` with slopes `a` and offsets `b`. -/
noncomputable def affF (a b : ι → K) : ι → K → K := fun i z => a i * z + b i

/-- **A word is affine, with nonzero slope when every slope is nonzero.** -/
theorem run_affF {a b : ι → K} (ha : ∀ i, a i ≠ 0) (w : List ι) :
    ∃ A B : K, A ≠ 0 ∧ ∀ z, run (affF a b) w z = A * z + B := by
  induction w with
  | nil => exact ⟨1, 0, one_ne_zero, fun z => by simp [run]⟩
  | cons i w ih =>
    obtain ⟨A, B, hA, h⟩ := ih
    refine ⟨A * a i, A * b i + B, mul_ne_zero hA (ha i), fun z => ?_⟩
    rw [run_cons, h]
    simp only [affF]
    ring

/-- A member is of finite order or its slope has nonzero degree. -/
def Tame (a b : K) : Prop := (∃ m, 0 < m ∧ (fun z : K => a * z + b)^[m] = id) ∨ deg a ≠ 0

/-- **Robust tame affine families of `RatFunc F` are covered.** -/
theorem covered_of_robust [Fintype ι] {a b : ι → K} (ha : ∀ i, a i ≠ 0)
    (hT : ∀ i, Tame (a i) (b i)) (hR : Robust.{u} (affF a b)) : Covered (affF a b) := by
  classical
  intro w
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨A, B, hA, hw⟩ := run_affF (b := b) ha w
  have H0 : ∀ i n, ¬ ∀ t : K, A * t + B = (fun z : K => a i * z + b i)^[n] (t + 0) :=
    fun i n h => hno i n (funext fun z => by rw [hw]; have := h z; rw [add_zero] at this; exact this)
  -- the shift `δ`
  have hS : ∀ i, ∃ S : Finset K, ∀ δ, δ ∉ S →
      ∀ n : ℕ, ¬ ∀ t : K, A * t + B = (fun z : K => a i * z + b i)^[n] (t + δ) := by
    intro i
    rcases hT i with ⟨m, hm0, hm⟩ | hd
    · exact shift_avoid_fin hm0 hm hA
    · obtain ⟨s, hs⟩ := shift_avoid_deg (b := b i) (B := B) (ha i) hd hA
      exact ⟨{s}, fun δ hδ => hs δ (fun h => hδ (Finset.mem_singleton.2 h))⟩
  choose Sδ hSδ using hS
  have hXinj : Injective fun k : ℕ => (RatFunc.X : K) ^ k := by
    intro k l h
    have := congrArg RatFunc.intDegree h
    simp only [deg_pow RatFunc.X_ne_zero, RatFunc.intDegree_X, mul_one] at this
    exact_mod_cast this
  have pick : ∀ (T : Finset K) (N : ℕ), ∃ k : ℕ, N ≤ k ∧ (RatFunc.X : K) ^ k ∉ T := by
    intro T N
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset
      ((T.preimage (fun k : ℕ => (RatFunc.X : K) ^ k) hXinj.injOn) ∪ Finset.range N)
    rw [Finset.mem_union, not_or, Finset.mem_preimage, Finset.mem_range, not_lt] at hk
    exact ⟨k, hk.2, hk.1⟩
  obtain ⟨kδ, -, hkδ⟩ := pick (insert 0 (Finset.univ.biUnion Sδ)) 0
  set δ : K := RatFunc.X ^ kδ with hδdef
  have hδ0 : δ ≠ 0 := fun h => hkδ (h ▸ Finset.mem_insert_self _ _)
  have Hδ : ∀ i n, ¬ ∀ t : K, A * t + B = (fun z : K => a i * z + b i)^[n] (t + δ) :=
    fun i => hSδ i δ fun h => hkδ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ _, h⟩))
  -- the point `t`
  let E : Bool → K := fun e => if e then δ else 0
  have HE : ∀ (p : ι × Bool) n, ¬ ∀ t : K, A * t + B =
      (fun z : K => a p.1 * z + b p.1)^[n] (t + E p.2) := by
    rintro ⟨i, _ | _⟩
    · exact H0 i
    · exact Hδ i
  have hM : ∀ p : ι × Bool, ∃ (R : ℤ) (S : Finset K), ∀ t, R < deg t → t ≠ 0 → t ∉ S →
      ∀ n : ℕ, A * t + B ≠ (fun z : K => a p.1 * z + b p.1)^[n] (t + E p.2) := by
    intro p
    rcases hT p.1 with ⟨m, hm0, hm⟩ | hd
    · obtain ⟨S, hS⟩ := member_avoid_fin hm0 hm (HE p)
      exact ⟨0, S, fun t _ _ ht => hS t ht⟩
    · obtain ⟨R, s, hs⟩ := member_avoid_deg (ha p.1) hd hA (HE p)
      exact ⟨R, {s}, fun t hR h0 hst => hs t hR h0 (fun h => hst (Finset.mem_singleton.2 h))⟩
  choose Rt St hSt using hM
  obtain ⟨kt, hkN, hkt⟩ := pick (Finset.univ.biUnion St) ((∑ p, |Rt p|).toNat + 1)
  set t : K := RatFunc.X ^ kt with htdef
  have ht0 : t ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hdt : deg t = kt := by
    rw [htdef, deg_pow RatFunc.X_ne_zero, RatFunc.intDegree_X, mul_one]
  have miss : ∀ i e n, A * t + B ≠ (fun z : K => a i * z + b i)^[n] (t + E e) := by
    intro i e
    refine hSt (i, e) t ?_ ht0 fun h => hkt (Finset.mem_biUnion.2 ⟨(i, e), Finset.mem_univ _, h⟩)
    rw [hdt]
    have h1 : Rt (i, e) ≤ ∑ p, |Rt p| := le_trans (le_abs_self _)
      (Finset.single_le_sum (f := fun p => |Rt p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
    have h2 : (∑ p, |Rt p|) ≤ ((∑ p, |Rt p|).toNat : ℤ) := Int.self_le_toNat _
    have h3 : (((∑ p, |Rt p|).toNat : ℕ) : ℤ) + 1 ≤ kt := by exact_mod_cast hkN
    linarith
  rcases chain_ends (connected_of_robust hR t (t + δ) w) with heq | ⟨⟨i, n, h | h⟩, -⟩
  · rw [hw, hw] at heq
    have h0 : A * δ = 0 := by linear_combination -heq
    exact hδ0 ((mul_eq_zero.1 h0).resolve_left hA)
  · rw [hw] at h
    exact miss i false n (by simp only [E, Bool.false_eq_true, ite_false, add_zero]; exact h)
  · rw [hw] at h
    exact miss i true n (by simp only [E, ite_true]; exact h)

/-- **Robust tame affine maps of `RatFunc F`.** A finite family with nonzero slopes, each member of
finite order or with a slope of nonzero degree, is robust exactly when it is covered. -/
theorem robust_iff [Fintype ι] {a : ι → K} (b : ι → K) (ha : ∀ i, a i ≠ 0)
    (hT : ∀ i, Tame (a i) (b i)) : Robust.{u} (affF a b) ↔ Covered (affF a b) :=
  ⟨covered_of_robust ha hT, robust_of_cover⟩

/-! ## Constant maps included -/

/-- The non-constant part: the members with nonzero slope. -/
noncomputable abbrev sub (a b : ι → K) : {i // a i ≠ 0} → K → K := affF (fun i => a i.1) (fun i => b i.1)

/-- **A word through a constant member sends `x` and `y` to the same value.** -/
theorem run_eq_of_const {a b : ι → K} {w : List ι} (h : ∃ i ∈ w, a i = 0) (x y : K) :
    run (affF a b) w x = run (affF a b) w y := by
  induction w generalizing x y with
  | nil => simp at h
  | cons i w ih =>
    rw [run_cons, run_cons]
    by_cases hi : a i = 0
    · simp [affF, hi]
    · obtain ⟨j, hj, hj0⟩ := h
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact absurd hj0 hi
      · exact ih ⟨j, hj', hj0⟩ _ _

theorem run_sub (a b : ι → K) (w : List {i // a i ≠ 0}) (z : K) :
    run (sub a b) w z = run (affF a b) (w.map Subtype.val) z := by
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
    (h : Relation.EqvGen (Link (affF a b) x y) u v) :
    Relation.EqvGen (Link (sub a b) x y) u v := by
  induction h with
  | rel _ _ hl =>
    obtain ⟨i, n, rfl, rfl⟩ := hl
    by_cases hi : a i ≠ 0
    · exact Relation.EqvGen.rel _ _ ⟨⟨i, hi⟩, n, rfl, rfl⟩
    · cases n with
      | zero => exact Relation.EqvGen.rel _ _ ⟨i₀, 0, rfl, rfl⟩
      | succ n =>
        have : (affF a b i)^[n + 1] x = (affF a b i)^[n + 1] y := by
          rw [iterate_succ_apply, iterate_succ_apply]
          congr 1
          simp [affF, show a i = 0 from not_not.1 hi]
        rw [this]
        exact Relation.EqvGen.refl _
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

theorem chain_of_sub {a b : ι → K} {x y u v : K}
    (h : Relation.EqvGen (Link (sub a b) x y) u v) :
    Relation.EqvGen (Link (affF a b) x y) u v := by
  induction h with
  | rel _ _ hl =>
    obtain ⟨i, n, h1, h2⟩ := hl
    exact Relation.EqvGen.rel _ _ ⟨i.1, n, h1, h2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- **With a non-constant member, the family is robust exactly when its non-constant part is.** -/
theorem robust_iff_sub {a b : ι → K} (i₀ : {i // a i ≠ 0}) :
    Robust.{u} (affF a b) ↔ Robust.{u} (sub a b) := by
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

/-- **Robust affine maps of `RatFunc F` over a finite field, every slope allowed.** If every
nonzero slope is a constant of `F` or has nonzero degree, a finite family is robust exactly when it
is nonempty with every member constant, or every word avoiding constant members is an iterate of
one non-constant member. -/
theorem robust_iff_all [Fintype F] [Fintype ι] (a b : ι → K)
    (hT : ∀ i, a i ≠ 0 → a i ∈ Set.range (RatFunc.C : F →+* K) ∨ deg (a i) ≠ 0) :
    Robust.{u} (affF a b) ↔ (Nonempty ι ∧ ∀ i, a i = 0) ∨
      ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affF a b) w = (affF a b i)^[n] := by
  classical
  have hT' : ∀ i : {i // a i ≠ 0}, Tame (a i.1) (b i.1) := by
    intro i
    rcases hT i.1 i.2 with ⟨c, hc⟩ | hd
    · left
      have hc0 : c ≠ 0 := by rintro rfl; exact i.2 (by rw [← hc, map_zero])
      rw [← hc]
      exact finite_order_const hc0 (b i.1)
    · exact Or.inr hd
  by_cases hne : Nonempty {i // a i ≠ 0}
  · obtain ⟨i₀⟩ := hne
    rw [robust_iff_sub i₀, robust_iff (a := fun i : {i // a i ≠ 0} => a i.1) _ (fun i => i.2) hT']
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
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affF a b) w = (affF a b i)^[n] := fun h => by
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

end ToE.RatFuncAffine
