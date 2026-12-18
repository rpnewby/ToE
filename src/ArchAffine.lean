import AffineCriterion
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.Field.Subfield

/-!
# Robust affine maps of the subfields of ℝ (G11)

G11, the class the owner chose on 18 December 2026 (countable fields). Over an uncountable field
`FieldAffine` counts. A countable field leaves no room to count, so this module takes the fields
that carry an Archimedean order (up to isomorphism, the subfields of ℝ: ℚ, ℚ(√2), the real
algebraic numbers, ℝ itself) and extends the argument `RatAffineSlopes` used for ℚ.

Let `g z = A * z + B` be a word that is no iterate of a member. Take `x = t` and `y = t + δ`.
A chain of links from `g x` to `g y` would make `g x` an endpoint of a link
(`AffineCriterion.chain_ends`), so `g t = f^[n] (t + e)` for a member `f`, some `n` and
`e ∈ {0, δ}`. The field is a vector space over ℚ, and a ℚ-linear functional `φ` with `φ 1 = 1`
(`exists_unit_functional`) carries the finitely many offsets into a lattice `(1 / D) ℤ` of ℚ.
Then each member rules the equation out once `t` is far from 0 and `φ` keeps it off the lattice:

* slope 1: `f^[n] z = z + n * b`, so `φ ((1 - A) * t + e)` lies on the lattice;
* slope -1: `f^[n]` is `z ↦ z` or `z ↦ -z + b`, which bounds `t` or puts `φ δ` on the lattice;
* other slopes: the powers `a ^ n` stay a fixed distance from `A` unless equal to it
  (`far_from_pow`, which needs the Archimedean order), so `t` is bounded, or `g = f^[n]`, or
  `φ δ` is one value, put on the lattice.

`δ` and `(1 - A) * t` are rational, chosen off the lattice.

* `covered_of_robust`, `robust_iff`: with nonzero slopes, robust is exactly covered.
* `robust_iff_all`: every slope allowed, constant maps included.
* `robust_iff_subfield`: the criterion for every subfield of ℝ.

Not covered: countable fields with no Archimedean order, such as ℚ(i), where a slope like
`(3 + 4i) / 5` has powers that return arbitrarily close to any value on its circle.
-/

namespace ToE.ArchAffine

open ToE.Composition ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion
open ToE.AffineCriterion (chain_ends)
open Function

universe u

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

/-- Affine maps of an ordered field with slopes `a` and offsets `b`. -/
def affA (a b : ι → K) : ι → K → K := fun i z => a i * z + b i

omit [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] in
/-- **A word is affine, with nonzero slope when every slope is nonzero.** -/
theorem run_affA {a b : ι → K} (ha : ∀ i, a i ≠ 0) (w : List ι) :
    ∃ A B : K, A ≠ 0 ∧ ∀ z, run (affA a b) w z = A * z + B := by
  induction w with
  | nil => exact ⟨1, 0, one_ne_zero, fun z => by simp [run]⟩
  | cons i w ih =>
    obtain ⟨A, B, hA, h⟩ := ih
    refine ⟨A * a i, A * b i + B, mul_ne_zero hA (ha i), fun z => ?_⟩
    rw [run_cons, h]
    simp only [affA]
    ring

/-! ## A rational lattice for the offsets -/

/-- Membership in the lattice `(1 / D) ℤ`. -/
def InL (D : ℕ) (q : ℚ) : Prop := ∃ m : ℤ, q = m / D

theorem inL_of_den {D : ℕ} (hD : 0 < D) {q : ℚ} (h : q.den ∣ D) : InL D q := by
  obtain ⟨j, hj⟩ := h
  have hj0 : j ≠ 0 := by rintro rfl; omega
  refine ⟨q.num * j, ?_⟩
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj0
  rw [hj, eq_div_iff (by push_cast; exact mul_ne_zero hd hj')]
  push_cast
  rw [← Rat.mul_den_eq_num q]
  ring

theorem inL_sub {D : ℕ} {p q : ℚ} (hp : InL D p) (hq : InL D q) : InL D (p - q) := by
  obtain ⟨m, rfl⟩ := hp
  obtain ⟨m', rfl⟩ := hq
  exact ⟨m - m', by push_cast; ring⟩

theorem inL_nat_mul {D : ℕ} (n : ℕ) {q : ℚ} (hq : InL D q) : InL D (n * q) := by
  obtain ⟨m, rfl⟩ := hq
  exact ⟨n * m, by push_cast; ring⟩

/-- **A quarter step off the lattice.** -/
theorem not_inL_frac {D : ℕ} (hD : 0 < D) (j : ℤ) (h : ¬ (4 : ℤ) ∣ j) :
    ¬ InL D ((j : ℚ) / (4 * D)) := by
  rintro ⟨m, hm⟩
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [div_eq_div_iff (by positivity) hD'] at hm
  have h0 : ((j : ℚ) - 4 * m) * D = 0 := by linear_combination hm
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact h ⟨m, by exact_mod_cast (sub_eq_zero.1 h0)⟩
  · exact hD' h0

omit [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] in
/-- **The field is a ℚ-vector space with a functional taking `1` to `1`.** -/
theorem exists_unit_functional [CharZero K] : ∃ φ : K →ₗ[ℚ] ℚ, φ 1 = 1 :=
  Module.Projective.exists_dual_eq_one ℚ one_ne_zero

omit [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] in
theorem functional_rat [CharZero K] {φ : K →ₗ[ℚ] ℚ} (hφ : φ 1 = 1) (q : ℚ) : φ (q : K) = q := by
  rw [← Rat.smul_one_eq_cast, map_smul, hφ, smul_eq_mul, mul_one]

omit [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] in
theorem inL_comb [CharZero K] (φ : K →ₗ[ℚ] ℚ) {D : ℕ} (n : ℕ) {b B : K} (hb : InL D (φ b))
    (hB : InL D (φ B)) : InL D (φ (B - n * b)) := by
  rw [map_sub, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  exact inL_sub hB (inL_nat_mul n hb)

/-! ## Iterates of one member -/

/-- **Powers of a slope off the unit circle stay away from any other nonzero value.** -/
theorem far_from_pow (a A : K) (ha : |a| ≠ 1) (hA : A ≠ 0) :
    ∃ η > 0, ∀ n : ℕ, a ^ n ≠ A → η ≤ |a ^ n - A| := by
  have fin : ∀ N : ℕ, ∃ η > 0, ∀ n < N, a ^ n ≠ A → η ≤ |a ^ n - A| := by
    intro N
    induction N with
    | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
    | succ N ih =>
      obtain ⟨η, hη, h⟩ := ih
      by_cases hN : a ^ N = A
      · refine ⟨η, hη, fun n hn hne => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
        · exact h n hn hne
        · exact absurd hN hne
      · refine ⟨min η |a ^ N - A|, lt_min hη (abs_pos.2 (sub_ne_zero.2 hN)), fun n hn hne => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
        · exact le_trans (min_le_left _ _) (h n hn hne)
        · exact min_le_right _ _
  have hA' : 0 < |A| := abs_pos.2 hA
  have tail : ∃ N : ℕ, ∀ n ≥ N, min 1 (|A| / 2) ≤ |a ^ n - A| := by
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < |A| / 2 by positivity) hlt
      refine ⟨N, fun n hn => ?_⟩
      have h1 : |a| ^ n ≤ |a| ^ N := pow_le_pow_of_le_one (abs_nonneg a) hlt.le hn
      have h2 : |a ^ n| < |A| / 2 := by rw [abs_pow]; linarith
      have h3 := abs_sub_abs_le_abs_sub A (a ^ n)
      rw [abs_sub_comm] at h3
      exact le_trans (min_le_right _ _) (by linarith)
    · obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (|A| + 1) hgt
      refine ⟨N, fun n hn => ?_⟩
      have h1 : |a| ^ N ≤ |a| ^ n := pow_le_pow_right₀ hgt.le hn
      have h2 : |A| + 1 < |a ^ n| := by rw [abs_pow]; linarith
      have h3 := abs_sub_abs_le_abs_sub (a ^ n) A
      exact le_trans (min_le_left _ _) (by linarith)
  obtain ⟨N, hN⟩ := tail
  obtain ⟨η, hη, h⟩ := fin N
  refine ⟨min η (min 1 (|A| / 2)), lt_min hη (lt_min one_pos (by positivity)), fun n hne => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact le_trans (min_le_left _ _) (h n hn hne)
  · exact le_trans (min_le_right _ _) (hN n hn)

omit [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] in
theorem iter_one (b : K) (n : ℕ) (z : K) : (fun z : K => 1 * z + b)^[n] z = z + n * b := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih]; push_cast; ring

omit [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] in
theorem iter_neg_one (b : K) (n : ℕ) :
    (∀ z, (fun z : K => -1 * z + b)^[n] z = z) ∨ (∀ z, (fun z : K => -1 * z + b)^[n] z = -z + b) := by
  induction n with
  | zero => exact Or.inl fun z => rfl
  | succ n ih =>
    rcases ih with h | h
    · exact Or.inr fun z => by rw [iterate_succ_apply', h]; ring
    · exact Or.inl fun z => by rw [iterate_succ_apply', h]; ring

omit [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] in
theorem iter_fix (a b : K) (ha : a ≠ 1) (n : ℕ) (z : K) :
    (fun z : K => a * z + b)^[n] z = b / (1 - a) + a ^ n * (z - b / (1 - a)) := by
  have h1 : (1 - a) ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have hθ : a * (b / (1 - a)) + b = b / (1 - a) := by field_simp; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, pow_succ]
    linear_combination hθ

/-! ## One member misses `g t` -/

/-- **A member's iterates miss `g t` once `t` is large and `φ` keeps it off the lattice.** -/
theorem member_avoid (φ : K →ₗ[ℚ] ℚ) {a b A B δ : K} {D : ℕ} (hA : A ≠ 0)
    (hg : ∀ n : ℕ, ¬ ∀ z, (fun z : K => a * z + b)^[n] z = A * z + B)
    (hb : InL D (φ b)) (hB : InL D (φ B))
    (hv : a ≠ 1 → a ≠ -1 → InL D (φ ((A * (b / (1 - a)) + B - b / (1 - a)) / A)))
    (hδ : ¬ InL D (φ δ)) :
    ∃ R : K, ∀ t : K, R < |t| →
      (A ≠ 1 → ¬ InL D (φ ((1 - A) * t)) ∧ ¬ InL D (φ ((1 - A) * t + δ))) →
      ∀ (n : ℕ) (e : K), (e = 0 ∨ e = δ) → A * t + B ≠ (fun z : K => a * z + b)^[n] (t + e) := by
  by_cases h1 : a = 1
  · subst h1
    refine ⟨0, fun t _ hL n e he heq => ?_⟩
    rw [iter_one] at heq
    by_cases hA1 : A = 1
    · subst hA1
      rcases he with rfl | rfl
      · exact hg n fun z => by rw [iter_one]; linarith
      · apply hδ
        rw [show e = B - n * b by linarith]
        exact inL_comb φ n hb hB
    · obtain ⟨h0, hd⟩ := hL hA1
      rcases he with rfl | rfl
      · apply h0
        rw [show (1 - A) * t = B - n * b by linarith]
        exact inL_comb φ n hb hB
      · apply hd
        rw [show (1 - A) * t + e = B - n * b by linarith]
        exact inL_comb φ n hb hB
  by_cases h2 : a = -1
  · subst h2
    refine ⟨(|δ| + |B|) / |A - 1| + (|b| + |δ| + |B|) / |A + 1|, fun t ht _ n e he heq => ?_⟩
    have he' : |e| ≤ |δ| := by rcases he with rfl | rfl <;> simp
    have hp1 : 0 ≤ (|δ| + |B|) / |A - 1| := by positivity
    have hp2 : 0 ≤ (|b| + |δ| + |B|) / |A + 1| := by positivity
    rcases iter_neg_one b n with hf | hf
    · rw [hf] at heq
      by_cases hA1 : A = 1
      · subst hA1
        rcases he with rfl | rfl
        · exact hg n fun z => by rw [hf]; linarith
        · exact hδ (by rw [show e = B by linarith]; exact hB)
      · have hne : 0 < |A - 1| := abs_pos.2 (sub_ne_zero.2 hA1)
        have hm : (A - 1) * t = e - B := by linarith
        have hb1 : |t| * |A - 1| ≤ |δ| + |B| := by
          rw [← abs_mul, mul_comm, hm]
          exact le_trans (abs_sub _ _) (by linarith)
        have : |t| ≤ (|δ| + |B|) / |A - 1| := by rw [le_div_iff₀ hne]; exact hb1
        linarith
    · rw [hf] at heq
      by_cases hA1 : A = -1
      · subst hA1
        rcases he with rfl | rfl
        · exact hg n fun z => by rw [hf]; linarith
        · exact hδ (by rw [show e = b - B by linarith, map_sub]; exact inL_sub hb hB)
      · have hne : 0 < |A + 1| := abs_pos.2 (fun h => hA1 (by linarith))
        have hm : (A + 1) * t = b - e - B := by linarith
        have hb1 : |t| * |A + 1| ≤ |b| + |δ| + |B| := by
          rw [← abs_mul, mul_comm, hm]
          calc |b - e - B| ≤ |b - e| + |B| := abs_sub _ _
            _ ≤ |b| + |e| + |B| := by linarith [abs_sub b e]
            _ ≤ |b| + |δ| + |B| := by linarith
        have : |t| ≤ (|b| + |δ| + |B|) / |A + 1| := by rw [le_div_iff₀ hne]; exact hb1
        linarith
  · have habs : |a| ≠ 1 := by
      intro h
      rcases (abs_eq zero_le_one).1 h with h | h
      · exact h1 h
      · exact h2 h
    obtain ⟨η, hη, hfar⟩ := far_from_pow a A habs hA
    set θ := b / (1 - a) with hθdef
    refine ⟨(|A| * (|θ| + |δ|) + |B| + |θ|) / η + |δ| + |θ|, fun t ht _ n e he heq => ?_⟩
    have he' : |e| ≤ |δ| := by rcases he with rfl | rfl <;> simp
    rw [iter_fix a b h1] at heq
    by_cases hp : a ^ n = A
    · rw [hp] at heq
      rcases he with rfl | rfl
      · exact hg n fun z => by rw [iter_fix a b h1, hp]; linear_combination -heq
      · apply hδ
        have hAe : e * A = A * θ + B - θ := by linear_combination -heq
        rw [show e = (A * θ + B - θ) / A by rw [eq_div_iff hA]; exact hAe]
        exact hv h1 h2
    · have hη' := hfar n hp
      have key : (a ^ n - A) * (t + e - θ) = A * (θ - e) + B - θ := by linear_combination -heq
      have hγ : |A * (θ - e) + B - θ| ≤ |A| * (|θ| + |δ|) + |B| + |θ| := by
        calc |A * (θ - e) + B - θ| ≤ |A * (θ - e) + B| + |θ| := abs_sub _ _
          _ ≤ |A * (θ - e)| + |B| + |θ| := by linarith [abs_add_le (A * (θ - e)) B]
          _ = |A| * |θ - e| + |B| + |θ| := by rw [abs_mul]
          _ ≤ |A| * (|θ| + |δ|) + |B| + |θ| := by
            have : |θ - e| ≤ |θ| + |δ| := le_trans (abs_sub _ _) (by linarith)
            nlinarith [abs_nonneg A]
      have hs : η * |t + e - θ| ≤ |A| * (|θ| + |δ|) + |B| + |θ| := by
        calc η * |t + e - θ| ≤ |a ^ n - A| * |t + e - θ| :=
              mul_le_mul_of_nonneg_right hη' (abs_nonneg _)
          _ = |A * (θ - e) + B - θ| := by rw [← abs_mul, key]
          _ ≤ _ := hγ
      have hs' : |t + e - θ| ≤ (|A| * (|θ| + |δ|) + |B| + |θ|) / η := by
        rw [le_div_iff₀ hη, mul_comm]; exact hs
      have ht' : |t| ≤ |t + e - θ| + |e| + |θ| := by
        have : t = (t + e - θ) - e + θ := by ring
        calc |t| = |(t + e - θ) - e + θ| := by rw [← this]
          _ ≤ |(t + e - θ) - e| + |θ| := abs_add_le _ _
          _ ≤ |t + e - θ| + |e| + |θ| := by linarith [abs_sub (t + e - θ) e]
      linarith

/-! ## Robust is covered -/

/-- **With nonzero slopes, a robust affine family of an Archimedean field is covered.** -/
theorem covered_of_robust [Fintype ι] {a b : ι → K} (ha : ∀ i, a i ≠ 0)
    (hR : Robust.{u} (affA a b)) : Covered (affA a b) := by
  classical
  intro w
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨A, B, hA, hw⟩ := run_affA (b := b) ha w
  have hg : ∀ i n, ¬ ∀ z, (fun z : K => a i * z + b i)^[n] z = A * z + B := fun i n h =>
    hno i n (funext fun z => by rw [hw]; exact (h z).symm)
  obtain ⟨φ, hφ⟩ := exists_unit_functional (K := K)
  -- the lattice
  set v : ι → K := fun i => (A * (b i / (1 - a i)) + B - b i / (1 - a i)) / A with hvdef
  set D : ℕ := (φ B).den * ((∏ i, (φ (b i)).den) * ∏ i, (φ (v i)).den) with hDdef
  have hD : 0 < D := Nat.mul_pos (φ B).den_pos (Nat.mul_pos
    (Finset.prod_pos fun i _ => (φ (b i)).den_pos) (Finset.prod_pos fun i _ => (φ (v i)).den_pos))
  have hB : InL D (φ B) := inL_of_den hD (dvd_mul_right _ _)
  have hb : ∀ i, InL D (φ (b i)) := fun i => inL_of_den hD (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => (φ (b i)).den) (Finset.mem_univ i)) _) _)
  have hv : ∀ i, InL D (φ (v i)) := fun i => inL_of_den hD (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i => (φ (v i)).den) (Finset.mem_univ i)) _) _)
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  set q : ℚ := ((2 : ℤ) : ℚ) / (4 * D) with hqdef
  set δ : K := (q : K) with hδdef
  have hδ : ¬ InL D (φ δ) := by rw [hδdef, functional_rat hφ]; exact not_inL_frac hD 2 (by decide)
  have hδ0 : δ ≠ 0 := by
    rw [hδdef]
    exact Rat.cast_ne_zero.2 (by rw [hqdef]; positivity)
  choose R hRm using fun i => member_avoid φ (a := a i) (b := b i) (δ := δ) hA (hg i) (hb i) hB
    (fun _ _ => hv i) hδ
  set Rt : K := ∑ i, |R i| with hRt
  have hRi : ∀ i, R i ≤ Rt := fun i => le_trans (le_abs_self _)
    (Finset.single_le_sum (f := fun i => |R i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  -- the point t
  obtain ⟨t, ht, hL⟩ : ∃ t : K, Rt < |t| ∧
      (A ≠ 1 → ¬ InL D (φ ((1 - A) * t)) ∧ ¬ InL D (φ ((1 - A) * t + δ))) := by
    by_cases hA1 : A = 1
    · obtain ⟨m, hm⟩ := exists_nat_gt Rt
      refine ⟨m, ?_, fun h => absurd hA1 h⟩
      rw [Nat.abs_cast]; exact hm
    · have h1A : (1 - A) ≠ 0 := sub_ne_zero.2 (Ne.symm hA1)
      have hpos : 0 < |1 - A| := abs_pos.2 h1A
      obtain ⟨m, hm⟩ := exists_nat_gt (Rt * |1 - A| * (4 * D))
      set s : ℚ := ((4 * m + 1 : ℤ) : ℚ) / (4 * D) with hsdef
      have hs0 : (0 : K) < (s : K) := by
        rw [hsdef]; push_cast; positivity
      refine ⟨(s : K) / (1 - A), ?_, fun _ => ⟨?_, ?_⟩⟩
      · rw [abs_div, abs_of_pos hs0, lt_div_iff₀ hpos, hsdef]
        push_cast
        rw [lt_div_iff₀ (by positivity)]
        have : (0 : K) ≤ m := Nat.cast_nonneg m
        linarith
      · rw [show (1 - A) * ((s : K) / (1 - A)) = (s : K) by field_simp, functional_rat hφ, hsdef]
        exact not_inL_frac hD _ (by omega)
      · rw [show (1 - A) * ((s : K) / (1 - A)) + δ = ((s + q : ℚ) : K) by
            rw [hδdef]; push_cast; field_simp, functional_rat hφ,
          show s + q = ((4 * m + 3 : ℤ) : ℚ) / (4 * D) by
            rw [hsdef, hqdef]; field_simp; push_cast; ring]
        exact not_inL_frac hD _ (by omega)
  -- a chain from g t to g (t + δ) is impossible
  have hc := connected_of_robust hR t (t + δ) w
  rcases chain_ends hc with heq | ⟨⟨i, n, h | h⟩, -⟩
  · rw [hw, hw] at heq
    exact hδ0 (by
      have : A * δ = 0 := by linear_combination -heq
      exact (mul_eq_zero.1 this).resolve_left hA)
  · rw [hw] at h
    exact hRm i t (lt_of_le_of_lt (hRi i) ht) hL n 0 (Or.inl rfl) (by rw [add_zero]; exact h)
  · rw [hw] at h
    exact hRm i t (lt_of_le_of_lt (hRi i) ht) hL n δ (Or.inr rfl) h

/-- **Robust affine maps of an Archimedean field, nonzero slopes.** A finite family is robust
exactly when it is covered: every word is an iterate of one member. -/
theorem robust_iff [Fintype ι] {a : ι → K} (b : ι → K) (ha : ∀ i, a i ≠ 0) :
    Robust.{u} (affA a b) ↔ Covered (affA a b) :=
  ⟨covered_of_robust ha, robust_of_cover⟩

/-! ## Constant maps included -/

/-- The non-constant part: the members with nonzero slope. -/
abbrev sub (a b : ι → K) : {i // a i ≠ 0} → K → K := affA (fun i => a i.1) (fun i => b i.1)

omit [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] in
/-- **A word through a constant member sends `x` and `y` to the same value.** -/
theorem run_eq_of_const {a b : ι → K} {w : List ι} (h : ∃ i ∈ w, a i = 0) (x y : K) :
    run (affA a b) w x = run (affA a b) w y := by
  induction w generalizing x y with
  | nil => simp at h
  | cons i w ih =>
    rw [run_cons, run_cons]
    by_cases hi : a i = 0
    · simp [affA, hi]
    · obtain ⟨j, hj, hj0⟩ := h
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact absurd hj0 hi
      · exact ih ⟨j, hj', hj0⟩ _ _

omit [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] in
theorem run_sub (a b : ι → K) (w : List {i // a i ≠ 0}) (z : K) :
    run (sub a b) w z = run (affA a b) (w.map Subtype.val) z := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih => rw [run_cons, ih]; rfl

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] in
theorem lift [Zero K] {a : ι → K} (w : List ι) (h : ∀ i ∈ w, a i ≠ 0) :
    ∃ w' : List {i // a i ≠ 0}, w'.map Subtype.val = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons i w ih =>
    obtain ⟨w', hw'⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨⟨i, h i (by simp)⟩ :: w', by simp [hw']⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] in
theorem chain_to_sub {a b : ι → K} (i₀ : {i // a i ≠ 0}) {x y u v : K}
    (h : Relation.EqvGen (Link (affA a b) x y) u v) :
    Relation.EqvGen (Link (sub a b) x y) u v := by
  induction h with
  | rel _ _ hl =>
    obtain ⟨i, n, rfl, rfl⟩ := hl
    by_cases hi : a i ≠ 0
    · exact Relation.EqvGen.rel _ _ ⟨⟨i, hi⟩, n, rfl, rfl⟩
    · cases n with
      | zero => exact Relation.EqvGen.rel _ _ ⟨i₀, 0, rfl, rfl⟩
      | succ n =>
        have : (affA a b i)^[n + 1] x = (affA a b i)^[n + 1] y := by
          rw [iterate_succ_apply, iterate_succ_apply]
          congr 1
          simp [affA, show a i = 0 from not_not.1 hi]
        rw [this]
        exact Relation.EqvGen.refl _
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

omit [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] in
theorem chain_of_sub {a b : ι → K} {x y u v : K}
    (h : Relation.EqvGen (Link (sub a b) x y) u v) :
    Relation.EqvGen (Link (affA a b) x y) u v := by
  induction h with
  | rel _ _ hl =>
    obtain ⟨i, n, h1, h2⟩ := hl
    exact Relation.EqvGen.rel _ _ ⟨i.1, n, h1, h2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

omit [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] in
/-- **With a non-constant member, the family is robust exactly when its non-constant part is.** -/
theorem robust_iff_sub {a b : ι → K} (i₀ : {i // a i ≠ 0}) :
    Robust.{u} (affA a b) ↔ Robust.{u} (sub a b) := by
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

/-- **Robust affine maps of an Archimedean field, every slope allowed.** A finite family is
robust exactly when it is nonempty with every member constant, or every word avoiding constant
members is an iterate of one non-constant member. -/
theorem robust_iff_all [Fintype ι] (a b : ι → K) :
    Robust.{u} (affA a b) ↔ (Nonempty ι ∧ ∀ i, a i = 0) ∨
      ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affA a b) w = (affA a b i)^[n] := by
  classical
  by_cases hne : Nonempty {i // a i ≠ 0}
  · obtain ⟨i₀⟩ := hne
    rw [robust_iff_sub i₀, robust_iff (a := fun i : {i // a i ≠ 0} => a i.1) _ (fun i => i.2)]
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
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affA a b) w = (affA a b i)^[n] := fun h => by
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

/-! ## Subfields of ℝ -/

/-- Every subfield of ℝ is Archimedean in the order it inherits. -/
instance subfield_archimedean (S : Subfield ℝ) : Archimedean S :=
  ⟨fun x y hy => by
    obtain ⟨n, hn⟩ := Archimedean.arch (x : ℝ) (show (0 : ℝ) < y from hy)
    exact ⟨n, by
      show (x : ℝ) ≤ ((n • y : S) : ℝ)
      rw [show ((n • y : S) : ℝ) = n • (y : ℝ) from by simp]
      exact hn⟩⟩

/-- **Robust affine maps of a subfield of ℝ** (ℚ, ℚ(√2), the real algebraic numbers, ℝ). A finite
family is robust exactly when it is nonempty with every member constant, or every word avoiding
constant members is an iterate of one non-constant member. -/
theorem robust_iff_subfield [Fintype ι] (S : Subfield ℝ) (a b : ι → S) :
    Robust.{u} (affA a b) ↔ (Nonempty ι ∧ ∀ i, a i = 0) ∨
      ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affA a b) w = (affA a b i)^[n] :=
  robust_iff_all a b

end ToE.ArchAffine
