import AffineTranslations

/-!
# Robust affine maps of ℤ (G11)

G11, a further class the owner chose on 18 December 2026: affine maps `z ↦ a * z + b` of ℤ with
nonzero slopes. On ℕ a family is robust exactly when it contains the successor or is covered
(`AffineTranslations`). On ℤ the successor alone is not enough: its links only climb. A finite
family is robust exactly when it contains both unit translations `z ↦ z + 1` and `z ↦ z - 1`, or
is covered.

* `step_pm`, `robust_of_pm`: with both unit translations, every `u` is linked to `u + (y - x)`,
  so every word's images are joined.
* `classify`: an iterate `z ↦ p * z + c` of a member is a translation (`p = 1`, with `c ≥ 0` or a
  nonnegative multiple of `-s` for some `s ≥ 2`, when `z ↦ z - 1` is absent) or has `p ≠ 1` and
  `|c| ≤ |b| * |p|`.
* `cut_up`, `cut_down`, `cut_one`: the arithmetic of the cut, for slopes `A ≥ 2`, `A ≤ -1` and
  `A = 1`. A link that crosses the cut has the slope and offset of the word.
* `covered_of_robust_noneg`: without `z ↦ z - 1`, robust families are covered. For a word
  `g z = A * z + B` that is no iterate of a member, take `x` far from 0 on the side where the
  translations by positive amounts leave no links (below `x` when `A ≥ 2`, the far side of 0
  otherwise), with residues modulo the product `L` of the offsets that keep the translations by
  `-s`, `s ≥ 2`, from crossing. The property "same residue as the cut mod `d`, and on its near
  side" is respected by every link of `(x, x + d)` and separates `g x` from `g (x + d)`.
* `robust_neg`, `covered_neg`: conjugating by `z ↦ -z` negates the offsets and keeps both
  properties, which swaps the two unit translations.
* `robust_iff`: the criterion.

Classification for G11, affine maps of ℤ with nonzero slopes: an exact criterion for finite
families.
-/

namespace ToE.IntAffine

open ToE.Composition ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion
open ToE.AffineTranslations (iff_of_chain)
open Function

universe u

variable {ι : Type*}

/-- Affine maps of ℤ with slopes `a` and offsets `b`. -/
def affZ (a b : ι → ℤ) : ι → ℤ → ℤ := fun i z => a i * z + b i

/-- **An iterate of an affine map is affine.** -/
theorem iterate_affZ (a b : ℤ) (n : ℕ) (z : ℤ) :
    (fun z : ℤ => a * z + b)^[n] z = a ^ n * z + (fun z : ℤ => a * z + b)^[n] 0 := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih z]
    ring

/-- **A word is affine with nonzero slope.** -/
theorem run_affZ {a b : ι → ℤ} (ha : ∀ i, a i ≠ 0) (w : List ι) :
    ∃ A B : ℤ, A ≠ 0 ∧ ∀ z, run (affZ a b) w z = A * z + B := by
  induction w with
  | nil => exact ⟨1, 0, one_ne_zero, fun z => by simp [run]⟩
  | cons i w ih =>
    obtain ⟨A, B, hA, h⟩ := ih
    refine ⟨A * a i, A * b i + B, mul_ne_zero hA (ha i), fun z => ?_⟩
    rw [run_cons, h]
    simp only [affZ]
    ring

/-- Iterating a translation adds a multiple. -/
theorem iterate_tr {a b : ι → ℤ} {k : ι} (hk : a k = 1) (n : ℕ) (z : ℤ) :
    (affZ a b k)^[n] z = z + n * b k := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, ih]
    simp only [affZ, hk]
    push_cast
    ring

/-! ## Both unit translations: robust -/

/-- **With both unit translations, `u` is linked to `u + (y - x)`.** -/
theorem step_pm {a b : ι → ℤ} (hp : ∃ i, a i = 1 ∧ b i = 1) (hm : ∃ j, a j = 1 ∧ b j = -1)
    (x y u : ℤ) : Relation.EqvGen (Link (affZ a b) x y) u (u + (y - x)) := by
  obtain ⟨i, hi1, hi2⟩ := hp
  obtain ⟨j, hj1, hj2⟩ := hm
  rcases le_or_gt x u with h | h
  · refine Relation.EqvGen.rel _ _ ⟨i, (u - x).toNat, ?_, ?_⟩ <;>
      rw [iterate_tr hi1, hi2, Int.toNat_of_nonneg (by linarith)] <;> ring
  · refine Relation.EqvGen.rel _ _ ⟨j, (x - u).toNat, ?_, ?_⟩ <;>
      rw [iterate_tr hj1, hj2, Int.toNat_of_nonneg (by linarith)] <;> ring

/-- **A family with both unit translations is robust.** -/
theorem robust_of_pm {a b : ι → ℤ} (ha : ∀ i, a i ≠ 0) (hp : ∃ i, a i = 1 ∧ b i = 1)
    (hm : ∃ j, a j = 1 ∧ b j = -1) : Robust.{u} (affZ a b) := by
  rw [robust_iff_connected]
  intro x y w
  obtain ⟨A, B, -, hw⟩ := run_affZ (b := b) ha w
  rw [hw, hw]
  have chain : ∀ k : ℕ, ∀ v, Relation.EqvGen (Link (affZ a b) x y) v (v + k * (y - x)) := by
    intro k
    induction k with
    | zero => intro v; simpa using Relation.EqvGen.refl v
    | succ k ih =>
      intro v
      refine (ih v).trans _ _ _ ?_
      have := step_pm hp hm x y (v + k * (y - x))
      rwa [show v + ↑k * (y - x) + (y - x) = v + ↑(k + 1) * (y - x) by push_cast; ring] at this
  rcases le_or_gt 0 A with hA | hA
  · have e : A * x + B + (A.toNat : ℤ) * (y - x) = A * y + B := by
      rw [Int.toNat_of_nonneg hA]; ring
    rw [← e]
    exact chain _ _
  · have e : A * y + B + ((-A).toNat : ℤ) * (y - x) = A * x + B := by
      rw [Int.toNat_of_nonneg (by linarith)]; ring
    have := chain (-A).toNat (A * y + B)
    rw [e] at this
    exact this.symm

/-! ## Iterates of one member -/

/-- **An iterate is a translation or has a bounded offset.** -/
theorem classify (a b : ℤ) (ha : a ≠ 0) (hs : ¬ (a = 1 ∧ b = -1)) (n : ℕ) :
    a ^ n ≠ 0 ∧ ((a ^ n = 1 ∧ (0 ≤ (fun z : ℤ => a * z + b)^[n] 0 ∨
      (2 ≤ |b| ∧ ∃ m : ℤ, 0 ≤ m ∧ (fun z : ℤ => a * z + b)^[n] 0 = -(m * |b|)))) ∨
      (a ^ n ≠ 1 ∧ |(fun z : ℤ => a * z + b)^[n] 0| ≤ |b| * |a ^ n|)) := by
  refine ⟨pow_ne_zero _ ha, ?_⟩
  have hcase : a = 1 ∨ a = -1 ∨ 2 ≤ |a| := by
    rcases le_or_gt 0 a with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  rcases hcase with rfl | rfl | ha2
  · have hit : (fun z : ℤ => 1 * z + b)^[n] 0 = n * b := by
      induction n with
      | zero => simp
      | succ n ih => rw [iterate_succ_apply', ih]; push_cast; ring
    left
    refine ⟨one_pow n, ?_⟩
    rw [hit]
    rcases le_or_gt 0 b with hb | hb
    · exact Or.inl (mul_nonneg (Nat.cast_nonneg n) hb)
    · have : b ≠ -1 := fun h => hs ⟨rfl, h⟩
      refine Or.inr ⟨by rw [abs_of_neg hb]; omega, n, Nat.cast_nonneg _, ?_⟩
      rw [abs_of_neg hb]; ring
  · have hit : ∀ k : ℕ, (fun z : ℤ => -1 * z + b)^[2 * k] 0 = 0 ∧
        (fun z : ℤ => -1 * z + b)^[2 * k + 1] 0 = b := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        have e2 : 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 := by ring
        refine ⟨?_, ?_⟩
        · rw [e1, iterate_succ_apply', ih.2]; ring
        · rw [e2, iterate_succ_apply', iterate_succ_apply', ih.2]; ring
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · left
      refine ⟨by rw [pow_mul]; simp, Or.inl (by rw [(hit k).1])⟩
    · right
      refine ⟨by rw [pow_succ, pow_mul]; simp, ?_⟩
      rw [(hit k).2, pow_succ, pow_mul]
      simp
  · have hb : ∀ n : ℕ, |(fun z : ℤ => a * z + b)^[n] 0| ≤ |b| * (|a| ^ n - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply']
        have hab : |a * (fun z : ℤ => a * z + b)^[n] 0 + b| ≤
            |a| * |(fun z : ℤ => a * z + b)^[n] 0| + |b| := by
          rw [← abs_mul]; exact abs_add_le _ _
        have h1 : |a| * |(fun z : ℤ => a * z + b)^[n] 0| ≤ |a| * (|b| * (|a| ^ n - 1)) :=
          mul_le_mul_of_nonneg_left ih (abs_nonneg a)
        have h2 : 2 * |b| ≤ |a| * |b| := mul_le_mul_of_nonneg_right ha2 (abs_nonneg b)
        rw [pow_succ]
        nlinarith [abs_nonneg b]
    rcases n with _ | n
    · left
      simp
    · right
      have hp : 2 ≤ |a ^ (n + 1)| := by
        rw [abs_pow]
        exact le_trans ha2 (le_self_pow₀ (by linarith) (by omega))
      refine ⟨fun h => by rw [h] at hp; norm_num at hp, ?_⟩
      calc |(fun z : ℤ => a * z + b)^[n + 1] 0| ≤ |b| * (|a| ^ (n + 1) - 1) := hb _
        _ ≤ |b| * |a ^ (n + 1)| := by rw [abs_pow]; nlinarith [abs_nonneg b]

/-! ## The arithmetic of the cut -/

/-- Same residue, less than `d` below: equal. -/
theorem eqK {d u K : ℤ} (h : u ≡ K [ZMOD d]) (h1 : u ≤ K) (h2 : K < u + d) : u = K := by
  have h0 := Int.eq_zero_of_abs_lt_dvd (Int.ModEq.dvd h) (by rw [abs_lt]; constructor <;> linarith)
  linarith

/-- Same residue, at most `d` above: `u + d = K`. -/
theorem eqK' {d u K : ℤ} (h : u ≡ K [ZMOD d]) (h1 : u < K) (h2 : K ≤ u + d) : u + d = K := by
  have hd : d ∣ K - u - d := by
    have := Int.ModEq.dvd h
    exact (Int.dvd_sub this (dvd_refl d))
  have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> linarith)
  linarith

/-- Same residue as `B` and close to it: equal. -/
theorem eqB {d c B : ℤ} (h : d ∣ B - c) (hc : |c| + |B| < d) : c = B := by
  have h0 := Int.eq_zero_of_abs_lt_dvd h (by
    rw [abs_lt]
    constructor <;> linarith [abs_le.1 (le_refl |c|), le_abs_self c, neg_abs_le c,
      le_abs_self B, neg_abs_le B])
  linarith

/-- The type of an iterate `z ↦ p * z + c`. -/
def Typ (L Bm p c : ℤ) : Prop :=
  (p = 1 ∧ (0 ≤ c ∨ ∃ s m : ℤ, 2 ≤ s ∧ s ∣ L ∧ 0 ≤ m ∧ c = -(m * s))) ∨
    (p ≠ 1 ∧ |c| ≤ Bm * |p|)

/-- **The cut for slope `A ≥ 2`, below `x < 0`.** -/
theorem cut_up {A B x d K L Bm p c : ℤ} (hA : 2 ≤ A) (hd : |B| + Bm * A < d) (hBm : 0 ≤ Bm)
    (hx : x + (A + 1) * (Bm + d) + |B| + 1 ≤ 0) (hK : K = A * x + B + d)
    (hxL : L ∣ x) (hres : L ∣ B + d - 1) (hp0 : p ≠ 0) (ht : Typ L Bm p c)
    (hm : p * x + c ≡ K [ZMOD d]) :
    (p * x + c ≤ K ↔ p * x + c + p * d ≤ K) ∨ (p = A ∧ c = B) := by
  have hB0 := abs_nonneg B
  have hBl := neg_abs_le B
  have hBr := le_abs_self B
  have hBmA : 0 ≤ Bm * A := by nlinarith
  have hd0 : 0 < d := by linarith
  have hS : Bm + d ≤ (A + 1) * (Bm + d) := by nlinarith
  have hS2 : Bm * A + d ≤ (A + 1) * (Bm + d) := by nlinarith
  have hxn : x + Bm + d < 0 := by linarith
  have hAx : A * x ≤ 2 * x := by nlinarith
  have hKx : K < x := by rw [hK]; linarith
  rcases ht with ⟨rfl, hc⟩ | ⟨hp1, hcb⟩
  · left
    rcases hc with hc0 | ⟨s, m, hs2, hsL, hm0, rfl⟩
    · exact iff_of_false (by linarith) (by linarith)
    · by_cases h1 : 1 * x + -(m * s) ≤ K
      · by_cases h2 : 1 * x + -(m * s) + 1 * d ≤ K
        · exact iff_of_true h1 h2
        · exfalso
          have hu := eqK hm h1 (by linarith)
          have e : (1 : ℤ) = -(m * s) - (A - 1) * x - (B + d - 1) := by rw [hK] at hu; linarith
          have hs1 : s ∣ 1 := by
            rw [e]
            exact dvd_sub (dvd_sub (dvd_mul_left s m).neg_right
              (dvd_mul_of_dvd_right (hsL.trans hxL) _)) (hsL.trans hres)
          have := Int.le_of_dvd one_pos hs1
          linarith
      · exact iff_of_false h1 (fun h => h1 (by linarith))
  · rcases lt_trichotomy p A with hlt | rfl | hgt
    · left
      have hc1 : -(Bm * |p|) ≤ c := by have := neg_abs_le c; linarith
      rcases lt_or_gt_of_ne hp0 with hpn | hpp
      · rw [abs_of_neg hpn] at hc1
        have h1 := mul_pos_of_neg_of_neg hpn (show x + Bm < 0 by linarith)
        have h2 := mul_pos_of_neg_of_neg hpn hxn
        have hK0 : K < 0 := by linarith
        exact iff_of_false (by nlinarith) (by nlinarith)
      · have hp2 : 2 ≤ p := by omega
        rw [abs_of_pos hpp] at hc1
        have h1 : (A - 1) * x ≤ p * x := mul_le_mul_of_nonpos_right (by omega) (by linarith)
        have h2 : Bm * p ≤ Bm * (A - 1) := mul_le_mul_of_nonneg_left (by omega) hBm
        have h3 : 0 < p * d := mul_pos hpp hd0
        have hu : K < p * x + c := by rw [hK]; nlinarith
        exact iff_of_false (by linarith) (by linarith)
    · right
      refine ⟨rfl, ?_⟩
      have hdv := Int.ModEq.dvd hm
      rw [hK, show p * x + B + d - (p * x + c) = (B - c) + d by ring] at hdv
      have hca : |c| ≤ Bm * p := by rwa [abs_of_pos (by linarith : (0 : ℤ) < p)] at hcb
      exact eqB ((dvd_add_left (dvd_refl d)).1 hdv) (by linarith)
    · left
      have hpp : 0 < p := by linarith
      rw [abs_of_pos hpp] at hcb
      have hc2 := (abs_le.1 hcb).2
      have h1 : p * (x + d + Bm) ≤ (A + 1) * (x + d + Bm) :=
        mul_le_mul_of_nonpos_right (by omega) (by linarith)
      have h3 : 0 < p * d := mul_pos hpp hd0
      have hu : p * x + c + p * d ≤ K := by rw [hK]; nlinarith
      exact iff_of_true (by linarith) hu

/-- **The cut for slope `A ≤ -1`, at `g x` with `x > 0`.** -/
theorem cut_down {A B x d K L Bm p c : ℤ} (hA : A ≤ -1) (hd : |B| + Bm * (-A) < d)
    (hBm : 0 ≤ Bm) (hx : (1 - A) * (Bm + d) + |B| + 1 ≤ x) (hK : K = A * x + B)
    (hxL : L ∣ x) (hres : L ∣ d - B - 1) (hp0 : p ≠ 0) (ht : Typ L Bm p c)
    (hm : p * x + c ≡ K [ZMOD d]) :
    (K ≤ p * x + c ↔ K ≤ p * x + c + p * d) ∨ (p = A ∧ c = B) := by
  have hB0 := abs_nonneg B
  have hBl := neg_abs_le B
  have hBr := le_abs_self B
  have hBmA : 0 ≤ Bm * (-A) := by nlinarith
  have hd0 : 0 < d := by linarith
  have hS : Bm + d ≤ (1 - A) * (Bm + d) := by nlinarith
  have hxp : 0 < x - Bm := by linarith
  have hAx : A * x ≤ -x := by nlinarith
  have hK0 : K < 0 := by rw [hK]; linarith
  rcases ht with ⟨rfl, hc⟩ | ⟨hp1, hcb⟩
  · left
    rcases hc with hc0 | ⟨s, m, hs2, hsL, hm0, rfl⟩
    · exact iff_of_true (by linarith) (by linarith)
    · by_cases h1 : K ≤ 1 * x + -(m * s)
      · exact iff_of_true h1 (by linarith)
      · by_cases h2 : K ≤ 1 * x + -(m * s) + 1 * d
        · exfalso
          have hu := eqK' hm (by linarith) (by linarith)
          have e : (1 : ℤ) = m * s - (1 - A) * x - (d - B - 1) := by
            rw [hK] at hu; linarith
          have hs1 : s ∣ 1 := by
            rw [e]
            exact dvd_sub (dvd_sub (dvd_mul_left s m) (dvd_mul_of_dvd_right (hsL.trans hxL) _))
              (hsL.trans hres)
          have := Int.le_of_dvd one_pos hs1
          linarith
        · exact iff_of_false h1 h2
  · rcases lt_trichotomy p A with hlt | rfl | hgt
    · left
      have hpn : p < 0 := by linarith
      rw [abs_of_neg hpn] at hcb
      have hc2 := (abs_le.1 hcb).2
      have h1 : p * (x - Bm) ≤ (A - 1) * (x - Bm) :=
        mul_le_mul_of_nonneg_right (by omega) hxp.le
      have h3 : p * d < 0 := mul_neg_of_neg_of_pos hpn hd0
      have hu : p * x + c < K := by rw [hK]; nlinarith
      exact iff_of_false (by linarith) (by linarith)
    · right
      refine ⟨rfl, ?_⟩
      have hdv := Int.ModEq.dvd hm
      rw [hK, show p * x + B - (p * x + c) = B - c by ring] at hdv
      have hca : |c| ≤ Bm * (-p) := by rwa [abs_of_neg (by linarith : p < 0)] at hcb
      exact eqB hdv (by linarith)
    · left
      have hc1 : -(Bm * |p|) ≤ c := by have := neg_abs_le c; linarith
      rcases lt_or_gt_of_ne hp0 with hpn | hpp
      · rw [abs_of_neg hpn] at hc1
        have h1 : (A + 1) * (x + d + Bm) ≤ p * (x + d + Bm) :=
          mul_le_mul_of_nonneg_right (by omega) (by linarith)
        have h3 : p * d < 0 := mul_neg_of_neg_of_pos hpn hd0
        have hu : K ≤ p * x + c + p * d := by rw [hK]; nlinarith
        exact iff_of_true (by linarith) hu
      · rw [abs_of_pos hpp] at hc1
        have h1 := mul_pos hpp hxp
        have h3 : 0 < p * d := mul_pos hpp hd0
        exact iff_of_true (by nlinarith) (by nlinarith)

/-- **The cut for slope `A = 1`, at `g x` with `x > 0`.** -/
theorem cut_one {B x d K L Bm p c : ℤ} (hd : 0 < d) (hBm : 0 ≤ Bm)
    (hx : 2 * Bm + |B| + d + 1 ≤ x) (hK : K = x + B) (hp0 : p ≠ 0) (ht : Typ L Bm p c)
    (hm : p * x + c ≡ K [ZMOD d]) :
    (p * x + c ≤ K ↔ p * x + c + p * d ≤ K) ∨ (p = 1 ∧ c = B) := by
  have hBl := neg_abs_le B
  have hBr := le_abs_self B
  rcases ht with ⟨rfl, -⟩ | ⟨hp1, hcb⟩
  · by_cases h1 : 1 * x + c ≤ K
    · by_cases h2 : 1 * x + c + 1 * d ≤ K
      · exact Or.inl (iff_of_true h1 h2)
      · right
        have hu := eqK hm h1 (by linarith)
        rw [hK] at hu
        exact ⟨rfl, by linarith⟩
    · exact Or.inl (iff_of_false h1 (fun h => h1 (by linarith)))
  · left
    have hc1 : -(Bm * |p|) ≤ c := by have := neg_abs_le c; linarith
    have hc2 : c ≤ Bm * |p| := (abs_le.1 hcb).2
    have hxp : 0 < x - Bm := by linarith
    rcases lt_or_gt_of_ne hp0 with hpn | hpp
    · rw [abs_of_neg hpn] at hc1 hc2
      have h1 : p * (x - Bm) ≤ -(x - Bm) := by nlinarith
      have h3 : p * d < 0 := mul_neg_of_neg_of_pos hpn hd
      exact iff_of_true (by rw [hK]; nlinarith) (by rw [hK]; nlinarith)
    · rw [abs_of_pos hpp] at hc1 hc2
      have hp2 : 2 ≤ p := by omega
      have h1 : 2 * (x - Bm) ≤ p * (x - Bm) := mul_le_mul_of_nonneg_right hp2 hxp.le
      have h3 : 0 < p * d := mul_pos hpp hd
      exact iff_of_false (by rw [hK]; nlinarith) (by rw [hK]; nlinarith)

/-! ## Without `z ↦ z - 1`, robust families are covered -/

/-- **Without `z ↦ z - 1`, robust affine families of ℤ are covered.** -/
theorem covered_of_robust_noneg [Fintype ι] {a b : ι → ℤ} (ha : ∀ i, a i ≠ 0)
    (hs : ∀ i, ¬ (a i = 1 ∧ b i = -1)) (hR : Robust.{u} (affZ a b)) : Covered (affZ a b) := by
  intro w
  obtain ⟨A, B, hA0, hw⟩ := run_affZ (b := b) ha w
  by_contra hno
  simp only [not_exists] at hno
  have hit : ∀ i n z, (affZ a b i)^[n] z = a i ^ n * z + (affZ a b i)^[n] 0 := fun i n z =>
    iterate_affZ (a i) (b i) n z
  have hg : ∀ i n, a i ^ n = A → (affZ a b i)^[n] 0 = B → False := fun i n hp hc =>
    hno i n (funext fun z => by rw [hw, hit, hp, hc])
  -- sizes and residues
  obtain ⟨Bm, hBm⟩ : ∃ Bm, Bm = ∑ i, |b i| := ⟨_, rfl⟩
  have hBmi : ∀ i, |b i| ≤ Bm := fun i => hBm ▸
    Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hBm0 : 0 ≤ Bm := hBm ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨L, hL⟩ : ∃ L, L = ∏ i, max 1 |b i| := ⟨_, rfl⟩
  have hL1 : 0 < L := by
    rw [hL]; exact Finset.prod_pos fun i _ => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hbL : ∀ i, 1 ≤ |b i| → |b i| ∣ L := fun i hi => by
    have := Finset.dvd_prod_of_mem (fun i => max 1 |b i|) (Finset.mem_univ i)
    rw [← hL, max_eq_right hi] at this
    exact this
  -- the type of every iterate
  have htyp : ∀ i n, a i ^ n ≠ 0 ∧ Typ L Bm (a i ^ n) ((affZ a b i)^[n] 0) := by
    intro i n
    obtain ⟨hp0, h⟩ := classify (a i) (b i) (ha i) (hs i) n
    refine ⟨hp0, ?_⟩
    rcases h with ⟨hp1, hc0 | ⟨h2, m, hm0, hc⟩⟩ | ⟨hp1, hcb⟩
    · exact Or.inl ⟨hp1, Or.inl hc0⟩
    · exact Or.inl ⟨hp1, Or.inr ⟨|b i|, m, h2, hbL i (by linarith), hm0, hc⟩⟩
    · exact Or.inr ⟨hp1, le_trans hcb (mul_le_mul_of_nonneg_right (hBmi i) (abs_nonneg _))⟩
  have hres_mod : ∀ (x d : ℤ) i n, (a i ^ n * (x + d) + (affZ a b i)^[n] 0) ≡
      (a i ^ n * x + (affZ a b i)^[n] 0) [ZMOD d] := by
    intro x d i n
    show _ % d = _ % d
    rw [show a i ^ n * (x + d) + (affZ a b i)^[n] 0 =
      a i ^ n * x + (affZ a b i)^[n] 0 + a i ^ n * d by ring, Int.add_mul_emod_self_right]
  -- the separation
  have finish : ∀ (x d : ℤ) (Q : ℤ → Prop),
      (∀ i n, (Q ((affZ a b i)^[n] x) ↔ Q ((affZ a b i)^[n] (x + d)))) →
      Q (A * x + B) → ¬ Q (A * (x + d) + B) → False := by
    intro x d Q hQ h1 h2
    have hc := connected_of_robust hR x (x + d) w
    rw [hw, hw] at hc
    exact h2 ((iff_of_chain Q (by rintro _ _ ⟨i, n, rfl, rfl⟩; exact hQ i n) hc).1 h1)
  have hBl := neg_abs_le B
  have hBr := le_abs_self B
  rcases lt_trichotomy A 1 with hAlt | hA1 | hAgt
  · -- slope at most -1
    have hA : A ≤ -1 := by
      rcases lt_or_gt_of_ne hA0 with h | h
      · omega
      · omega
    obtain ⟨D, hD⟩ : ∃ D, D = Bm * (-A) + 2 * |B| + 1 := ⟨_, rfl⟩
    have hBmA : 0 ≤ Bm * (-A) := by nlinarith
    have hLD : D ≤ L * D := le_mul_of_one_le_left (by linarith) hL1
    obtain ⟨d, hd⟩ : ∃ d, d = L * D + 1 + B := ⟨_, rfl⟩
    have hdB : |B| + Bm * (-A) < d := by linarith
    obtain ⟨X, hX⟩ : ∃ X, X = (1 - A) * (Bm + d) + |B| + 1 := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by have : 0 ≤ (1 - A) * (Bm + d) := by nlinarith
                           linarith [abs_nonneg B]
    obtain ⟨x, hx⟩ : ∃ x, x = L * X := ⟨_, rfl⟩
    have hxX : X ≤ x := hx ▸ le_mul_of_one_le_left hX0 hL1
    obtain ⟨K, hK⟩ : ∃ K, K = A * x + B := ⟨_, rfl⟩
    refine finish x d (fun v => v ≡ K [ZMOD d] → K ≤ v) ?_ (fun _ => by rw [hK]) ?_
    · intro i n
      rw [hit i n x, hit i n (x + d)]
      obtain ⟨hp0, ht⟩ := htyp i n
      have hr := hres_mod x d i n
      have hcut := fun hm => cut_down (B := B) (L := L) hA hdB hBm0 (by linarith) hK
        (hx ▸ dvd_mul_right L X) (by rw [hd]; exact ⟨D, by ring⟩) hp0 ht hm
      have e : a i ^ n * (x + d) + (affZ a b i)^[n] 0 =
          a i ^ n * x + (affZ a b i)^[n] 0 + a i ^ n * d := by ring
      constructor
      · intro hq hm2
        have hm1 := hr.symm.trans hm2
        rcases hcut hm1 with hiff | ⟨hpA, hcB⟩
        · rw [e]; exact hiff.1 (hq hm1)
        · exact (hg i n hpA hcB).elim
      · intro hq hm1
        rcases hcut hm1 with hiff | ⟨hpA, hcB⟩
        · have := hq (hr.trans hm1)
          rw [e] at this
          exact hiff.2 this
        · exact (hg i n hpA hcB).elim
    · intro hq
      have hm : A * (x + d) + B ≡ K [ZMOD d] := by
        show _ % d = _ % d
        rw [hK, show A * (x + d) + B = A * x + B + A * d by ring, Int.add_mul_emod_self_right]
      have := hq hm
      have hAd : A * d < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
      rw [hK] at this
      nlinarith
  · -- slope 1
    subst hA1
    obtain ⟨d, hd⟩ : ∃ d, d = Bm + |B| + 1 := ⟨_, rfl⟩
    have hd0 : 0 < d := by rw [hd]; linarith [abs_nonneg B]
    obtain ⟨x, hx⟩ : ∃ x, x = 2 * Bm + |B| + d + 1 := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = x + B := ⟨_, rfl⟩
    refine finish x d (fun v => v ≡ K [ZMOD d] → v ≤ K) ?_ (fun _ => by rw [hK]; linarith) ?_
    · intro i n
      rw [hit i n x, hit i n (x + d)]
      obtain ⟨hp0, ht⟩ := htyp i n
      have hr := hres_mod x d i n
      have hcut := fun hm => cut_one (L := L) hd0 hBm0 (by linarith) hK hp0 ht hm
      have e : a i ^ n * (x + d) + (affZ a b i)^[n] 0 =
          a i ^ n * x + (affZ a b i)^[n] 0 + a i ^ n * d := by ring
      constructor
      · intro hq hm2
        have hm1 := hr.symm.trans hm2
        rcases hcut hm1 with hiff | ⟨hpA, hcB⟩
        · rw [e]; exact hiff.1 (hq hm1)
        · exact (hg i n hpA hcB).elim
      · intro hq hm1
        rcases hcut hm1 with hiff | ⟨hpA, hcB⟩
        · have := hq (hr.trans hm1)
          rw [e] at this
          exact hiff.2 this
        · exact (hg i n hpA hcB).elim
    · intro hq
      have hm : 1 * (x + d) + B ≡ K [ZMOD d] := by
        show _ % d = _ % d
        rw [hK, show 1 * (x + d) + B = x + B + 1 * d by ring, Int.add_mul_emod_self_right]
      have := hq hm
      rw [hK] at this
      linarith
  · -- slope at least 2
    have hA : 2 ≤ A := by omega
    obtain ⟨D, hD⟩ : ∃ D, D = Bm * A + 2 * |B| + 1 := ⟨_, rfl⟩
    have hBmA : 0 ≤ Bm * A := by nlinarith
    have hLD : D ≤ L * D := le_mul_of_one_le_left (by linarith) hL1
    obtain ⟨d, hd⟩ : ∃ d, d = L * D + 1 - B := ⟨_, rfl⟩
    have hdB : |B| + Bm * A < d := by linarith
    obtain ⟨X, hX⟩ : ∃ X, X = (A + 1) * (Bm + d) + |B| + 1 := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by have : 0 ≤ (A + 1) * (Bm + d) := by nlinarith
                           linarith [abs_nonneg B]
    obtain ⟨x, hx⟩ : ∃ x, x = -(L * X) := ⟨_, rfl⟩
    have hxX : X ≤ L * X := le_mul_of_one_le_left hX0 hL1
    obtain ⟨K, hK⟩ : ∃ K, K = A * x + B + d := ⟨_, rfl⟩
    refine finish x d (fun v => v ≡ K [ZMOD d] → v ≤ K) ?_
      (fun _ => by rw [hK]; linarith) ?_
    · intro i n
      rw [hit i n x, hit i n (x + d)]
      obtain ⟨hp0, ht⟩ := htyp i n
      have hr := hres_mod x d i n
      have hcut := fun hm => cut_up (B := B) (L := L) hA hdB hBm0 (by linarith) hK
        (hx ▸ (dvd_mul_right L X).neg_right) (by rw [hd]; exact ⟨D, by ring⟩) hp0 ht hm
      have e : a i ^ n * (x + d) + (affZ a b i)^[n] 0 =
          a i ^ n * x + (affZ a b i)^[n] 0 + a i ^ n * d := by ring
      constructor
      · intro hq hm2
        have hm1 := hr.symm.trans hm2
        rcases hcut hm1 with hiff | ⟨hpA, hcB⟩
        · rw [e]; exact hiff.1 (hq hm1)
        · exact (hg i n hpA hcB).elim
      · intro hq hm1
        rcases hcut hm1 with hiff | ⟨hpA, hcB⟩
        · have := hq (hr.trans hm1)
          rw [e] at this
          exact hiff.2 this
        · exact (hg i n hpA hcB).elim
    · intro hq
      have hm : A * (x + d) + B ≡ K [ZMOD d] := by
        show _ % d = _ % d
        rw [hK, show A * (x + d) + B = A * x + B + d + (A - 1) * d by ring,
          Int.add_mul_emod_self_right]
      have := hq hm
      have hAd : d < A * d := by nlinarith
      rw [hK] at this
      nlinarith

/-! ## Conjugating by `z ↦ -z` -/

theorem neg_iterate (a b : ℤ) (n : ℕ) (z : ℤ) :
    (fun z : ℤ => a * z + -b)^[n] z = -((fun z : ℤ => a * z + b)^[n] (-z)) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply, ih]
    congr 2
    ring

theorem run_neg (a b : ι → ℤ) (w : List ι) (z : ℤ) :
    run (affZ a fun i => -b i) w z = -(run (affZ a b) w (-z)) := by
  induction w generalizing z with
  | nil => simp [run]
  | cons i w ih =>
    rw [run_cons, run_cons, ih]
    congr 2
    simp only [affZ]
    ring

theorem chain_neg {a b : ι → ℤ} {x y u v : ℤ}
    (h : Relation.EqvGen (Link (affZ a b) (-x) (-y)) u v) :
    Relation.EqvGen (Link (affZ a fun i => -b i) x y) (-u) (-v) := by
  induction h with
  | rel _ _ hl =>
    obtain ⟨i, n, rfl, rfl⟩ := hl
    refine Relation.EqvGen.rel _ _ ⟨i, n, ?_, ?_⟩
    · exact (neg_iterate (a i) (b i) n x).symm
    · exact (neg_iterate (a i) (b i) n y).symm
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

theorem robust_neg_of (a b : ι → ℤ) (h : Robust.{u} (affZ a b)) :
    Robust.{u} (affZ a fun i => -b i) := by
  rw [robust_iff_connected] at h ⊢
  intro x y w
  rw [run_neg, run_neg]
  exact chain_neg (h (-x) (-y) w)

/-- **Negating the offsets keeps robustness.** -/
theorem robust_neg (a b : ι → ℤ) :
    Robust.{u} (affZ a b) ↔ Robust.{u} (affZ a fun i => -b i) := by
  refine ⟨robust_neg_of a b, fun h => ?_⟩
  have := robust_neg_of a (fun i => -b i) h
  simpa using this

/-- **Negating the offsets keeps coverage.** -/
theorem covered_neg (a b : ι → ℤ) (h : Covered (affZ a b)) :
    Covered (affZ a fun i => -b i) := by
  intro w
  obtain ⟨i, n, hn⟩ := h w
  refine ⟨i, n, funext fun z => ?_⟩
  rw [run_neg, hn]
  exact (neg_iterate (a i) (b i) n z).symm

/-! ## The criterion -/

/-- **Robust affine maps of ℤ.** A finite family with nonzero slopes is robust exactly when it
contains both unit translations or is covered. -/
theorem robust_iff [Fintype ι] (a b : ι → ℤ) (ha : ∀ i, a i ≠ 0) :
    Robust.{u} (affZ a b) ↔
      ((∃ i, a i = 1 ∧ b i = 1) ∧ (∃ j, a j = 1 ∧ b j = -1)) ∨ Covered (affZ a b) := by
  constructor
  · intro hR
    by_cases hp : ∃ i, a i = 1 ∧ b i = 1
    · by_cases hm : ∃ j, a j = 1 ∧ b j = -1
      · exact Or.inl ⟨hp, hm⟩
      · exact Or.inr (covered_of_robust_noneg ha (fun i h => hm ⟨i, h⟩) hR)
    · right
      have hR' := (robust_neg a b).1 hR
      have hC := covered_of_robust_noneg (b := fun i => -b i) ha
        (fun i h => hp ⟨i, h.1, by linarith [h.2]⟩) hR'
      have := covered_neg a (fun i => -b i) hC
      simpa using this
  · rintro (⟨hp, hm⟩ | h)
    · exact robust_of_pm ha hp hm
    · exact robust_of_cover h

end ToE.IntAffine
