import AffineCriterion
import Mathlib.Analysis.Complex.Basic

/-!
# Robust affine maps of the non-real subfields of ℂ (G11)

G11, the class the owner chose on 18 December 2026 (ℚ(i), countable fields with no Archimedean
order). `ArchAffine` decided the subfields of ℝ. This module decides every subfield of ℂ that
contains a non-real number: ℚ(i), every imaginary number field, the algebraic numbers, ℂ.

The danger in ℚ(i) is a slope on the unit circle that is no root of unity, such as `(3 + 4i) / 5`:
its powers return arbitrarily close to any value on the circle, so no bound on `|a ^ n - A|`
holds. The geometry of ℂ settles it without one. Let `g z = A * z + B` be a word that is no iterate
of a member, and take `x = t`, `y = t + δ`. A chain of links from `g x` to `g y` needs
`g t = f^[n] (t + e)` for a member `f`, some `n` and `e ∈ {0, δ}` (`AffineCriterion.chain_ends`).
Write `f^[n] z = θ + a ^ n * (z - θ)`.

* `|a| ≠ 1`: the powers stay a fixed distance from `A` unless equal to it (`far_from_pow`),
  so `t` is bounded.
* `|a| = 1`: taking norms, `|A * t + β| = |t + γ|`. When `|A| ≠ 1` that bounds `t`; when
  `|A| = 1` it puts `t` on one real line, or `t = -γ` (`member_avoid`).
* `a = 1`: `f^[n] z = z + n * b`, so `t` lies on one real line through the offsets.

And `g = f^[n] (· + e)` for all points pins `δ` to a point or a line (`shift_avoid`). So `δ`, then
`t`, avoid finitely many lines and a disc, and the points `x + y * ζ`, for natural `x`, `y` and a
non-real `ζ` of the field, include such a choice (`exists_off_lines`).

* `covered_of_robust`, `robust_iff`: with nonzero slopes, robust is exactly covered.
* `robust_iff_all`: every slope allowed, constant maps included.
* `robust_iff_gaussian`: the criterion for ℚ(i).
-/

namespace ToE.ComplexAffine

open ToE.Composition ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion
open ToE.AffineCriterion (chain_ends)
open Function Complex ComplexConjugate

universe u

/-! ## Iterates of one member, in ℂ -/

/-- **Powers of a slope off the unit circle stay away from any other nonzero value.** -/
theorem far_from_pow (a A : ℂ) (ha : ‖a‖ ≠ 1) (hA : A ≠ 0) :
    ∃ η > 0, ∀ n : ℕ, a ^ n ≠ A → η ≤ ‖a ^ n - A‖ := by
  have fin : ∀ N : ℕ, ∃ η > 0, ∀ n < N, a ^ n ≠ A → η ≤ ‖a ^ n - A‖ := by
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
      · refine ⟨min η ‖a ^ N - A‖, lt_min hη (norm_pos_iff.2 (sub_ne_zero.2 hN)),
          fun n hn hne => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
        · exact le_trans (min_le_left _ _) (h n hn hne)
        · exact min_le_right _ _
  have hA' : 0 < ‖A‖ := norm_pos_iff.2 hA
  have tail : ∃ N : ℕ, ∀ n ≥ N, min 1 (‖A‖ / 2) ≤ ‖a ^ n - A‖ := by
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ‖A‖ / 2 by positivity) hlt
      refine ⟨N, fun n hn => ?_⟩
      have h1 : ‖a‖ ^ n ≤ ‖a‖ ^ N := pow_le_pow_of_le_one (norm_nonneg a) hlt.le hn
      have h2 : ‖a ^ n‖ < ‖A‖ / 2 := by rw [norm_pow]; linarith
      have h3 := norm_sub_norm_le A (a ^ n)
      rw [norm_sub_rev] at h3
      exact le_trans (min_le_right _ _) (by linarith)
    · obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖A‖ + 1) hgt
      refine ⟨N, fun n hn => ?_⟩
      have h1 : ‖a‖ ^ N ≤ ‖a‖ ^ n := pow_le_pow_right₀ hgt.le hn
      have h2 : ‖A‖ + 1 < ‖a ^ n‖ := by rw [norm_pow]; linarith
      have h3 := norm_sub_norm_le (a ^ n) A
      exact le_trans (min_le_left _ _) (by linarith)
  obtain ⟨N, hN⟩ := tail
  obtain ⟨η, hη, h⟩ := fin N
  refine ⟨min η (min 1 (‖A‖ / 2)), lt_min hη (lt_min one_pos (by positivity)), fun n hne => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact le_trans (min_le_left _ _) (h n hn hne)
  · exact le_trans (min_le_right _ _) (hN n hn)

theorem iter_one (b : ℂ) (n : ℕ) (z : ℂ) : (fun z : ℂ => 1 * z + b)^[n] z = z + n * b := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih]; push_cast; ring

theorem iter_fix (a b : ℂ) (ha : a ≠ 1) (n : ℕ) (z : ℂ) :
    (fun z : ℂ => a * z + b)^[n] z = b / (1 - a) + a ^ n * (z - b / (1 - a)) := by
  have h1 : (1 - a) ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have hθ : a * (b / (1 - a)) + b = b / (1 - a) := by field_simp; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, pow_succ]
    linear_combination hθ

/-- `-i` times a real number has real part zero. -/
theorem re_neg_I_mul_real (r : ℝ) : (-I * (r : ℂ)).re = 0 := by simp

/-- **Norm identity on the unit circle.** With `|A| = 1`,
`|A t + β|² - |t + γ|² = 2 Re (t (A conj β - conj γ)) + |β|² - |γ|²`. -/
theorem normSq_diff (A β γ t : ℂ) (hA : normSq A = 1) :
    normSq (A * t + β) - normSq (t + γ) =
      2 * (t * (A * conj β - conj γ)).re + normSq β - normSq γ := by
  rw [normSq_apply] at hA
  simp only [normSq_apply, mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im]
  linear_combination (t.re * t.re + t.im * t.im) * hA

/-! ## One member misses `g t` -/

/-- **A member's iterates miss `g t` once `t` is outside a disc and off one real line**, unless
some iterate composed with the shift by `e` is `g` itself. -/
theorem member_avoid (a b A B e : ℂ) (hA : A ≠ 0)
    (H : ∀ n : ℕ, ¬ ∀ t : ℂ, A * t + B = (fun z : ℂ => a * z + b)^[n] (t + e)) :
    ∃ (R : ℝ) (κ : ℂ) (c : ℝ), κ ≠ 0 ∧ ∀ t : ℂ, R < ‖t‖ → (t * κ).re ≠ c →
      ∀ n : ℕ, A * t + B ≠ (fun z : ℂ => a * z + b)^[n] (t + e) := by
  by_cases h1 : a = 1
  · subst h1
    by_cases hA1 : A = 1
    · subst hA1
      refine ⟨0, 1, 0, one_ne_zero, fun t _ _ n heq => H n fun s => ?_⟩
      rw [iter_one] at heq ⊢
      linear_combination heq
    have hA1' : A - 1 ≠ 0 := sub_ne_zero.2 hA1
    by_cases hb : b = 0
    · subst hb
      refine ⟨‖(e - B) / (A - 1)‖, 1, 0, one_ne_zero, fun t ht _ n heq => ?_⟩
      rw [iter_one] at heq
      have : t = (e - B) / (A - 1) := by
        rw [eq_div_iff hA1']; linear_combination heq
      rw [this] at ht
      exact lt_irrefl _ ht
    · have hcb : conj b ≠ 0 := (map_ne_zero _).2 hb
      refine ⟨0, (A - 1) * (-I * conj b), ((e - B) * (-I * conj b)).re,
        mul_ne_zero hA1' (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hcb),
        fun t _ hl n heq => hl ?_⟩
      rw [iter_one] at heq
      have key : t * ((A - 1) * (-I * conj b)) =
          (e - B) * (-I * conj b) + -I * ((n : ℂ) * (b * conj b)) := by
        linear_combination (-I * conj b) * heq
      rw [key, mul_conj, add_re, ← ofReal_natCast, ← ofReal_mul, re_neg_I_mul_real, add_zero]
  have hθ1 : (1 - a) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  set θ := b / (1 - a) with hθdef
  -- an iterate whose slope is `A` agrees with `g` everywhere or nowhere
  have hsame : ∀ n t, a ^ n = A → A * t + B ≠ (fun z : ℂ => a * z + b)^[n] (t + e) := by
    intro n t hp heq
    apply H n
    intro s
    rw [iter_fix a b h1] at heq ⊢
    rw [hp] at heq ⊢
    linear_combination heq
  by_cases hn1 : ‖a‖ = 1
  · set β := B - θ with hβ
    by_cases hA1 : ‖A‖ = 1
    · have hAA : A * conj A = 1 := by
        rw [mul_conj, normSq_eq_norm_sq, hA1]; simp
      have hAn : normSq A = 1 := by rw [normSq_eq_norm_sq, hA1]; norm_num
      by_cases hκ : A * conj β - conj (e - θ) = 0
      · -- `g` and the iterates differ by the same point
        refine ⟨‖e - θ‖, 1, 0, one_ne_zero, fun t ht _ n heq => ?_⟩
        by_cases hp : a ^ n = A
        · exact hsame n t hp heq
        have h' : conj A * β - (e - θ) = 0 := by
          have := congrArg conj hκ
          simpa [map_sub, map_mul] using this
        have hβA : β = A * (e - θ) := by linear_combination A * h' - β * hAA
        rw [iter_fix a b h1] at heq
        have h0 : (A - a ^ n) * (t + (e - θ)) = 0 := by
          rw [hβ] at hβA; linear_combination heq - hβA
        rcases mul_eq_zero.1 h0 with h0 | h0
        · exact hp (sub_eq_zero.1 h0).symm
        · have : t = -(e - θ) := by linear_combination h0
          rw [this, norm_neg] at ht
          exact lt_irrefl _ ht
      · refine ⟨0, A * conj β - conj (e - θ), (normSq (e - θ) - normSq β) / 2, hκ,
          fun t _ hl n heq => hl ?_⟩
        rw [iter_fix a b h1] at heq
        have hn : ‖A * t + β‖ = ‖t + (e - θ)‖ := by
          rw [show A * t + β = a ^ n * (t + (e - θ)) by rw [hβ]; linear_combination heq,
            norm_mul, norm_pow, hn1, one_pow, one_mul]
        have hsq : normSq (A * t + β) = normSq (t + (e - θ)) := by
          rw [normSq_eq_norm_sq, normSq_eq_norm_sq, hn]
        have := normSq_diff A β (e - θ) t hAn
        linarith
    · refine ⟨(‖β‖ + ‖e - θ‖) / |‖A‖ - 1|, 1, 0, one_ne_zero, fun t ht _ n heq => ?_⟩
      rw [iter_fix a b h1] at heq
      have hn : ‖A * t + β‖ = ‖t + (e - θ)‖ := by
        rw [show A * t + β = a ^ n * (t + (e - θ)) by rw [hβ]; linear_combination heq,
          norm_mul, norm_pow, hn1, one_pow, one_mul]
      have hpos : 0 < |‖A‖ - 1| := abs_pos.2 (sub_ne_zero.2 hA1)
      have hb : (‖β‖ + ‖e - θ‖) < |‖A‖ - 1| * ‖t‖ := by
        rw [div_lt_iff₀ hpos] at ht; linarith
      have t1 : ‖A * t‖ ≤ ‖A * t + β‖ + ‖β‖ := by
        have := norm_sub_le (A * t + β) β; simpa using this
      have t2 : ‖A * t + β‖ ≤ ‖A * t‖ + ‖β‖ := norm_add_le _ _
      have t3 : ‖t‖ ≤ ‖t + (e - θ)‖ + ‖e - θ‖ := by
        have := norm_sub_le (t + (e - θ)) (e - θ); simpa using this
      have t4 : ‖t + (e - θ)‖ ≤ ‖t‖ + ‖e - θ‖ := norm_add_le _ _
      rw [norm_mul] at t1 t2
      rcases lt_or_gt_of_ne hA1 with hlt | hgt
      · rw [abs_of_neg (by linarith)] at hb
        nlinarith [norm_nonneg t]
      · rw [abs_of_pos (by linarith)] at hb
        nlinarith [norm_nonneg t]
  · obtain ⟨η, hη, hfar⟩ := far_from_pow a A hn1 hA
    refine ⟨(‖A‖ * (‖θ‖ + ‖e‖) + ‖B‖ + ‖θ‖) / η + ‖e‖ + ‖θ‖, 1, 0, one_ne_zero,
      fun t ht _ n heq => ?_⟩
    by_cases hp : a ^ n = A
    · exact hsame n t hp heq
    rw [iter_fix a b h1] at heq
    have hη' := hfar n hp
    have key : (a ^ n - A) * (t + e - θ) = A * (θ - e) + B - θ := by linear_combination -heq
    have hγ : ‖A * (θ - e) + B - θ‖ ≤ ‖A‖ * (‖θ‖ + ‖e‖) + ‖B‖ + ‖θ‖ := by
      calc ‖A * (θ - e) + B - θ‖ ≤ ‖A * (θ - e) + B‖ + ‖θ‖ := norm_sub_le _ _
        _ ≤ ‖A * (θ - e)‖ + ‖B‖ + ‖θ‖ := by linarith [norm_add_le (A * (θ - e)) B]
        _ = ‖A‖ * ‖θ - e‖ + ‖B‖ + ‖θ‖ := by rw [norm_mul]
        _ ≤ ‖A‖ * (‖θ‖ + ‖e‖) + ‖B‖ + ‖θ‖ := by
          have : ‖θ - e‖ ≤ ‖θ‖ + ‖e‖ := norm_sub_le _ _
          nlinarith [norm_nonneg A]
    have hs : η * ‖t + e - θ‖ ≤ ‖A‖ * (‖θ‖ + ‖e‖) + ‖B‖ + ‖θ‖ := by
      calc η * ‖t + e - θ‖ ≤ ‖a ^ n - A‖ * ‖t + e - θ‖ :=
            mul_le_mul_of_nonneg_right hη' (norm_nonneg _)
        _ = ‖A * (θ - e) + B - θ‖ := by rw [← norm_mul, key]
        _ ≤ _ := hγ
    have hs' : ‖t + e - θ‖ ≤ (‖A‖ * (‖θ‖ + ‖e‖) + ‖B‖ + ‖θ‖) / η := by
      rw [le_div_iff₀ hη, mul_comm]; exact hs
    have ht' : ‖t‖ ≤ ‖t + e - θ‖ + ‖e‖ + ‖θ‖ := by
      have : t = (t + e - θ) - e + θ := by ring
      calc ‖t‖ = ‖(t + e - θ) - e + θ‖ := by rw [← this]
        _ ≤ ‖(t + e - θ) - e‖ + ‖θ‖ := norm_add_le _ _
        _ ≤ ‖t + e - θ‖ + ‖e‖ + ‖θ‖ := by linarith [norm_sub_le (t + e - θ) e]
    linarith

/-- **The shifts `δ` for which an iterate, shifted, is `g` lie in a disc or on one line.** -/
theorem shift_avoid (a b A B : ℂ) (hA : A ≠ 0) :
    ∃ (R : ℝ) (κ : ℂ) (c : ℝ), κ ≠ 0 ∧ ∀ δ : ℂ, R < ‖δ‖ → (δ * κ).re ≠ c →
      ∀ n : ℕ, ¬ ∀ t : ℂ, A * t + B = (fun z : ℂ => a * z + b)^[n] (t + δ) := by
  by_cases h1 : a = 1
  · subst h1
    by_cases hb : b = 0
    · subst hb
      refine ⟨‖B‖, 1, 0, one_ne_zero, fun δ hδ _ n h => ?_⟩
      have h0 := h 0
      rw [iter_one] at h0
      have : δ = B := by linear_combination -h0
      rw [this] at hδ
      exact lt_irrefl _ hδ
    · refine ⟨0, -I * conj b, (B * (-I * conj b)).re,
        mul_ne_zero (neg_ne_zero.2 I_ne_zero) ((map_ne_zero _).2 hb), fun δ _ hl n h => hl ?_⟩
      have h0 := h 0
      rw [iter_one] at h0
      have key : δ * (-I * conj b) = B * (-I * conj b) - -I * ((n : ℂ) * (b * conj b)) := by
        linear_combination -(-I * conj b) * h0
      rw [key, mul_conj, sub_re, ← ofReal_natCast, ← ofReal_mul, re_neg_I_mul_real, sub_zero]
  · set θ := b / (1 - a) with hθdef
    refine ⟨‖θ + (B - θ) / A‖, 1, 0, one_ne_zero, fun δ hδ _ n h => ?_⟩
    have h0 := h 0
    have h1' := h 1
    rw [iter_fix a b h1] at h0 h1'
    have hAn : A = a ^ n := by linear_combination h1' - h0
    have h2 : A * (δ - θ) = B - θ := by rw [hAn]; linear_combination -h0
    have : δ = θ + (B - θ) / A := by
      rw [← h2, mul_div_cancel_left₀ _ hA]; ring
    rw [this] at hδ
    exact lt_irrefl _ hδ

/-! ## Points off finitely many lines -/

/-- **Points `x + y ζ` avoid any finitely many real lines and any disc.** -/
theorem exists_off_lines (ζ : ℂ) (hζ : ζ.im ≠ 0) (R : ℝ) {J : Type*} [Fintype J] (κ : J → ℂ)
    (c : J → ℝ) (hκ : ∀ j, κ j ≠ 0) :
    ∃ x y : ℕ, R < ‖(x : ℂ) + y * ζ‖ ∧ ∀ j, (((x : ℂ) + y * ζ) * κ j).re ≠ c j := by
  classical
  have hre : ∀ (n : ℕ) (w : ℂ), ((n : ℂ) * w).re = n * w.re := by intro n w; simp
  have hlin : ∀ (x y : ℕ) j, (((x : ℂ) + y * ζ) * κ j).re = x * (κ j).re + y * (ζ * κ j).re := by
    intro x y j
    rw [add_mul, mul_assoc, add_re, hre, hre]
  have hq : ∀ j, (κ j).re = 0 → (ζ * κ j).re ≠ 0 := by
    intro j h0 hq
    apply hκ j
    have him : (κ j).im ≠ 0 := fun hi => hκ j (Complex.ext h0 hi)
    rw [mul_re, h0, mul_zero, zero_sub, neg_eq_zero] at hq
    exact absurd (mul_eq_zero.1 hq) (by tauto)
  -- choose `y` off the lines with no `x` term
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image fun j => ⌊c j / (ζ * κ j).re⌋₊)
  have hy' : ∀ j, (κ j).re = 0 → (y : ℝ) * (ζ * κ j).re ≠ c j := by
    intro j h0 heq
    apply hy
    refine Finset.mem_image.2 ⟨j, Finset.mem_univ _, ?_⟩
    rw [← heq, mul_div_cancel_right₀ _ (hq j h0), Nat.floor_natCast]
  -- then `x` large and off the remaining lines
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset
    ((Finset.univ.image fun j => ⌊(c j - y * (ζ * κ j).re) / (κ j).re⌋₊) ∪
      Finset.range (⌈R + y * ‖ζ‖⌉₊ + 1))
  rw [Finset.mem_union, not_or, Finset.mem_range, not_lt] at hx
  refine ⟨x, y, ?_, fun j => ?_⟩
  · have h1 : (⌈R + y * ‖ζ‖⌉₊ : ℝ) + 1 ≤ x := by exact_mod_cast hx.2
    have h2 : R + y * ‖ζ‖ ≤ ⌈R + y * ‖ζ‖⌉₊ := Nat.le_ceil _
    have h3 : ‖(x : ℂ)‖ ≤ ‖(x : ℂ) + y * ζ‖ + ‖(y : ℂ) * ζ‖ := by
      have := norm_sub_le ((x : ℂ) + y * ζ) (y * ζ); simpa using this
    rw [norm_natCast, norm_mul, norm_natCast] at h3
    linarith
  · rw [hlin]
    by_cases h0 : (κ j).re = 0
    · rw [h0, mul_zero, zero_add]; exact hy' j h0
    · intro heq
      apply hx.1
      refine Finset.mem_image.2 ⟨j, Finset.mem_univ _, ?_⟩
      rw [show c j - y * (ζ * κ j).re = x * (κ j).re by linarith, mul_div_cancel_right₀ _ h0,
        Nat.floor_natCast]

/-! ## Affine maps of a subfield of ℂ -/

variable {ι : Type*} {S : Subfield ℂ}

/-- Affine maps of a subfield `S` of ℂ with slopes `a` and offsets `b` in `S`. -/
noncomputable def affS (a b : ι → S) : ι → S → S := fun i z => a i * z + b i

/-- **A word is affine, with nonzero slope when every slope is nonzero.** -/
theorem run_affS {a b : ι → S} (ha : ∀ i, a i ≠ 0) (w : List ι) :
    ∃ A B : S, A ≠ 0 ∧ ∀ z, run (affS a b) w z = A * z + B := by
  induction w with
  | nil => exact ⟨1, 0, one_ne_zero, fun z => by simp [run]⟩
  | cons i w ih =>
    obtain ⟨A, B, hA, h⟩ := ih
    refine ⟨A * a i, A * b i + B, mul_ne_zero hA (ha i), fun z => ?_⟩
    rw [run_cons, h]
    simp only [affS]
    ring

theorem coe_iterate (a b : ι → S) (i : ι) (n : ℕ) (z : S) :
    (((affS a b i)^[n] z : S) : ℂ) = (fun z : ℂ => (a i : ℂ) * z + b i)^[n] (z : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; simp [affS]

/-- **With nonzero slopes, a robust affine family of a non-real subfield of ℂ is covered.** -/
theorem covered_of_robust [Fintype ι] (hS : ∃ ζ ∈ S, ζ.im ≠ 0) {a b : ι → S}
    (ha : ∀ i, a i ≠ 0) (hR : Robust.{u} (affS a b)) : Covered (affS a b) := by
  classical
  obtain ⟨ζ, hζS, hζ⟩ := hS
  intro w
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨A, B, hA, hw⟩ := run_affS (b := b) ha w
  have hA' : (A : ℂ) ≠ 0 := fun h => hA (by exact_mod_cast h)
  have hw' : ∀ z : S, ((run (affS a b) w z : S) : ℂ) = (A : ℂ) * z + B := fun z => by
    rw [hw]; push_cast; rfl
  have mem : ∀ x y : ℕ, (x : ℂ) + y * ζ ∈ S := fun x y =>
    S.add_mem (natCast_mem S x) (S.mul_mem (natCast_mem S y) hζS)
  have H0 : ∀ i n, ¬ ∀ t : ℂ, (A : ℂ) * t + B =
      (fun z : ℂ => (a i : ℂ) * z + b i)^[n] (t + 0) := by
    intro i n h
    apply hno i n
    funext z
    apply Subtype.ext
    rw [hw', coe_iterate]
    have := h z
    rwa [add_zero] at this
  -- the shift `δ`
  choose Rδ κδ cδ hκδ hδm using fun i => shift_avoid (a i : ℂ) (b i) A B hA'
  obtain ⟨xδ, yδ, hδn, hδl⟩ := exists_off_lines ζ hζ (∑ i, |Rδ i|) κδ cδ hκδ
  set δ : ℂ := (xδ : ℂ) + yδ * ζ with hδdef
  have hsum : ∀ {J : Type _} [Fintype J] (R : J → ℝ) j, R j ≤ ∑ j, |R j| := fun R j =>
    le_trans (le_abs_self _)
      (Finset.single_le_sum (f := fun j => |R j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have Hδ : ∀ i n, ¬ ∀ t : ℂ, (A : ℂ) * t + B =
      (fun z : ℂ => (a i : ℂ) * z + b i)^[n] (t + δ) := fun i =>
    hδm i δ (lt_of_le_of_lt (hsum Rδ i) hδn) (hδl i)
  have hδ0 : δ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hδn
    exact absurd hδn (not_lt.2 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  -- the point `t`
  let E : Bool → ℂ := fun e => if e then δ else 0
  have HE : ∀ (p : ι × Bool) n, ¬ ∀ t : ℂ, (A : ℂ) * t + B =
      (fun z : ℂ => (a p.1 : ℂ) * z + b p.1)^[n] (t + E p.2) := by
    rintro ⟨i, _ | _⟩
    · exact H0 i
    · exact Hδ i
  choose Rt κt ct hκt htm using fun p : ι × Bool =>
    member_avoid (a p.1 : ℂ) (b p.1) A B (E p.2) hA' (HE p)
  obtain ⟨xt, yt, htn, htl⟩ := exists_off_lines ζ hζ (∑ p, |Rt p|) κt ct hκt
  set t : ℂ := (xt : ℂ) + yt * ζ with htdef
  have miss : ∀ i e n, (A : ℂ) * t + B ≠
      (fun z : ℂ => (a i : ℂ) * z + b i)^[n] (t + E e) := fun i e =>
    htm (i, e) t (lt_of_le_of_lt (hsum Rt (i, e)) htn) (htl (i, e))
  let T : S := ⟨t, mem xt yt⟩
  let Δ : S := ⟨δ, mem xδ yδ⟩
  rcases chain_ends (connected_of_robust hR T (T + Δ) w) with heq | ⟨⟨i, n, h | h⟩, -⟩
  · rw [hw, hw] at heq
    have h0 : A * Δ = 0 := by linear_combination -heq
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact hA h0
    · exact hδ0 (congrArg Subtype.val h0)
  · have h' := congrArg Subtype.val h
    rw [hw', coe_iterate] at h'
    exact miss i false n (by simpa [E] using h')
  · have h' := congrArg Subtype.val h
    rw [hw', coe_iterate] at h'
    exact miss i true n (by simpa [E] using h')

/-- **Robust affine maps of a non-real subfield of ℂ, nonzero slopes.** A finite family is robust
exactly when it is covered: every word is an iterate of one member. -/
theorem robust_iff [Fintype ι] (hS : ∃ ζ ∈ S, ζ.im ≠ 0) {a : ι → S} (b : ι → S)
    (ha : ∀ i, a i ≠ 0) : Robust.{u} (affS a b) ↔ Covered (affS a b) :=
  ⟨covered_of_robust hS ha, robust_of_cover⟩

/-! ## Constant maps included -/

/-- The non-constant part: the members with nonzero slope. -/
noncomputable abbrev sub (a b : ι → S) : {i // a i ≠ 0} → S → S := affS (fun i => a i.1) (fun i => b i.1)

/-- **A word through a constant member sends `x` and `y` to the same value.** -/
theorem run_eq_of_const {a b : ι → S} {w : List ι} (h : ∃ i ∈ w, a i = 0) (x y : S) :
    run (affS a b) w x = run (affS a b) w y := by
  induction w generalizing x y with
  | nil => simp at h
  | cons i w ih =>
    rw [run_cons, run_cons]
    by_cases hi : a i = 0
    · simp [affS, hi]
    · obtain ⟨j, hj, hj0⟩ := h
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact absurd hj0 hi
      · exact ih ⟨j, hj', hj0⟩ _ _

theorem run_sub (a b : ι → S) (w : List {i // a i ≠ 0}) (z : S) :
    run (sub a b) w z = run (affS a b) (w.map Subtype.val) z := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih => rw [run_cons, ih]; rfl

theorem lift {a : ι → S} (w : List ι) (h : ∀ i ∈ w, a i ≠ 0) :
    ∃ w' : List {i // a i ≠ 0}, w'.map Subtype.val = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons i w ih =>
    obtain ⟨w', hw'⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨⟨i, h i (by simp)⟩ :: w', by simp [hw']⟩

theorem chain_to_sub {a b : ι → S} (i₀ : {i // a i ≠ 0}) {x y u v : S}
    (h : Relation.EqvGen (Link (affS a b) x y) u v) :
    Relation.EqvGen (Link (sub a b) x y) u v := by
  induction h with
  | rel _ _ hl =>
    obtain ⟨i, n, rfl, rfl⟩ := hl
    by_cases hi : a i ≠ 0
    · exact Relation.EqvGen.rel _ _ ⟨⟨i, hi⟩, n, rfl, rfl⟩
    · cases n with
      | zero => exact Relation.EqvGen.rel _ _ ⟨i₀, 0, rfl, rfl⟩
      | succ n =>
        have : (affS a b i)^[n + 1] x = (affS a b i)^[n + 1] y := by
          rw [iterate_succ_apply, iterate_succ_apply]
          congr 1
          simp [affS, show a i = 0 from not_not.1 hi]
        rw [this]
        exact Relation.EqvGen.refl _
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

theorem chain_of_sub {a b : ι → S} {x y u v : S}
    (h : Relation.EqvGen (Link (sub a b) x y) u v) :
    Relation.EqvGen (Link (affS a b) x y) u v := by
  induction h with
  | rel _ _ hl =>
    obtain ⟨i, n, h1, h2⟩ := hl
    exact Relation.EqvGen.rel _ _ ⟨i.1, n, h1, h2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- **With a non-constant member, the family is robust exactly when its non-constant part is.** -/
theorem robust_iff_sub {a b : ι → S} (i₀ : {i // a i ≠ 0}) :
    Robust.{u} (affS a b) ↔ Robust.{u} (sub a b) := by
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

/-- **Robust affine maps of a non-real subfield of ℂ, every slope allowed.** A finite family is
robust exactly when it is nonempty with every member constant, or every word avoiding constant
members is an iterate of one non-constant member. -/
theorem robust_iff_all [Fintype ι] (hS : ∃ ζ ∈ S, ζ.im ≠ 0) (a b : ι → S) :
    Robust.{u} (affS a b) ↔ (Nonempty ι ∧ ∀ i, a i = 0) ∨
      ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affS a b) w = (affS a b i)^[n] := by
  classical
  by_cases hne : Nonempty {i // a i ≠ 0}
  · obtain ⟨i₀⟩ := hne
    rw [robust_iff_sub i₀, robust_iff hS (a := fun i : {i // a i ≠ 0} => a i.1) _ (fun i => i.2)]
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
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affS a b) w = (affS a b i)^[n] := fun h => by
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

/-- **Robust affine maps of ℚ(i)**, the subfield of ℂ generated by `i`, by the same criterion. -/
theorem robust_iff_gaussian [Fintype ι] (a b : ι → Subfield.closure ({I} : Set ℂ)) :
    Robust.{u} (affS a b) ↔ (Nonempty ι ∧ ∀ i, a i = 0) ∨
      ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affS a b) w = (affS a b i)^[n] :=
  robust_iff_all (S := Subfield.closure ({I} : Set ℂ)) ⟨I, Subfield.subset_closure rfl, by simp⟩ a b

end ToE.ComplexAffine
