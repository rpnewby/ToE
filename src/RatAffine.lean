import IntAffineConstants

/-!
# Robust affine maps of ℚ with integer slopes (G11)

G11, the class the owner chose on 18 December 2026 (affine maps of ℚ). This module decides the
finite families `z ↦ a * z + b` of ℚ with integer slopes `a` and rational offsets `b`.

The lattice `(1 / (2 * D)) ℤ`, with `D` a common denominator of the offsets, is carried into itself
by every member, and on it the family is the family `z ↦ a * z + 2 * D * b` of ℤ, whose offsets
are even. Robustness passes down injective layer maps (`LayerRobustness.robust_restricts`), and
`IntAffine` shows that a robust family of ℤ with nonzero slopes and no unit translation is covered.
Two affine maps of ℚ that agree on the lattice are equal, so the family of ℚ is covered.

* `scale_intertwines`, `scale_injective`: the lattice embedding `k ↦ k / (2 * D)`.
* `covered_of_robust`: with nonzero integer slopes, a robust family of ℚ is covered.
* `robust_iff`: with nonzero integer slopes, robust is exactly covered. Unlike on ℤ, containing
  both unit translations is not enough.
* `pm_double_not_robust`: `z ↦ z + 1`, `z ↦ z - 1` and `z ↦ 2 * z` are not robust on ℚ, while on
  ℤ they are (`IntAffine.robust_of_pm`).
* `robust_iff_all`: with every integer slope allowed, constant maps included, a finite family is
  robust exactly when it is nonempty with every member constant, or every word avoiding constant
  members is an iterate of one non-constant member.

Classification for G11, affine maps of ℚ: an exact criterion for finite families with integer
slopes. Rational slopes that are not integers are not decided here.
-/

namespace ToE.RatAffine

open ToE.Composition ToE.Layering ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion
open ToE.IntAffine (affZ)
open Function

universe u

variable {ι : Type*}

/-- Affine maps of ℚ with integer slopes `a` and rational offsets `b`. -/
def affQ (a : ι → ℤ) (b : ι → ℚ) : ι → ℚ → ℚ := fun i z => (a i : ℚ) * z + b i

/-- A word of affine maps of ℚ is affine. -/
theorem run_affQ (a : ι → ℤ) (b : ι → ℚ) (w : List ι) :
    ∃ A B : ℚ, ∀ z, run (affQ a b) w z = A * z + B := by
  induction w with
  | nil => exact ⟨1, 0, fun z => by simp [run]⟩
  | cons i w ih =>
    obtain ⟨A, B, h⟩ := ih
    refine ⟨A * a i, A * b i + B, fun z => ?_⟩
    rw [run_cons, h]
    simp only [affQ]
    ring

/-- An iterate of an affine map of ℚ is affine. -/
theorem iterate_affQ (a : ι → ℤ) (b : ι → ℚ) (i : ι) (n : ℕ) :
    ∃ A B : ℚ, ∀ z, (affQ a b i)^[n] z = A * z + B := by
  obtain ⟨A, B, h⟩ := run_affQ a b (List.replicate n i)
  exact ⟨A, B, fun z => by rw [← run_replicate, h]⟩

/-- **Two affine maps of ℚ that agree at two points are equal.** -/
theorem affine_eq {f g : ℚ → ℚ} (hf : ∃ A B : ℚ, ∀ z, f z = A * z + B)
    (hg : ∃ A B : ℚ, ∀ z, g z = A * z + B) {p q : ℚ} (hpq : p ≠ q) (hp : f p = g p)
    (hq : f q = g q) : f = g := by
  obtain ⟨A, B, hf⟩ := hf
  obtain ⟨A', B', hg⟩ := hg
  rw [hf, hg] at hp hq
  have hA : A = A' := by
    have h : (A - A') * (p - q) = 0 := by linear_combination hp - hq
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd (sub_eq_zero.1 h) hpq
  have hB : B = B' := by rw [hA] at hp; linarith
  funext z
  rw [hf, hg, hA, hB]

/-! ## The lattice embedding -/

/-- A common denominator of the offsets. -/
def den (b : ι → ℚ) [Fintype ι] : ℕ := ∏ i, (b i).den

theorem den_pos (b : ι → ℚ) [Fintype ι] : 0 < den b :=
  Finset.prod_pos fun i _ => (b i).den_pos

/-- The offsets of the family on the lattice: `2 * D * b`, an even integer. -/
def off (b : ι → ℚ) [Fintype ι] (i : ι) : ℤ := 2 * ((den b / (b i).den : ℕ) : ℤ) * (b i).num

theorem off_cast (b : ι → ℚ) [Fintype ι] (i : ι) : (off b i : ℚ) = 2 * (den b : ℚ) * b i := by
  have hd : (b i).den ∣ den b := Finset.dvd_prod_of_mem (fun i => (b i).den) (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hd
  have hpos : 0 < (b i).den := (b i).den_pos
  have hk' : den b / (b i).den = k := by rw [hk]; exact Nat.mul_div_cancel_left k hpos
  simp only [off, hk']
  rw [hk]
  push_cast
  rw [← Rat.mul_den_eq_num (b i)]
  ring

/-- The lattice embedding `k ↦ k / (2 * D)`. -/
def scale (b : ι → ℚ) [Fintype ι] (k : ℤ) : ℚ := (k : ℚ) / (2 * (den b : ℚ))

theorem scale_injective (b : ι → ℚ) [Fintype ι] : Injective (scale b) := by
  intro k l h
  have hD : (2 * (den b : ℚ)) ≠ 0 := by have := den_pos b; positivity
  simp only [scale] at h
  exact_mod_cast (div_left_inj' hD).1 h

theorem scale_intertwines (a : ι → ℤ) (b : ι → ℚ) [Fintype ι] :
    Intertwines (affZ (fun i => a i) (off b)) (affQ a b) (scale b) := by
  intro i k
  have hD : (den b : ℚ) ≠ 0 := by have := den_pos b; positivity
  simp only [affZ, affQ, scale]
  push_cast
  rw [off_cast]
  field_simp

/-- The embedding carries iterates and words. -/
theorem scale_iterate (a : ι → ℤ) (b : ι → ℚ) [Fintype ι] (i : ι) (n : ℕ) (k : ℤ) :
    scale b ((affZ (fun i => a i) (off b) i)^[n] k) = (affQ a b i)^[n] (scale b k) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', scale_intertwines, ih]

theorem scale_run (a : ι → ℤ) (b : ι → ℚ) [Fintype ι] (w : List ι) (k : ℤ) :
    scale b (run (affZ (fun i => a i) (off b)) w k) = run (affQ a b) w (scale b k) := by
  induction w generalizing k with
  | nil => rfl
  | cons i w ih => rw [run_cons, run_cons, ih, scale_intertwines]

/-! ## Nonzero integer slopes -/

/-- **With nonzero integer slopes, a robust family of ℚ is covered.** -/
theorem covered_of_robust [Fintype ι] {a : ι → ℤ} {b : ι → ℚ} (ha : ∀ i, a i ≠ 0)
    (hR : Robust.{u} (affQ a b)) : Covered (affQ a b) := by
  have hZ : Robust.{u} (affZ (fun i => a i) (off b)) :=
    robust_restricts (scale_intertwines a b) (scale_injective b) hR
  have hC : Covered (affZ (fun i => a i) (off b)) := by
    rcases (IntAffine.robust_iff _ _ ha).1 hZ with ⟨⟨i, -, hi⟩, -⟩ | h
    · exfalso
      have h2 : (2 : ℤ) ∣ off b i :=
        ⟨((den b / (b i).den : ℕ) : ℤ) * (b i).num, by simp only [off]; ring⟩
      rw [hi] at h2
      omega
    · exact h
  intro w
  obtain ⟨i, n, h⟩ := hC w
  refine ⟨i, n, affine_eq (run_affQ a b w) (iterate_affQ a b i n)
    (p := scale b 0) (q := scale b 1) (fun h => by
      have := scale_injective b h; omega) ?_ ?_⟩
  · rw [← scale_run, ← scale_iterate, h]
  · rw [← scale_run, ← scale_iterate, h]

/-- **Robust affine maps of ℚ with nonzero integer slopes are exactly the covered ones.** -/
theorem robust_iff [Fintype ι] {a : ι → ℤ} (b : ι → ℚ) (ha : ∀ i, a i ≠ 0) :
    Robust.{u} (affQ a b) ↔ Covered (affQ a b) :=
  ⟨covered_of_robust ha, robust_of_cover⟩

theorem iter_plus (m : ℕ) (z : ℚ) : (affQ ![1, 1, 2] ![1, -1, 0] 0)^[m] z = z + m := by
  induction m generalizing z with
  | zero => simp
  | succ m ih => rw [iterate_succ_apply', ih]; simp [affQ]; ring

theorem iter_minus (m : ℕ) (z : ℚ) : (affQ ![1, 1, 2] ![1, -1, 0] 1)^[m] z = z - m := by
  induction m generalizing z with
  | zero => simp
  | succ m ih => rw [iterate_succ_apply', ih]; simp [affQ]; ring

theorem iter_double (m : ℕ) : (affQ ![1, 1, 2] ![1, -1, 0] 2)^[m] 0 = 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterate_succ_apply', ih]; simp [affQ]

/-- **Both unit translations do not suffice on ℚ.** `z ↦ z + 1`, `z ↦ z - 1` and `z ↦ 2 * z`
are not robust on ℚ; on ℤ they are. -/
theorem pm_double_not_robust :
    ¬ Robust.{u} (affQ ![1, 1, 2] ![1, -1, 0]) := by
  rw [robust_iff _ (by decide)]
  intro hC
  obtain ⟨i, n, h⟩ := hC [2, 0]
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [run, affQ] at h0 h1
  norm_num at h0 h1
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · rw [iter_plus] at h0 h1
    linarith
  · rw [iter_minus] at h0
    have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [iter_double] at h0
    norm_num at h0

/-! ## Constant maps included -/

/-- The non-constant part: the members with nonzero slope. -/
abbrev sub (a : ι → ℤ) (b : ι → ℚ) : {i // a i ≠ 0} → ℚ → ℚ :=
  affQ (fun i => a i.1) (fun i => b i.1)

/-- **A word through a constant member sends `x` and `y` to the same value.** -/
theorem run_eq_of_const {a : ι → ℤ} {b : ι → ℚ} {w : List ι} (h : ∃ i ∈ w, a i = 0) (x y : ℚ) :
    run (affQ a b) w x = run (affQ a b) w y := by
  induction w generalizing x y with
  | nil => simp at h
  | cons i w ih =>
    rw [run_cons, run_cons]
    by_cases hi : a i = 0
    · simp [affQ, hi]
    · obtain ⟨j, hj, hj0⟩ := h
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact absurd hj0 hi
      · exact ih ⟨j, hj', hj0⟩ _ _

theorem run_sub (a : ι → ℤ) (b : ι → ℚ) (w : List {i // a i ≠ 0}) (z : ℚ) :
    run (sub a b) w z = run (affQ a b) (w.map Subtype.val) z := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih => rw [run_cons, ih]; rfl

theorem lift {a : ι → ℤ} (w : List ι) (h : ∀ i ∈ w, a i ≠ 0) :
    ∃ w' : List {i // a i ≠ 0}, w'.map Subtype.val = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons i w ih =>
    obtain ⟨w', hw'⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨⟨i, h i (by simp)⟩ :: w', by simp [hw']⟩

theorem chain_to_sub {a : ι → ℤ} {b : ι → ℚ} (i₀ : {i // a i ≠ 0}) {x y u v : ℚ}
    (h : Relation.EqvGen (Link (affQ a b) x y) u v) :
    Relation.EqvGen (Link (sub a b) x y) u v := by
  induction h with
  | rel _ _ hl =>
    obtain ⟨i, n, rfl, rfl⟩ := hl
    by_cases hi : a i ≠ 0
    · exact Relation.EqvGen.rel _ _ ⟨⟨i, hi⟩, n, rfl, rfl⟩
    · cases n with
      | zero => exact Relation.EqvGen.rel _ _ ⟨i₀, 0, rfl, rfl⟩
      | succ n =>
        have : (affQ a b i)^[n + 1] x = (affQ a b i)^[n + 1] y := by
          rw [iterate_succ_apply, iterate_succ_apply]
          congr 1
          simp [affQ, show a i = 0 from not_not.1 hi]
        rw [this]
        exact Relation.EqvGen.refl _
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

theorem chain_of_sub {a : ι → ℤ} {b : ι → ℚ} {x y u v : ℚ}
    (h : Relation.EqvGen (Link (sub a b) x y) u v) :
    Relation.EqvGen (Link (affQ a b) x y) u v := by
  induction h with
  | rel _ _ hl =>
    obtain ⟨i, n, h1, h2⟩ := hl
    exact Relation.EqvGen.rel _ _ ⟨i.1, n, h1, h2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- **With a non-constant member, the family is robust exactly when its non-constant part is.** -/
theorem robust_iff_sub {a : ι → ℤ} {b : ι → ℚ} (i₀ : {i // a i ≠ 0}) :
    Robust.{u} (affQ a b) ↔ Robust.{u} (sub a b) := by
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

/-- **Robust affine maps of ℚ with integer slopes, constant maps included.** A finite family is
robust exactly when it is nonempty with every member constant, or every word avoiding constant
members is an iterate of one non-constant member. -/
theorem robust_iff_all [Fintype ι] (a : ι → ℤ) (b : ι → ℚ) :
    Robust.{u} (affQ a b) ↔ (Nonempty ι ∧ ∀ i, a i = 0) ∨
      ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affQ a b) w = (affQ a b i)^[n] := by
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
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affQ a b) w = (affQ a b i)^[n] := fun h => by
      obtain ⟨i, hi, _⟩ := h [] (by simp)
      exact hi (h0 i)
    rw [or_iff_left hnc,
      show (Nonempty ι ∧ ∀ i, a i = 0) ↔ Nonempty ι from ⟨And.left, fun h => ⟨h, h0⟩⟩]
    rw [robust_iff_connected]
    constructor
    · intro h
      rcases ToE.AffineCriterion.chain_ends (h 0 1 []) with h01 | ⟨⟨i, _⟩, _⟩
      · exact absurd h01 (by simp [run])
      · exact ⟨i⟩
    · rintro ⟨i⟩ x y w
      cases w with
      | nil => exact Relation.EqvGen.rel _ _ ⟨i, 0, rfl, rfl⟩
      | cons j w =>
        rw [run_eq_of_const ⟨j, by simp, h0 j⟩ x y]
        exact Relation.EqvGen.refl _

end ToE.RatAffine
