import IntAffine

/-!
# Robust affine maps of ℤ, constant maps included (G11)

G11, the class the owner chose on 18 December 2026 (affine maps of ℤ). `IntAffine` gave an exact
criterion for finite families of maps `z ↦ a * z + b` of ℤ with nonzero slopes. This module allows
slope 0, the constant maps, so the criterion covers every finite affine family of ℤ. The argument is
the one `AffineConstants` gives on ℕ.

A word through a constant map sends every pair of states to one value. A constant member's links
are `(x, y)` itself, also given by any member's 0-th iterate, and pairs of equal points. So the
family is robust exactly when its non-constant part is, provided that part is nonempty. Otherwise
the family is robust exactly when it is nonempty.

* `run_eq_of_const`: a word through a constant member sends `x` and `y` to the same value.
* `run_sub`, `lift`: words of the non-constant part are the words of the family that avoid
  constant members.
* `link_to_sub`, `chain_to_sub`, `chain_of_sub`: chains of links of the family and of its
  non-constant part are the same.
* `robust_iff_sub`: with a non-constant member, the family is robust exactly when its non-constant
  part is.
* `robust_iff`: the criterion. A finite affine family of ℤ is robust exactly when it is nonempty
  with every member constant, or it contains both unit translations, or every word avoiding
  constant members is an iterate of one non-constant member.

Classification for G11, affine maps of ℤ: an exact criterion for every finite family.
-/

namespace ToE.IntAffineConstants

open ToE.Composition ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion ToE.IntAffine
open ToE.AffineCriterion (chain_ends)
open Function

universe u

variable {ι : Type*}

/-- The non-constant part: the members with nonzero slope. -/
abbrev sub (a b : ι → ℤ) : {i // a i ≠ 0} → ℤ → ℤ := affZ (fun i => a i.1) (fun i => b i.1)

/-- **A word through a constant member sends `x` and `y` to the same value.** -/
theorem run_eq_of_const {a b : ι → ℤ} {w : List ι} (h : ∃ i ∈ w, a i = 0) (x y : ℤ) :
    run (affZ a b) w x = run (affZ a b) w y := by
  induction w generalizing x y with
  | nil => simp at h
  | cons i w ih =>
    rw [run_cons, run_cons]
    by_cases hi : a i = 0
    · simp [affZ, hi]
    · obtain ⟨j, hj, hj0⟩ := h
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact absurd hj0 hi
      · exact ih ⟨j, hj', hj0⟩ _ _

/-- **A word of the non-constant part runs as the same word of the family.** -/
theorem run_sub (a b : ι → ℤ) (w : List {i // a i ≠ 0}) (z : ℤ) :
    run (sub a b) w z = run (affZ a b) (w.map Subtype.val) z := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih => rw [run_cons, ih]; rfl

/-- **A word avoiding constant members is a word of the non-constant part.** -/
theorem lift {a : ι → ℤ} (w : List ι) (h : ∀ i ∈ w, a i ≠ 0) :
    ∃ w' : List {i // a i ≠ 0}, w'.map Subtype.val = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons i w ih =>
    obtain ⟨w', hw'⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨⟨i, h i (by simp)⟩ :: w', by simp [hw']⟩

/-- **Links of the family are chains of links of the non-constant part.** -/
theorem link_to_sub {a b : ι → ℤ} (i₀ : {i // a i ≠ 0}) {x y u v : ℤ}
    (h : Link (affZ a b) x y u v) : Relation.EqvGen (Link (sub a b) x y) u v := by
  obtain ⟨i, n, rfl, rfl⟩ := h
  by_cases hi : a i ≠ 0
  · exact Relation.EqvGen.rel _ _ ⟨⟨i, hi⟩, n, rfl, rfl⟩
  · cases n with
    | zero => exact Relation.EqvGen.rel _ _ ⟨i₀, 0, rfl, rfl⟩
    | succ n =>
      have : (affZ a b i)^[n + 1] x = (affZ a b i)^[n + 1] y := by
        rw [iterate_succ_apply, iterate_succ_apply]
        congr 1
        simp [affZ, show a i = 0 from not_not.1 hi]
      rw [this]
      exact Relation.EqvGen.refl _

/-- **Chains of links of the family are chains of links of the non-constant part.** -/
theorem chain_to_sub {a b : ι → ℤ} (i₀ : {i // a i ≠ 0}) {x y u v : ℤ}
    (h : Relation.EqvGen (Link (affZ a b) x y) u v) : Relation.EqvGen (Link (sub a b) x y) u v := by
  induction h with
  | rel _ _ hl => exact link_to_sub i₀ hl
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- **Chains of links of the non-constant part are chains of links of the family.** -/
theorem chain_of_sub {a b : ι → ℤ} {x y u v : ℤ}
    (h : Relation.EqvGen (Link (sub a b) x y) u v) : Relation.EqvGen (Link (affZ a b) x y) u v := by
  induction h with
  | rel _ _ hl =>
    obtain ⟨i, n, h1, h2⟩ := hl
    exact Relation.EqvGen.rel _ _ ⟨i.1, n, h1, h2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- **The family is robust exactly when its non-constant part is**, when that part is
nonempty. -/
theorem robust_iff_sub {a b : ι → ℤ} (i₀ : {i // a i ≠ 0}) :
    Robust.{u} (affZ a b) ↔ Robust.{u} (sub a b) := by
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

/-- **Robust affine maps of ℤ, every slope allowed.** A finite family is robust exactly when it is
nonempty with every member constant, or it contains both unit translations, or every word avoiding
constant members is an iterate of one non-constant member. -/
theorem robust_iff [Fintype ι] (a b : ι → ℤ) :
    Robust.{u} (affZ a b) ↔ (Nonempty ι ∧ ∀ i, a i = 0) ∨
      ((∃ i, a i = 1 ∧ b i = 1) ∧ (∃ j, a j = 1 ∧ b j = -1)) ∨
      ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affZ a b) w = (affZ a b i)^[n] := by
  classical
  by_cases hne : Nonempty {i // a i ≠ 0}
  · obtain ⟨i₀⟩ := hne
    rw [robust_iff_sub i₀,
      IntAffine.robust_iff (a := fun i : {i // a i ≠ 0} => a i.1) _ (fun i => i.2)]
    have hno : ¬ (Nonempty ι ∧ ∀ i, a i = 0) := fun ⟨_, h⟩ => i₀.2 (h i₀.1)
    simp only [hno, false_or]
    apply or_congr
    · constructor
      · rintro ⟨⟨i, h⟩, ⟨j, h'⟩⟩
        exact ⟨⟨i.1, h⟩, ⟨j.1, h'⟩⟩
      · rintro ⟨⟨i, h⟩, ⟨j, h'⟩⟩
        exact ⟨⟨⟨i, by rw [h.1]; exact one_ne_zero⟩, h⟩, ⟨⟨j, by rw [h'.1]; exact one_ne_zero⟩, h'⟩⟩
    · constructor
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
    have hns : ¬ ((∃ i, a i = 1 ∧ b i = 1) ∧ (∃ j, a j = 1 ∧ b j = -1)) :=
      fun ⟨⟨i, h, _⟩, _⟩ => by rw [h0 i] at h; exact zero_ne_one h
    have hnc : ¬ ∀ w : List ι, (∀ i ∈ w, a i ≠ 0) →
        ∃ i, a i ≠ 0 ∧ ∃ n, run (affZ a b) w = (affZ a b i)^[n] := fun h => by
      obtain ⟨i, hi, _⟩ := h [] (by simp)
      exact hi (h0 i)
    rw [or_iff_left (fun h => h.elim hns hnc),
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

end ToE.IntAffineConstants
