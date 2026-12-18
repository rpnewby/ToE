import AffineTranslations

/-!
# Robust affine maps on ℕ, constant maps included (G11)

G11, in the scope the owner set on 17 December 2026 (finitely generated monoids on a countable
state space). `AffineTranslations` gave an exact criterion for finite families of affine maps
`z ↦ a * z + b` of ℕ with every slope at least 1. This module allows slope 0, the constant maps,
so the criterion covers every finite affine family of ℕ.

A word through a constant map sends every pair of states to one value. A constant member's links
are `(x, y)` itself, also given by any member's 0-th iterate, and pairs of equal points. So the
family is robust exactly when its non-constant part is, provided that part is nonempty. Otherwise
the family is robust exactly when it is nonempty.

* `run_eq_of_const`: a word through a constant member sends `x` and `y` to the same value.
* `run_sub`, `lift`: words of the non-constant part are the words of the family that avoid
  constant members.
* `link_to_sub`, `chain_to_sub`, `chain_of_sub`: chains of links of the family and of its
  non-constant part are the same.
* `robust_iff_sub`: the family is robust exactly when its non-constant part is.
* `robust_iff`: the criterion. A finite affine family of ℕ is robust exactly when it is nonempty
  with every member constant, or it contains the successor, or every word avoiding constant
  members is an iterate of one non-constant member.

Classification for G11, affine maps of ℕ: an exact criterion for every finite family.
-/

namespace ToE.AffineConstants

open ToE.Composition ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion ToE.AffineMaps
  ToE.AffineCriterion
open Function

universe u

variable {ι : Type*}

/-- The non-constant part: the members with slope at least 1. -/
abbrev sub (a b : ι → ℕ) : {i // 1 ≤ a i} → ℕ → ℕ := affN (fun i => a i.1) (fun i => b i.1)

/-- **A word through a constant member sends `x` and `y` to the same value.** -/
theorem run_eq_of_const {a b : ι → ℕ} {w : List ι} (h : ∃ i ∈ w, a i = 0) (x y : ℕ) :
    run (affN a b) w x = run (affN a b) w y := by
  induction w generalizing x y with
  | nil => simp at h
  | cons i w ih =>
    rw [run_cons, run_cons]
    by_cases hi : a i = 0
    · simp [affN, hi]
    · obtain ⟨j, hj, hj0⟩ := h
      rcases List.mem_cons.1 hj with rfl | hj'
      · exact absurd hj0 hi
      · exact ih ⟨j, hj', hj0⟩ _ _

/-- **A word of the non-constant part runs as the same word of the family.** -/
theorem run_sub (a b : ι → ℕ) (w : List {i // 1 ≤ a i}) (z : ℕ) :
    run (sub a b) w z = run (affN a b) (w.map Subtype.val) z := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih => rw [run_cons, ih]; rfl

/-- **A word avoiding constant members is a word of the non-constant part.** -/
theorem lift {a : ι → ℕ} (w : List ι) (h : ∀ i ∈ w, 1 ≤ a i) :
    ∃ w' : List {i // 1 ≤ a i}, w'.map Subtype.val = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons i w ih =>
    obtain ⟨w', hw'⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨⟨i, h i (by simp)⟩ :: w', by simp [hw']⟩

/-- **Links of the family are chains of links of the non-constant part.** -/
theorem link_to_sub {a b : ι → ℕ} (i₀ : {i // 1 ≤ a i}) {x y u v : ℕ}
    (h : Link (affN a b) x y u v) : Relation.EqvGen (Link (sub a b) x y) u v := by
  obtain ⟨i, n, rfl, rfl⟩ := h
  by_cases hi : 1 ≤ a i
  · exact Relation.EqvGen.rel _ _ ⟨⟨i, hi⟩, n, rfl, rfl⟩
  · cases n with
    | zero => exact Relation.EqvGen.rel _ _ ⟨i₀, 0, rfl, rfl⟩
    | succ n =>
      have : (affN a b i)^[n + 1] x = (affN a b i)^[n + 1] y := by
        rw [iterate_succ_apply, iterate_succ_apply]
        congr 1
        simp [affN, show a i = 0 by omega]
      rw [this]
      exact Relation.EqvGen.refl _

/-- **Chains of links of the family are chains of links of the non-constant part.** -/
theorem chain_to_sub {a b : ι → ℕ} (i₀ : {i // 1 ≤ a i}) {x y u v : ℕ}
    (h : Relation.EqvGen (Link (affN a b) x y) u v) : Relation.EqvGen (Link (sub a b) x y) u v := by
  induction h with
  | rel _ _ hl => exact link_to_sub i₀ hl
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- **Chains of links of the non-constant part are chains of links of the family.** -/
theorem chain_of_sub {a b : ι → ℕ} {x y u v : ℕ}
    (h : Relation.EqvGen (Link (sub a b) x y) u v) : Relation.EqvGen (Link (affN a b) x y) u v := by
  induction h with
  | rel _ _ hl =>
    obtain ⟨i, n, h1, h2⟩ := hl
    exact Relation.EqvGen.rel _ _ ⟨i.1, n, h1, h2⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- **The family is robust exactly when its non-constant part is**, when that part is
nonempty. -/
theorem robust_iff_sub {a b : ι → ℕ} (i₀ : {i // 1 ≤ a i}) :
    Robust.{u} (affN a b) ↔ Robust.{u} (sub a b) := by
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
        exact hc ⟨i, hi, by omega⟩
      have := hF x y w'
      rw [run_sub, run_sub] at this
      exact chain_of_sub this

/-- **Robust affine maps of ℕ, every slope allowed.** A finite family is robust exactly when it is
nonempty with every member constant, or it contains the successor, or every word avoiding
constant members is an iterate of one non-constant member. -/
theorem robust_iff [Fintype ι] (a b : ι → ℕ) :
    Robust.{u} (affN a b) ↔ (Nonempty ι ∧ ∀ i, a i = 0) ∨ (∃ i, a i = 1 ∧ b i = 1) ∨
      ∀ w : List ι, (∀ i ∈ w, 1 ≤ a i) →
        ∃ i, 1 ≤ a i ∧ ∃ n, run (affN a b) w = (affN a b i)^[n] := by
  classical
  by_cases hne : Nonempty {i // 1 ≤ a i}
  · obtain ⟨i₀⟩ := hne
    rw [robust_iff_sub i₀,
      AffineTranslations.robust_iff (a := fun i : {i // 1 ≤ a i} => a i.1) (fun i => i.2)]
    have hno : ¬ (Nonempty ι ∧ ∀ i, a i = 0) := fun ⟨_, h⟩ => by have := i₀.2; rw [h] at this; omega
    simp only [hno, false_or]
    apply or_congr
    · exact ⟨fun ⟨i, h⟩ => ⟨i.1, h⟩, fun ⟨i, h⟩ => ⟨⟨i, by omega⟩, h⟩⟩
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
      exact hne ⟨⟨i, by omega⟩⟩
    have hns : ¬ ∃ i, a i = 1 ∧ b i = 1 := fun ⟨i, h, _⟩ => by rw [h0 i] at h; omega
    have hnc : ¬ ∀ w : List ι, (∀ i ∈ w, 1 ≤ a i) →
        ∃ i, 1 ≤ a i ∧ ∃ n, run (affN a b) w = (affN a b i)^[n] := fun h => by
      obtain ⟨i, hi, _⟩ := h [] (by simp)
      rw [h0 i] at hi
      omega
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

end ToE.AffineConstants
