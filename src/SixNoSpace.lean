import ConditionLattice

/-!
# The six carry no spatial structure (G03, GCPU-06)

GCPU-06 asks which emergent properties the six give: time was treated (`arrow_unique`,
`static_iff`); space, causality and complexity were left open. This module answers for space:
the six give the possibilities no geometry. Every permutation of the possibilities of a model of
the six is part of an eventual self-equivalence, so a relation between possibilities that every
eventual self-equivalence preserves can tell apart only "same" and "different".

* `usedEquiv`: from the settling replay on, the registered marks are the possibilities.
* `perm_extends`: every permutation of the possibilities of a model of the six extends to an
  eventual self-equivalence (`EvIsoAt s s N N`).
* `perm_to`: any two pairs of distinct possibilities are related by a permutation.
* `invariant_trivial`: a relation preserved by every eventual self-equivalence takes one value on
  all pairs `(x, x)` and one value on all pairs of distinct possibilities. So the only such
  relations are none, equality, distinctness and all: no adjacency, order or distance among the
  possibilities is invariant.

Classification for G03: impossibility result. Space, as any structure that distinguishes some
pairs of distinct possibilities from others, is not given by the six; it would have to come from
outside them, like time's direction comes from S.
-/

namespace ToE.SixNoSpace

open ToE.SixConditions ToE.ConditionLattice

/-- **The registered marks are the possibilities, from the settling replay on.** -/
noncomputable def usedEquiv {s : System} {N : ℕ} {κ : s.Ω → s.Λ}
    (hreg : ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x) (hinj : ∀ x y, κ x = κ y → x = y) :
    s.Ω ≃ usedFrom s N :=
  Equiv.ofBijective (fun x => ⟨κ x, x, N, le_rfl, (hreg N le_rfl x _).2 rfl⟩)
    ⟨fun x y h => hinj x y (congrArg Subtype.val h), fun ⟨l, x, t, ht, hr⟩ =>
      ⟨x, Subtype.ext ((hreg t ht x l).1 hr).symm⟩⟩

theorem usedEquiv_val {s : System} {N : ℕ} {κ : s.Ω → s.Λ}
    (hreg : ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x) (hinj : ∀ x y, κ x = κ y → x = y)
    (x : s.Ω) : (usedEquiv hreg hinj x).1 = κ x := rfl

/-- **Every permutation of the possibilities extends to an eventual self-equivalence.** -/
theorem perm_extends {s : System} (hP : P s) :
    ∃ N, ∀ σ : s.Ω ≃ s.Ω, ∃ e : EvIsoAt s s N N, e.eΩ = σ := by
  obtain ⟨N, κ, hreg, hinj, -, -⟩ := (P_iff_Q s).1 hP
  refine ⟨N, fun σ => ?_⟩
  let u := usedEquiv hreg hinj
  refine ⟨⟨σ, u.symm.trans (σ.trans u), fun x l t => ?_⟩, rfl⟩
  obtain ⟨y, rfl⟩ := u.surjective l
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [hreg (N + t) (by omega), hreg (N + t) (by omega), usedEquiv_val, usedEquiv_val]
  exact ⟨fun h => by rw [hinj _ _ h], fun h => congrArg κ (σ.injective (hinj _ _ h))⟩

/-- **Any two pairs of distinct points are related by a permutation.** -/
theorem perm_to {α : Type*} [DecidableEq α] {x y a b : α} (hxy : x ≠ y) (hab : a ≠ b) :
    ∃ σ : α ≃ α, σ x = a ∧ σ y = b := by
  let τ := Equiv.swap x a
  have hty : τ y ≠ a := by
    intro h
    exact hxy (τ.injective (h.trans (Equiv.swap_apply_left x a).symm)).symm
  refine ⟨τ.trans (Equiv.swap (τ y) b), ?_, ?_⟩
  · simp only [Equiv.trans_apply, τ, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hty.symm hab
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]

/-- **Invariant relations see only "same" and "different".** -/
theorem invariant_trivial {s : System} (hP : P s) (R : s.Ω → s.Ω → Prop)
    (hR : ∀ N (e : EvIsoAt s s N N) x y, R x y ↔ R (e.eΩ x) (e.eΩ y)) :
    (∀ x y, R x x ↔ R y y) ∧ (∀ x y a b, x ≠ y → a ≠ b → (R x y ↔ R a b)) := by
  classical
  obtain ⟨N, hN⟩ := perm_extends hP
  refine ⟨fun x y => ?_, fun x y a b hxy hab => ?_⟩
  · obtain ⟨e, he⟩ := hN (Equiv.swap x y)
    have := hR N e x x
    rwa [he, Equiv.swap_apply_left] at this
  · obtain ⟨σ, hσx, hσy⟩ := perm_to hxy hab
    obtain ⟨e, he⟩ := hN σ
    have := hR N e x y
    rwa [he, hσx, hσy] at this

end ToE.SixNoSpace
