import ConditionLattice

/-!
# A partial alternative to F admits unregistered possibilities (G03, GCPU-02)

GCPU-02 asks for further alternatives to the six. C and R (#126, #127), A (`BoundedMarks`),
O (`AtLeastPossibilities`) and S (`PeriodicStasis`) have graded versions. This module grades the
last, F. F says "every possibility is registered"; `FjAt j` says "all but at most `j`
possibilities are registered".

* `fj_zero`: with `j = 0` it is F.
* `f_imp_fj`: F gives every `FjAt j`.
* `P_imp_PFj`: every model of the six is a model of the six with F replaced by `FjAt j`.
* `finite_of_PFj`: models of the altered six still have finitely many possibilities. The
  registered ones are told apart by their marks (R), of which there are finitely many (A), and at
  most `j` are left over.
* `partialSys`: three possibilities, of which `2` is never registered.
* `partialSys_PFj`, `partialSys_not_F`, `partialSys_not_P`: for every `j ≥ 1` it satisfies the altered six,
  but F fails at every replay, so it is not a model of the six.

Classification for G03: exact characterisation of the grade with a separating model. Every one of
the six now has a graded alternative in the catalogue. Grading F admits possibilities that
are never registered, which no model of the six has.
-/

namespace ToE.PartialCoverage

open ToE.SixConditions ToE.ConditionLattice

/-- All but at most `j` possibilities are registered at `t`. -/
def FjAt (j : ℕ) (s : System) (t : ℕ) : Prop :=
  ∃ U : Finset s.Ω, U.card ≤ j ∧ ∀ x, x ∉ U → ∃ l, s.reg x l t

/-- The six with F replaced by `FjAt j`. -/
def PFj (j : ℕ) (s : System) : Prop :=
  CondO s ∧ Eventually (RAt s) ∧ Eventually (AAt s) ∧ Eventually (CAt s) ∧
    Eventually (FjAt j s) ∧ Eventually (SAt s)

/-- **With no exceptions it is F.** -/
theorem fj_zero (s : System) (t : ℕ) : FjAt 0 s t ↔ FAt s t := by
  constructor
  · rintro ⟨U, hU, h⟩ x
    have : U = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hU)
    exact h x (by simp [this])
  · intro h
    exact ⟨∅, by simp, fun x _ => h x⟩

/-- **F gives every grade.** -/
theorem f_imp_fj {s : System} {t : ℕ} (h : FAt s t) (j : ℕ) : FjAt j s t :=
  ⟨∅, by simp, fun x _ => h x⟩

/-- **Every model of the six is a model of the partial alternative.** -/
theorem P_imp_PFj {s : System} (hP : P s) (j : ℕ) : PFj j s := by
  obtain ⟨hO, hR, hA, hC, ⟨N, hF⟩, hS⟩ := hP
  exact ⟨hO, hR, hA, hC, ⟨N, fun t ht => f_imp_fj (hF t ht) j⟩, hS⟩

/-- **The altered six still have finitely many possibilities.** -/
theorem finite_of_PFj {j : ℕ} {s : System} (h : PFj j s) : Finite s.Ω := by
  classical
  obtain ⟨-, ⟨N1, hR⟩, ⟨N2, hA⟩, -, ⟨N3, hF⟩, -⟩ := h
  let t := N1 + N2 + N3
  obtain ⟨L, hL⟩ := hA t (by omega)
  obtain ⟨U, -, hU⟩ := hF t (by omega)
  have : Finite {l // l ∈ L} := (List.finite_toSet L).to_subtype
  let f : s.Ω → U ⊕ {l // l ∈ L} := fun x =>
    if hx : x ∈ U then Sum.inl ⟨x, hx⟩
    else Sum.inr ⟨Classical.choose (hU x hx), hL x _ (Classical.choose_spec (hU x hx))⟩
  refine Finite.of_injective f fun x y hxy => ?_
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp only [f, hx, hy, dite_true, dite_false,
    Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, reduceCtorEq] at hxy
  · exact hxy
  · have hx' := Classical.choose_spec (hU x hx)
    have hy' := Classical.choose_spec (hU y hy)
    rw [← hxy] at hy'
    exact hR t (by omega) x y _ hx' hy'

/-- Three possibilities; `0` and `1` carry their own number as mark, `2` is never registered. -/
abbrev partialSys : System where
  Ω := Fin 3
  Λ := ℕ
  reg x l _ := x.val < 2 ∧ l = x.val

theorem partialSys_reg {x : Fin 3} {l t : ℕ} : partialSys.reg x l t ↔ x.val < 2 ∧ l = x.val := Iff.rfl

/-- **The partial model satisfies the six with F replaced by `FjAt j`, `j ≥ 1`.** -/
theorem partialSys_PFj {j : ℕ} (hj : 1 ≤ j) : PFj j partialSys := by
  refine ⟨⟨(0 : Fin 3), (1 : Fin 3), show (0 : Fin 3) ≠ 1 by decide⟩, ⟨0, ?_⟩, ⟨0, ?_⟩,
    ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, fun t _ x l hr => hr⟩⟩
  · intro t _ x y l hx hy
    exact Fin.ext ((partialSys_reg.1 hx).2.symm.trans (partialSys_reg.1 hy).2)
  · intro t _
    refine ⟨([0, 1] : List ℕ), fun x l hr => ?_⟩
    obtain ⟨h2, rfl⟩ := partialSys_reg.1 hr
    show ((x : Fin 3) : ℕ) ∈ ([0, 1] : List ℕ)
    have : ((x : Fin 3) : ℕ) = 0 ∨ ((x : Fin 3) : ℕ) = 1 := by omega
    rcases this with h | h <;> simp [h]
  · intro t _ x l m hl hm
    exact (partialSys_reg.1 hl).2.trans (partialSys_reg.1 hm).2.symm
  · intro t _
    refine ⟨({(2 : Fin 3)} : Finset (Fin 3)), by simpa using hj, fun x hx => ?_⟩
    have hx2 : (x : Fin 3) ≠ 2 := by simpa using hx
    have h3 : ((x : Fin 3) : ℕ) ≠ 2 := fun h => hx2 (Fin.ext h)
    have h4 := (x : Fin 3).isLt
    exact Exists.intro (((x : Fin 3) : ℕ) : ℕ) (partialSys_reg.2 ⟨by omega, rfl⟩)

/-- **F fails at every replay of the partial model.** -/
theorem partialSys_not_F (t : ℕ) : ¬ FAt partialSys t := by
  intro h
  obtain ⟨l, hl⟩ := h (2 : Fin 3)
  exact absurd (partialSys_reg.1 hl).1 (by decide)

/-- **So it is not a model of the six.** -/
theorem partialSys_not_P : ¬ P partialSys := by
  rintro ⟨-, -, -, -, ⟨N, hF⟩, -⟩
  exact partialSys_not_F N (hF N le_rfl)

/-- **The partial alternative is strictly weaker than the six for every `j ≥ 1`.** -/
theorem PFj_strict {j : ℕ} (hj : 1 ≤ j) : ∃ s, PFj j s ∧ ¬ P s :=
  ⟨partialSys, partialSys_PFj hj, partialSys_not_P⟩

end ToE.PartialCoverage
