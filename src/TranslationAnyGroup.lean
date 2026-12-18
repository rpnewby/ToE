import TranslationRobustness
import AffineTranslations

/-!
# Robust translation families of any commutative group (G11)

`TranslationGaps` decided robustness for translation families of a finite commutative group:
robust exactly when each reached element is a multiple of a member or is the only element that
is not. This module removes finiteness. For translations of any commutative group, robust holds
exactly when every reached element `g` that is a multiple of no member satisfies: for every
`h ≠ 0`, `h` has finite order and `g + h` is a multiple of a member. On an infinite group a finite
family can never meet that, so there robust is exactly covered.

The links of `(x, x + δ)` join `x + u` to `x + u + δ` for each multiple `u` of a member. Along the
cycle `g + j • δ`, the reached element `g` is joined to `g + δ` either directly, when `g` is a
multiple, or by going around the rest of the cycle. That needs `δ` of finite order and every other
`g + j • δ` a multiple. When `δ` has infinite order the cycle is a line and there is no way round.

* `link_iff`: the links of translations.
* `chain_of_cond`: the condition joins `x + g` to `x + δ + g`, going around the cycle when `g`
  is not a multiple.
* `cond_of_robust`: robustness forces the condition. If `h` has infinite order, "`g + j • h` for
  some `j ≥ 1`" is respected by every link of `(0, h)` and separates `h + g` from `g`. If `g + h`
  is not a multiple, "equal to `g + h`" is.
* `robust_iff`: the criterion, on every commutative group.
* `covered_of_robust_infinite`: on an infinite commutative group, a finite robust family is
  covered. The exception would put all but one element among finitely many finite multiple sets.
* `klein_robust`, `klein_not_covered`: the two generators of the Klein four-group are robust,
  though their sum is a multiple of neither (as in `TranslationGaps`).

Classification for G11, translation families: an exact criterion on every commutative group. On
infinite groups (ℤ, for instance), finite families are robust exactly when covered.
-/

namespace ToE.TranslationAnyGroup

open ToE.Composition ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion
open ToE.TranslationRobustness (tr run_tr reach_iff)
open ToE.TorusRobustRank (iterate_add)
open ToE.AffineTranslations (iff_of_chain)

universe u

variable {ι G : Type*} [AddCommGroup G]

/-- `g` is a multiple of one member. -/
def Mult (s : ι → G) (g : G) : Prop := ∃ i, ∃ n : ℕ, g = n • s i

/-- **The links of translations.** -/
theorem link_iff (s : ι → G) {x y a b : G} :
    Link (tr s) x y a b ↔ ∃ i, ∃ n : ℕ, a = x + n • s i ∧ b = y + n • s i := by
  have hit : ∀ i (n : ℕ) z, (tr s i)^[n] z = z + n • s i := fun i n z => iterate_add (s i) n z
  simp only [Link, hit]

/-- **The condition joins `x + g` to `x + δ + g`.** -/
theorem chain_of_cond (s : ι → G) {g : G}
    (hc : Mult s g ∨ ∀ h : G, h ≠ 0 → IsOfFinAddOrder h ∧ Mult s (g + h)) (x δ : G) :
    Relation.EqvGen (Link (tr s) x (x + δ)) (x + g) (x + δ + g) := by
  rcases hc with ⟨i, n, rfl⟩ | hc
  · exact Relation.EqvGen.rel _ _ ((link_iff s).2 ⟨i, n, rfl, rfl⟩)
  by_cases hδ : δ = 0
  · subst hδ
    rw [add_zero]
    exact Relation.EqvGen.refl _
  have hfin := (hc δ hδ).1
  have hm0 : 0 < addOrderOf δ := hfin.addOrderOf_pos
  -- walk from `x + g + δ` around the cycle
  have walk : ∀ j : ℕ, 1 ≤ j → j ≤ addOrderOf δ →
      Relation.EqvGen (Link (tr s) x (x + δ)) (x + δ + g) (x + g + j • δ) := by
    intro j hj1 hjm
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [zero_add, one_smul, show x + g + δ = x + δ + g by abel]
        exact Relation.EqvGen.refl _
      · refine (ih hj (by omega)).trans _ _ _ ?_
        have hne : j • δ ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
        obtain ⟨i, n, hn⟩ := (hc (j • δ) hne).2
        refine Relation.EqvGen.rel _ _ ((link_iff s).2 ⟨i, n, ?_, ?_⟩)
        · rw [← hn]; abel
        · rw [← hn, succ_nsmul]; abel
  have := walk _ (by omega) le_rfl
  rw [addOrderOf_nsmul_eq_zero, add_zero] at this
  exact this.symm

/-- **Robustness forces the condition.** -/
theorem cond_of_robust (s : ι → G) (hR : Robust.{u} (tr s)) {g : G}
    (hg : g ∈ AddSubmonoid.closure (Set.range s)) (hgm : ¬ Mult s g) (h : G) (hh : h ≠ 0) :
    IsOfFinAddOrder h ∧ Mult s (g + h) := by
  obtain ⟨w, hw⟩ := (reach_iff s g).2 hg
  have hc := connected_of_robust hR 0 h w
  rw [run_tr, run_tr, hw, zero_add] at hc
  have hlink : ∀ a b, Link (tr s) 0 h a b → Mult s a ∧ b = h + a := by
    intro a b hab
    obtain ⟨i, n, rfl, rfl⟩ := (link_iff s).1 hab
    exact ⟨⟨i, n, zero_add _⟩, by rw [zero_add]⟩
  constructor
  · -- infinite order: "`g + j • h` for some `j ≥ 1`" separates
    by_contra hinf
    let Q : G → Prop := fun v => ∃ j : ℕ, 1 ≤ j ∧ v = g + j • h
    have hQ : ∀ a b, Link (tr s) 0 h a b → (Q a ↔ Q b) := by
      intro a b hab
      obtain ⟨hma, rfl⟩ := hlink a b hab
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j + 1, by omega, by rw [succ_nsmul]; abel⟩
      · rintro ⟨j, hj, hj'⟩
        rcases Nat.lt_or_ge 1 j with hj2 | hj1
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          refine ⟨k, by omega, add_left_cancel (a := h) ?_⟩
          rw [hj', succ_nsmul]; abel
        · obtain rfl : j = 1 := by omega
          have : a = g := add_left_cancel (a := h) (by rw [hj', one_smul]; abel)
          exact absurd (this ▸ hma) hgm
    obtain ⟨j, hj, hj'⟩ := (iff_of_chain Q hQ hc).2 ⟨1, le_rfl, by rw [one_smul]; abel⟩
    exact hinf (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨j, hj, add_eq_left.1 hj'.symm⟩)
  · -- `g + h` not a multiple: "equal to `g + h`" separates
    by_contra hm
    let Q : G → Prop := fun v => v = g + h
    have hQ : ∀ a b, Link (tr s) 0 h a b → (Q a ↔ Q b) := by
      intro a b hab
      obtain ⟨hma, rfl⟩ := hlink a b hab
      constructor
      · intro ha
        exact absurd (ha ▸ hma) hm
      · intro hb
        have : a = g := add_left_cancel (a := h) (by rw [hb]; abel)
        exact absurd (this ▸ hma) hgm
    have hgh : g = g + h := (iff_of_chain Q hQ hc).2 (by abel)
    exact hh (add_eq_left.1 hgh.symm)

/-- **Robust translation families of any commutative group.** Robust exactly when every reached
element that is a multiple of no member is surrounded by multiples: for every `h ≠ 0`, `h` has
finite order and `g + h` is a multiple. -/
theorem robust_iff (s : ι → G) :
    Robust.{u} (tr s) ↔ ∀ g ∈ AddSubmonoid.closure (Set.range s), ¬ Mult s g →
      ∀ h : G, h ≠ 0 → IsOfFinAddOrder h ∧ Mult s (g + h) := by
  constructor
  · intro hR g hg hgm h hh
    exact cond_of_robust s hR hg hgm h hh
  · intro hc
    rw [robust_iff_connected]
    intro x y w
    rw [run_tr, run_tr]
    have hg := (reach_iff s _).1 ⟨w, rfl⟩
    have := chain_of_cond s (g := (w.map s).sum)
      (by
        by_cases hm : Mult s (w.map s).sum
        · exact Or.inl hm
        · exact Or.inr (hc _ hg hm)) x (y - x)
    rwa [show x + (y - x) = y by abel] at this

/-- **On an infinite commutative group, a finite robust family is covered.** -/
theorem covered_of_robust_infinite [Finite ι] [Infinite G] (s : ι → G) (hR : Robust.{u} (tr s)) :
    ∀ g ∈ AddSubmonoid.closure (Set.range s), Mult s g := by
  intro g hg
  by_contra hgm
  have hc := cond_of_robust s hR hg hgm
  have hU : (⋃ i, Set.range fun n : ℕ => n • s i).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases h0 : s i = 0
    · have : (Set.range fun n : ℕ => n • s i) ⊆ {0} := by
        rintro _ ⟨n, rfl⟩
        simp [h0]
      exact (Set.finite_singleton 0).subset this
    · have hf := (hc (s i) h0).1
      have : (Set.range fun n : ℕ => n • s i) ⊆
          (fun n : ℕ => n • s i) '' Set.Iio (addOrderOf (s i)) := by
        rintro _ ⟨n, rfl⟩
        exact ⟨n % addOrderOf (s i), Nat.mod_lt _ hf.addOrderOf_pos, mod_addOrderOf_nsmul _ _⟩
      exact ((Set.finite_Iio _).image _).subset this
  have hsub : ({g}ᶜ : Set G) ⊆ ⋃ i, Set.range fun n : ℕ => n • s i := by
    intro z hz
    obtain ⟨i, n, hn⟩ := (hc (z - g) (sub_ne_zero.2 hz)).2
    exact Set.mem_iUnion.2 ⟨i, n, by show n • s i = z; rw [← hn]; abel⟩
  have huniv : (Set.univ : Set G).Finite := by
    have := (hU.subset hsub).union (Set.finite_singleton g)
    rwa [Set.compl_union_self] at this
  exact Set.infinite_univ huniv

/-- The two generators of the Klein four-group. -/
def klein : Fin 2 → ZMod 2 × ZMod 2 := ![(1, 0), (0, 1)]

/-- **The generators of the Klein four-group are robust.** -/
theorem klein_robust : Robust.{u} (tr klein) := by
  rw [robust_iff]
  intro g _ hg h hh
  refine ⟨isOfFinAddOrder_of_finite h, ?_⟩
  fin_cases g <;> fin_cases h <;> first
    | exact absurd (by decide) hh
    | exact (hg ⟨0, 0, by decide⟩).elim
    | exact (hg ⟨0, 1, by decide⟩).elim
    | exact (hg ⟨1, 1, by decide⟩).elim
    | exact ⟨0, 0, by decide⟩
    | exact ⟨0, 1, by decide⟩
    | exact ⟨1, 1, by decide⟩

/-- **Their sum is a multiple of neither, so they are not covered.** -/
theorem klein_not_covered :
    ¬ ∀ g ∈ AddSubmonoid.closure (Set.range klein), Mult klein g := by
  intro hall
  have hmem : klein 0 + klein 1 ∈ AddSubmonoid.closure (Set.range klein) :=
    AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure ⟨0, rfl⟩)
      (AddSubmonoid.subset_closure ⟨1, rfl⟩)
  obtain ⟨i, n, hn⟩ := hall _ hmem
  fin_cases i <;> simp [klein, Prod.ext_iff] at hn

end ToE.TranslationAnyGroup
