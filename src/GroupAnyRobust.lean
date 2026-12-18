import GroupRobustness
import AffineTranslations

/-!
# Robust right-multiplication families of any group (G11)

`GroupRobustness` decided robustness for a group acting on itself by right multiplication by the
members (`rm`), for finite groups without elements of order two. This module removes both
restrictions, commutative or not. A family is robust exactly when every reached element `g` that
is a power of no member satisfies: for every `h ≠ 1`, `h` has finite order and `h * g` is a power
of a member. On an infinite group a finite family can never meet that, so there robust is exactly
covered.

The links of `(x, x * δ)` join `x * u` to `x * δ * u` for each power `u` of a member. Along the
cycle `x * δ ^ j * g`, the images `x * g` and `x * δ * g` are joined directly when `g` is a power,
or else by going around the rest of the cycle. That needs `δ` of finite order and every other
`δ ^ j * g` a power. Left and right multiplication commute, which is why commutativity plays no
role.

* `link_iff`: the links of right multiplication.
* `chain_of_cond`: the condition joins `x * g` to `x * δ * g`.
* `cond_of_robust`: robustness forces the condition. If `h` has infinite order, "`h ^ j * g` for
  some `j ≥ 1`" is respected by every link of `(1, h)` and separates `h * g` from `g`. If `h * g`
  is not a power, "equal to `h * g`" is.
* `robust_iff`: the criterion, on every group.
* `covered_of_robust_infinite`: on an infinite group, a finite robust family is covered.
* `d3_robust`, `d3_not_covered`: in the dihedral group of order 6, the rotation `r 1` with the
  reflections `sr 0` and `sr 1` is robust, though `sr 2 = sr 1 * r 1` is a power of no member.
  Non-commutative, with involutions.

Classification for G11, right multiplication: an exact criterion on every group. Robust exceeds
covered only through a single reached element of order two that every other element of a torsion
group surrounds with powers.
-/

namespace ToE.GroupAnyRobust

open ToE.Composition ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion
open ToE.GroupRobustness (rm run_rm reach_iff iterate_rm)
open ToE.AffineTranslations (iff_of_chain)

universe u

variable {ι G : Type*} [Group G]

/-- `g` is a power of one member. -/
def Pow (s : ι → G) (g : G) : Prop := ∃ i, ∃ n : ℕ, g = s i ^ n

/-- **The links of right multiplication.** -/
theorem link_iff (s : ι → G) {x y a b : G} :
    Link (rm s) x y a b ↔ ∃ i, ∃ n : ℕ, a = x * s i ^ n ∧ b = y * s i ^ n := by
  have hit : ∀ i (n : ℕ) z, (rm s i)^[n] z = z * s i ^ n := fun i n z => iterate_rm (s i) n z
  simp only [Link, hit]

/-- **The condition joins `x * g` to `x * δ * g`.** -/
theorem chain_of_cond (s : ι → G) {g : G}
    (hc : Pow s g ∨ ∀ h : G, h ≠ 1 → IsOfFinOrder h ∧ Pow s (h * g)) (x δ : G) :
    Relation.EqvGen (Link (rm s) x (x * δ)) (x * g) (x * δ * g) := by
  rcases hc with ⟨i, n, rfl⟩ | hc
  · exact Relation.EqvGen.rel _ _ ((link_iff s).2 ⟨i, n, rfl, rfl⟩)
  by_cases hδ : δ = 1
  · subst hδ
    rw [mul_one]
    exact Relation.EqvGen.refl _
  have hfin := (hc δ hδ).1
  have hm0 : 0 < orderOf δ := hfin.orderOf_pos
  -- walk from `x * δ * g` around the cycle
  have walk : ∀ j : ℕ, 1 ≤ j → j ≤ orderOf δ →
      Relation.EqvGen (Link (rm s) x (x * δ)) (x * δ * g) (x * (δ ^ j * g)) := by
    intro j hj1 hjm
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [zero_add, pow_one, mul_assoc]
        exact Relation.EqvGen.refl _
      · refine (ih hj (by omega)).trans _ _ _ ?_
        have hne : δ ^ j ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
        obtain ⟨i, n, hn⟩ := (hc (δ ^ j) hne).2
        refine Relation.EqvGen.rel _ _ ((link_iff s).2 ⟨i, n, ?_, ?_⟩)
        · rw [← hn]
        · rw [← hn, pow_succ', mul_assoc, mul_assoc]
  have := walk _ (by omega) le_rfl
  rw [pow_orderOf_eq_one, one_mul] at this
  exact this.symm

/-- **Robustness forces the condition.** -/
theorem cond_of_robust (s : ι → G) (hR : Robust.{u} (rm s)) {g : G}
    (hg : g ∈ Submonoid.closure (Set.range s)) (hgm : ¬ Pow s g) (h : G) (hh : h ≠ 1) :
    IsOfFinOrder h ∧ Pow s (h * g) := by
  obtain ⟨w, hw⟩ := (reach_iff s g).2 hg
  have hc := connected_of_robust hR 1 h w
  rw [run_rm, run_rm, hw, one_mul] at hc
  have hlink : ∀ a b, Link (rm s) 1 h a b → Pow s a ∧ b = h * a := by
    intro a b hab
    obtain ⟨i, n, rfl, rfl⟩ := (link_iff s).1 hab
    exact ⟨⟨i, n, one_mul _⟩, by rw [one_mul]⟩
  constructor
  · -- infinite order: "`h ^ j * g` for some `j ≥ 1`" separates
    by_contra hinf
    let Q : G → Prop := fun v => ∃ j : ℕ, 1 ≤ j ∧ v = h ^ j * g
    have hQ : ∀ a b, Link (rm s) 1 h a b → (Q a ↔ Q b) := by
      intro a b hab
      obtain ⟨hma, rfl⟩ := hlink a b hab
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j + 1, by omega, by rw [pow_succ', mul_assoc]⟩
      · rintro ⟨j, hj, hj'⟩
        rcases Nat.lt_or_ge 1 j with hj2 | hj1
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          refine ⟨k, by omega, mul_left_cancel (a := h) ?_⟩
          rw [hj', pow_succ', mul_assoc]
        · obtain rfl : j = 1 := by omega
          have : a = g := mul_left_cancel (a := h) (by rw [hj', pow_one])
          exact absurd (this ▸ hma) hgm
    obtain ⟨j, hj, hj'⟩ := (iff_of_chain Q hQ hc).2 ⟨1, le_rfl, by rw [pow_one]⟩
    exact hinf (isOfFinOrder_iff_pow_eq_one.2 ⟨j, hj, mul_eq_right.1 hj'.symm⟩)
  · -- `h * g` not a power: "equal to `h * g`" separates
    by_contra hm
    let Q : G → Prop := fun v => v = h * g
    have hQ : ∀ a b, Link (rm s) 1 h a b → (Q a ↔ Q b) := by
      intro a b hab
      obtain ⟨hma, rfl⟩ := hlink a b hab
      constructor
      · intro ha
        exact absurd (ha ▸ hma) hm
      · intro hb
        have : a = g := mul_left_cancel hb
        exact absurd (this ▸ hma) hgm
    have hgh : g = h * g := (iff_of_chain Q hQ hc).2 rfl
    exact hh (mul_eq_right.1 hgh.symm)

/-- **Robust right-multiplication families of any group.** Robust exactly when every reached
element that is a power of no member is surrounded by powers: for every `h ≠ 1`, `h` has finite
order and `h * g` is a power. -/
theorem robust_iff (s : ι → G) :
    Robust.{u} (rm s) ↔ ∀ g ∈ Submonoid.closure (Set.range s), ¬ Pow s g →
      ∀ h : G, h ≠ 1 → IsOfFinOrder h ∧ Pow s (h * g) := by
  constructor
  · intro hR g hg hgm h hh
    exact cond_of_robust s hR hg hgm h hh
  · intro hc
    rw [robust_iff_connected]
    intro x y w
    rw [run_rm, run_rm]
    have hg := (reach_iff s _).1 ⟨w, rfl⟩
    have := chain_of_cond s (g := (w.map s).prod)
      (by
        by_cases hm : Pow s (w.map s).prod
        · exact Or.inl hm
        · exact Or.inr (hc _ hg hm)) x (x⁻¹ * y)
    rwa [mul_inv_cancel_left] at this

/-- **On an infinite group, a finite robust family is covered.** -/
theorem covered_of_robust_infinite [Finite ι] [Infinite G] (s : ι → G) (hR : Robust.{u} (rm s)) :
    ∀ g ∈ Submonoid.closure (Set.range s), Pow s g := by
  intro g hg
  by_contra hgm
  have hc := cond_of_robust s hR hg hgm
  have hU : (⋃ i, Set.range fun n : ℕ => s i ^ n).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases h1 : s i = 1
    · have : (Set.range fun n : ℕ => s i ^ n) ⊆ {1} := by
        rintro _ ⟨n, rfl⟩
        simp [h1]
      exact (Set.finite_singleton 1).subset this
    · have hf := (hc (s i) h1).1
      have : (Set.range fun n : ℕ => s i ^ n) ⊆
          (fun n : ℕ => s i ^ n) '' Set.Iio (orderOf (s i)) := by
        rintro _ ⟨n, rfl⟩
        exact ⟨n % orderOf (s i), Nat.mod_lt _ hf.orderOf_pos, pow_mod_orderOf _ _⟩
      exact ((Set.finite_Iio _).image _).subset this
  have hsub : ({g}ᶜ : Set G) ⊆ ⋃ i, Set.range fun n : ℕ => s i ^ n := by
    intro z hz
    have hz1 : z * g⁻¹ ≠ 1 := fun h => hz (mul_inv_eq_one.1 h)
    obtain ⟨i, n, hn⟩ := (hc (z * g⁻¹) hz1).2
    exact Set.mem_iUnion.2 ⟨i, n, by show s i ^ n = z; rw [← hn, inv_mul_cancel_right]⟩
  have huniv : (Set.univ : Set G).Finite := by
    have := (hU.subset hsub).union (Set.finite_singleton g)
    rwa [Set.compl_union_self] at this
  exact Set.infinite_univ huniv

/-! ## The dihedral group of order 6 -/

open DihedralGroup

/-- The rotation `r 1` with the reflections `sr 0` and `sr 1`. -/
def d3 : Fin 3 → DihedralGroup 3 := ![r 1, sr 0, sr 1]

/-- **The family is robust.** -/
theorem d3_robust : Robust.{u} (rm d3) := by
  have key : ∀ g h : DihedralGroup 3, (¬ ∃ i : Fin 3, ∃ k : Fin 3, g = d3 i ^ (k : ℕ)) →
      h ≠ 1 → ∃ i : Fin 3, ∃ k : Fin 3, h * g = d3 i ^ (k : ℕ) := by
    decide
  rw [robust_iff]
  intro g _ hg h hh
  refine ⟨isOfFinOrder_of_finite h, ?_⟩
  obtain ⟨i, k, hk⟩ := key g h (fun ⟨i, k, hk⟩ => hg ⟨i, k, hk⟩) hh
  exact ⟨i, k, hk⟩

/-- **`sr 2` is reached but is a power of no member, so the family is not covered.** -/
theorem d3_not_covered :
    ¬ ∀ g ∈ Submonoid.closure (Set.range d3), Pow d3 g := by
  intro hall
  have hmem : d3 2 * d3 0 ∈ Submonoid.closure (Set.range d3) :=
    Submonoid.mul_mem _ (Submonoid.subset_closure ⟨2, rfl⟩) (Submonoid.subset_closure ⟨0, rfl⟩)
  obtain ⟨i, n, hn⟩ := hall _ hmem
  fin_cases i
  · change sr 1 * r 1 = r 1 ^ n at hn
    simp at hn
  · change sr 1 * r 1 = sr 0 ^ n at hn
    rw [← pow_mod_orderOf, orderOf_sr] at hn
    obtain h | h : n % 2 = 0 ∨ n % 2 = 1 := by omega
    all_goals rw [h] at hn; revert hn; decide
  · change sr 1 * r 1 = sr 1 ^ n at hn
    rw [← pow_mod_orderOf, orderOf_sr] at hn
    obtain h | h : n % 2 = 0 ∨ n % 2 = 1 := by omega
    all_goals rw [h] at hn; revert hn; decide

end ToE.GroupAnyRobust
