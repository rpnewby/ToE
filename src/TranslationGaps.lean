import TranslationRobustness
import RobustCriterion

/-!
# Robust translation families on every finite commutative group (G11)

`TranslationRobustness` decided robustness for translation families on finite commutative groups
with no element of order two. G11's next check asks for groups with involutions. This module
removes the restriction: write `U` for the elements that are multiples of a single member.

* `not_robust_of_two_gaps`: on any commutative group, if a reached element `g` and another
  element `z ≠ g` both lie outside `U`, the family is not robust. The witness is the states `0`
  and `g - z`, the readout "is `g`", and the word reaching `g`.
* `connected_of_cofinite_gap`: on a finite commutative group, if every element other than a
  reached `g` lies in `U`, every word's images are chain-linked: walk back from the image of `x`
  in steps of `y - x` until the image of `y`.
* `robust_iff_gaps`: on a finite commutative group, a translation family is robust exactly when
  each reached element either lies in `U` or is the only element outside `U`.

So at most one element may fall outside `U`, and then it is reached only if every other element
of the group is a multiple of a member. Without involutions that element would bring its
negative with it (`TranslationRobustness`). With them it is possible: on `(ZMod 2)²` the pair of
translations by `(1, 0)` and `(0, 1)` misses only `(1, 1)`, and is robust.

Classification for G11: exact characterisation for translation families on every finite
commutative group.
-/

namespace ToE.TranslationGaps

open ToE.Composition ToE.FutureQuotient ToE.LayerRobustness ToE.RobustCriterion
open ToE.TranslationRobustness ToE.TorusRobustRank

universe u

variable {ι G : Type*} [AddCommGroup G]

/-- The multiples of single members. -/
def U (s : ι → G) (z : G) : Prop := ∃ i, ∃ n : ℕ, z = n • s i

/-- **Two elements outside `U`, one of them reached: not robust.** -/
theorem not_robust_of_two_gaps (s : ι → G) {g z : G}
    (hg : g ∈ AddSubmonoid.closure (Set.range s)) (hgU : ¬ U s g) (hz : z ≠ g) (hzU : ¬ U s z) :
    ¬ Robust.{u} (tr s) := by
  classical
  obtain ⟨w, hw⟩ := (reach_iff s g).2 hg
  intro hR
  let r : G → ULift.{u} Bool := fun v => ULift.up (decide (v = g))
  have hm : meetEquiv (tr s) r 0 (g - z) := fun i n => by
    show r ((fun v => v + s i)^[n] 0) = r ((fun v => v + s i)^[n] (g - z))
    rw [iterate_add, iterate_add, zero_add]
    refine congrArg ULift.up (decide_eq_decide.2 ⟨fun h => absurd ⟨i, n, h.symm⟩ hgU, fun h => ?_⟩)
    exact absurd ⟨i, n, sub_eq_zero.1 (by
      rw [show z - n • s i = -((g - z + n • s i) - g) by abel, h, sub_self, neg_zero])⟩ hzU
  have hj := congrArg ULift.down (hR _ r 0 (g - z) hm w)
  rw [run_tr, run_tr, hw, zero_add] at hj
  change decide (g = g) = decide (g - z + g = g) at hj
  have h3 : g - z + g = g := of_decide_eq_true (hj ▸ decide_eq_true rfl)
  exact hz (sub_eq_zero.1 (add_eq_right.1 h3)).symm

/-- **A single gap, on a finite group: every word's images are chain-linked.** -/
theorem connected_of_cofinite_gap [Finite G] (s : ι → G) {g : G} (hU : ∀ z, z ≠ g → U s z)
    (x y : G) : Relation.EqvGen (Link (tr s) x y) (x + g) (y + g) := by
  set d := y - x with hd
  have hy : y = x + d := by rw [hd]; abel
  by_cases hd0 : d = 0
  · rw [hy, hd0, add_zero]; exact Relation.EqvGen.refl _
  set m := addOrderOf d
  have hm : 0 < m := addOrderOf_pos d
  have step : ∀ k : ℕ, k + 1 < m →
      Relation.EqvGen (Link (tr s) x y) (x + g - (k + 1) • d) (x + g - k • d) := by
    intro k hk
    have hne : g - (k + 1) • d ≠ g := by
      intro h
      rw [sub_eq_self] at h
      exact (nsmul_ne_zero_of_lt_addOrderOf (by omega) hk) h
    obtain ⟨i, n, hn⟩ := hU _ hne
    refine Relation.EqvGen.rel _ _ ⟨i, n, ?_, ?_⟩
    · show x + g - (k + 1) • d = (fun v => v + s i)^[n] x
      rw [iterate_add, ← hn]; abel
    · show x + g - k • d = (fun v => v + s i)^[n] y
      rw [iterate_add, ← hn, hy, succ_nsmul]; abel
  have chain : ∀ k : ℕ, k < m → Relation.EqvGen (Link (tr s) x y) (x + g) (x + g - k • d) := by
    intro k
    induction k with
    | zero => intro _; simp only [zero_smul, sub_zero]; exact Relation.EqvGen.refl _
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans _ _ _ (step k hk).symm
  have hlast := chain (m - 1) (by omega)
  have : x + g - (m - 1) • d = y + g := by
    have h1 : (m - 1) • d + d = 0 := by
      rw [← succ_nsmul, Nat.sub_add_cancel hm, addOrderOf_nsmul_eq_zero]
    rw [eq_neg_of_add_eq_zero_left h1, hy]; abel
  rwa [this] at hlast

/-- **Translation families on a finite commutative group: robust exactly when each reached
element lies in `U` or is the only element outside it.** -/
theorem robust_iff_gaps [Finite G] (s : ι → G) :
    Robust.{u} (tr s) ↔
      ∀ g ∈ AddSubmonoid.closure (Set.range s), U s g ∨ ∀ z, z ≠ g → U s z := by
  constructor
  · intro hR g hg
    by_contra h
    push Not at h
    obtain ⟨hgU, z, hz, hzU⟩ := h
    exact not_robust_of_two_gaps s hg hgU hz hzU hR
  · intro h
    refine robust_iff_connected.2 fun x y w => ?_
    rw [run_tr, run_tr]
    rcases h _ ((reach_iff s _).1 ⟨w, rfl⟩) with ⟨i, n, hn⟩ | hU
    · rw [hn]
      exact Relation.EqvGen.rel _ _ ⟨i, n, (iterate_add _ _ _).symm, (iterate_add _ _ _).symm⟩
    · exact connected_of_cofinite_gap s hU x y

end ToE.TranslationGaps
