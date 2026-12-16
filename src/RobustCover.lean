import RobustSaturation

/-!
# A sufficient criterion for robustness, and why it is not necessary (G11)

`LayerRobustness` shows that a single map is robust (`robust_of_single`), and `RobustSaturation`
that the saturation of any family is (`saturate_robust`). G11's next check asks for a structural
description of the robust families. This file gives one sufficient criterion that covers both,
and shows it does not characterise robustness.

* `Covered F`: every word of the family acts as an iterate of a single member.
* `robust_of_cover`: a covered family is robust. Meet equivalence reads every member's iterates,
  and the criterion makes those all the combined experiments.
* `single_covered`, `saturate_covered`: one map, and every saturation, are covered, so
  `robust_of_single` and `saturate_robust` are both instances.
* `robust_bool`: every nonempty family on a two-element set is robust (the step `n = 0` of any
  member already forces the readout to agree).
* `constSwap_not_covered`, `cover_not_necessary`: the family {constant `false`, negation} on
  `Bool` is robust, but its word "constant, then negation" (the constant `true`) is an iterate of
  neither member.

Classification for G11: sufficient condition with a separating example. Covering is sufficient
and not necessary, so robustness is not decided by whether single members generate every
combined experiment. With `robustness_depends_on_presentation`, the open question is a criterion
that is both necessary and sufficient beyond the decision criteria `robust_iff_bool` and
`robust_iff_subsets`.
-/

namespace ToE.RobustCover

open ToE.Composition ToE.FutureQuotient ToE.LayerRobustness ToE.RobustSaturation Function

universe u

variable {ι X : Type*}

/-- Every word acts as an iterate of a single member. -/
def Covered (F : ι → X → X) : Prop := ∀ w : List ι, ∃ i n, run F w = (F i)^[n]

/-- **A covered family is robust.** -/
theorem robust_of_cover {F : ι → X → X} (h : Covered F) : Robust.{u} F := by
  intro P r x y hm w
  obtain ⟨i, n, hw⟩ := h w
  rw [hw]
  exact hm i n

/-- **One map is covered.** -/
theorem single_covered (f : X → X) : Covered (fun (_ : Unit) => f) := fun w =>
  ⟨(), w.length, funext fun x => run_single f w x⟩

/-- **Every saturation is covered.** -/
theorem saturate_covered (F : ι → X → X) : Covered (saturate F) := fun v =>
  ⟨v.flatten, 1, funext fun x => by rw [run_saturate, iterate_one]; rfl⟩

/-- **Every nonempty family on a two-element set is robust.** -/
theorem robust_bool {ι : Type*} [Nonempty ι] (F : ι → Bool → Bool) : Robust.{u} F := by
  intro P r x y hm w
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h0 : r x = r y := hm i 0
  by_cases hxy : x = y
  · rw [hxy]
  · have hc : ∀ b, r b = r x := fun b => by
      rcases Bool.eq_false_or_eq_true b with hb | hb <;>
      rcases Bool.eq_false_or_eq_true x with hx | hx <;>
      rcases Bool.eq_false_or_eq_true y with hy | hy <;>
      simp_all
    rw [hc (run F w x), hc (run F w y)]

/-- The constant `false` and negation. -/
def constSwap : Bool → Bool → Bool
  | true => fun _ => false
  | false => not

theorem iterate_const (n : ℕ) (b : Bool) : (fun _ : Bool => false)^[n + 1] b = false := by
  rw [iterate_succ_apply']

theorem iterate_not_true (n : ℕ) : not^[n] true = !(not^[n] false) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih]

theorem iterate_not_false (n : ℕ) (h : not^[n] false = true) : not^[n] true = false := by
  rw [iterate_not_true, h]; rfl

/-- **Constant, then negation, is an iterate of neither member.** -/
theorem constSwap_not_covered : ¬ Covered constSwap := by
  intro h
  obtain ⟨i, n, hw⟩ := h [true, false]
  have hf := congrFun hw false
  have ht := congrFun hw true
  simp only [run, constSwap, Bool.not_false] at hf ht
  cases i with
  | true =>
    cases n with
    | zero => simp at hf
    | succ n => rw [iterate_const] at hf; exact absurd hf (by simp)
  | false =>
    exact absurd ht.symm (by rw [iterate_not_false n hf.symm]; simp)

/-- **Covering is sufficient and not necessary.** -/
theorem cover_not_necessary : Robust.{u} constSwap ∧ ¬ Covered constSwap :=
  ⟨robust_bool constSwap, constSwap_not_covered⟩

end ToE.RobustCover
