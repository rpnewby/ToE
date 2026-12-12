import Mathlib
import ContinuumBarrier

/-!
# The bridge's scale reading registers U(1)

`ContinuumBarrier` shows that no registration of U(1) satisfies the six conditions in either
reading. The bridge law reads a replay as "a step of resolution (scale)". Taking that literally:
at replay t, a point z of the circle is registered by its dyadic arc,
mark t z = ⌊2^t · u z⌋ with u z = (arg z + π)/(2π) ∈ (0, 1].

* `scale_O`, `scale_A`, `scale_C`, `scale_F`: two possibilities, finitely many marks in use
  (at most 2^t + 1), one mark each, every point registered, at every replay.
* `scale_refines`: persistence holds as refinement: the mark at t is the mark at t + 1 halved,
  so each replay coarse-grains the next.
* `scale_history_separates`: two points with the same arcs at every scale are equal, so
  separation holds in the limit.
* `scale_not_R`, `scale_not_S`: by the barrier, separation fails at every finite replay and
  literal persistence fails.

So U(1) is registered exactly as the limit of finite registrations, each satisfying O, A, C
and F, related by refinement. That is the limit premise `TauCircle` needed, derived from the
bridge's reading of replays as scale. The cost is precise: R holds only in the limit, and S
holds as refinement, not as literal persistence of marks.
-/

namespace ToE.ScaleRegistration

open ToE.SixConditions ToE.ContinuumBarrier Real

noncomputable def u (z : Circle) : ℝ := (Complex.arg z + π) / (2 * π)

theorem u_pos (z : Circle) : 0 < u z := by
  unfold u
  have := Complex.neg_pi_lt_arg (z : ℂ)
  apply div_pos <;> linarith [pi_pos]

theorem u_le_one (z : Circle) : u z ≤ 1 := by
  unfold u
  rw [div_le_one (by linarith [pi_pos])]
  have := Complex.arg_le_pi (z : ℂ)
  linarith

noncomputable def mark (t : Nat) (z : Circle) : ℕ := ⌊(2 : ℝ) ^ t * u z⌋₊

noncomputable abbrev scale : System where
  Ω := Circle
  Λ := ℕ
  reg z l t := l = mark t z

theorem scale_O : CondO scale := by
  have : Infinite Circle := ToE.TauCircle.circle_infinite
  obtain ⟨a, b, h⟩ := exists_pair_ne Circle
  exact ⟨a, b, h⟩

theorem scale_C (t : Nat) : CAt scale t := by
  intro _ l m hl hm; simp only at hl hm; rw [hl, hm]

theorem scale_F (t : Nat) : FAt scale t := fun _ => ⟨_, rfl⟩

theorem scale_A (t : Nat) : AAt scale t := by
  refine ⟨List.range (2 ^ t + 1), fun z l hl => ?_⟩
  simp only at hl
  rw [hl, List.mem_range, Nat.lt_succ_iff, mark]
  apply Nat.floor_le_of_le
  have h1 := u_le_one z
  have h2 : (0 : ℝ) ≤ 2 ^ t := by positivity
  calc (2 : ℝ) ^ t * u z ≤ 2 ^ t * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = ((2 ^ t : ℕ) : ℝ) := by push_cast; ring

theorem scale_refines (t : Nat) (z : Circle) : mark t z = mark (t + 1) z / 2 := by
  unfold mark
  rw [← Nat.floor_div_ofNat]
  congr 1
  rw [pow_succ]
  field_simp

theorem u_injective : Function.Injective u := by
  intro z w h
  unfold u at h
  have hπ : (2 * π) ≠ 0 := by positivity
  have harg : Complex.arg z = Complex.arg w := by
    field_simp at h
    linarith
  apply Circle.ext
  apply Complex.ext_norm_arg
  · simp
  · exact harg

theorem scale_history_separates : HistorySeparates scale := by
  intro z w h
  have hm : ∀ t, mark t z = mark t w := fun t => ((h t (mark t z)).1 rfl).symm ▸ rfl
  apply u_injective
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1 / (u w - u z)) (by norm_num : (1 : ℝ) < 2)
    have hd : 0 < u w - u z := by linarith
    have hstep : (2 : ℝ) ^ t * u z + 1 ≤ 2 ^ t * u w := by
      rw [div_lt_iff₀ hd] at ht
      nlinarith
    have hfl : mark t z + 1 ≤ mark t w := by
      unfold mark
      rw [← Nat.floor_add_one (by have := u_pos z; positivity)]
      exact Nat.floor_le_floor hstep
    rw [hm t] at hfl
    omega
  · obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1 / (u z - u w)) (by norm_num : (1 : ℝ) < 2)
    have hd : 0 < u z - u w := by linarith
    have hstep : (2 : ℝ) ^ t * u w + 1 ≤ 2 ^ t * u z := by
      rw [div_lt_iff₀ hd] at ht
      nlinarith
    have hfl : mark t w + 1 ≤ mark t z := by
      unfold mark
      rw [← Nat.floor_add_one (by have := u_pos w; positivity)]
      exact Nat.floor_le_floor hstep
    rw [hm t] at hfl
    omega

theorem scale_not_R (t : Nat) : ¬ RAt scale t := by
  intro hR
  have hfin := finite_of_RAF scale t hR (scale_A t) (scale_F t)
  have hinf : Infinite Circle := ToE.TauCircle.circle_infinite
  exact not_finite Circle

theorem scale_not_S : ¬ Always (SAt scale) := by
  intro hS
  have hfin := finite_of_history scale hS scale_C 0 (scale_F 0) (scale_A 0)
    scale_history_separates
  have hinf : Infinite Circle := ToE.TauCircle.circle_infinite
  exact not_finite Circle

end ToE.ScaleRegistration
