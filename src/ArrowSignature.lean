import Mathlib
import NewLaws2

/-!
# L10 from the arrow: one time direction

`NativeLaws.arrow_unique` shows persistence S makes the record grow in exactly one direction
of the replay order. `NewLaws2.signature_one_three` shows a signature with a timelike vector
and a continuous orientation of the timelike cone has p = 1. This file joins them.

Suppose the record's growth rate along a direction v is a linear functional g(v) (the record
count varies differentiably), and the record grows, forwards or backwards, along every
timelike direction (no timelike direction is static: the arrow of `arrow_unique` is seen along
every replay line). Then
* `arrow_orientation`: "v points to record growth", decide (0 < g v), is a continuous
  orientation of the timelike cone;
* `arrow_signature` (L10): if some direction is timelike, p = 1;
* `arrow_exists_one`: for p = 1 such a g exists (the time coordinate), so the premise is
  consistent and does not force p = 1 by itself being empty.

Remaining identification: that the record's growth rate is linear in the direction, and that
timelike directions are the replay directions.
-/

namespace ToE.ArrowSignature

open ToE.NewLaws2

/-- A growth rate nonzero on the timelike cone orients it. -/
theorem arrow_orientation (p : ℕ) (g : (Fin 4 → ℝ) →L[ℝ] ℝ)
    (hg : ∀ v, qp p v < 0 → g v ≠ 0) :
    Orientation p (fun v => decide (0 < g v)) := by
  constructor
  · intro v hv
    have h0 : g v ≠ 0 := hg v hv
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · apply Filter.EventuallyEq.continuousAt (y := false)
      filter_upwards [g.continuous.continuousAt.eventually (eventually_lt_nhds hneg)] with w hw
      simp [not_lt.2 hw.le]
    · apply Filter.EventuallyEq.continuousAt (y := true)
      filter_upwards [g.continuous.continuousAt.eventually (eventually_gt_nhds hpos)] with w hw
      simp [hw]
  · intro v hv
    have h0 : g v ≠ 0 := hg v hv
    simp only [map_neg]
    rcases lt_or_gt_of_ne h0 with h | h
    · simp [h, not_lt.2 h.le, (by linarith : (0:ℝ) < -g v)]
    · simp [h, (by linarith : -g v < 0), not_lt.2 (by linarith : -g v ≤ 0)]

/-- L10: a record that grows along every timelike direction, at a rate linear in the
direction, leaves exactly one time direction. -/
theorem arrow_signature (p : ℕ) (hp : p ≤ 4) (g : (Fin 4 → ℝ) →L[ℝ] ℝ)
    (hT : ∃ v, qp p v < 0) (hg : ∀ v, qp p v < 0 → g v ≠ 0) : p = 1 :=
  signature_one_three p hp hT ⟨_, arrow_orientation p g hg⟩

/-- For p = 1 the time coordinate is such a growth rate. -/
theorem arrow_exists_one :
    ∃ g : (Fin 4 → ℝ) →L[ℝ] ℝ, ∀ v, qp 1 v < 0 → g v ≠ 0 := by
  refine ⟨ContinuousLinearMap.proj 0, fun v hv h0 => ?_⟩
  simp only [ContinuousLinearMap.proj_apply] at h0
  simp [qp, Fin.sum_univ_four, h0] at hv
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

end ToE.ArrowSignature
