import Mathlib

/-!
# One time direction in every dimension (G08, premise P7)

`NewLaws2` derives signature (1, 3) from L10 (timelike directions exist and admit a time
orientation) together with L7 (D = 4). This file shows that the number of time directions does
not depend on L7: on ℝᴰ, for every D, L10 alone forces exactly one time direction.

`q D p` is the diagonal quadratic form on `Fin D → ℝ` with `p` negative (time) signs. An
orientation is a choice of future that is continuous on the timelike vectors and puts `v` and
`−v` on opposite sides.

* `no_timelike_zero`: with no time direction there are no timelike vectors.
* `no_orientation`: with two or more time directions there is no orientation, in every dimension;
  the rotation in the plane of two time directions joins `e₀` to `−e₀` through timelike vectors.
* `orientation_one`: with one time direction the sign of the time component is an orientation,
  in every dimension `D ≥ 1`.
* `one_time_realised`: one time direction has timelike vectors and an orientation.
* `one_time`: in every dimension, L10 forces exactly one time direction.

Classification for P7: exact (conditional derivation). Lorentzian signature, one time direction,
follows from L10 alone in every dimension; L7 fixes only the number of space directions. P7
narrows to two things: L10 itself (an arrow law, postulated), and the identification of the form
with physical spacetime. Sylvester's law (every non-degenerate form is a diagonal sign pattern in
some basis) is cited, not formalised; orientability over a whole manifold is a global condition
this pointwise result does not settle.
-/

namespace ToE.SignatureAnyDimension

/-- The diagonal form on `ℝᴰ` with `p` time signs. -/
def q (D p : ℕ) (v : Fin D → ℝ) : ℝ := ∑ i : Fin D, (if (i : ℕ) < p then -1 else 1) * v i ^ 2

/-- A time orientation: continuous on the timelike vectors, opposite on `v` and `−v`. -/
def Orientation (D p : ℕ) (f : (Fin D → ℝ) → Bool) : Prop :=
  ContinuousOn f {v | q D p v < 0} ∧ ∀ v, q D p v < 0 → f (-v) ≠ f v

/-- **No time direction: no timelike vectors.** -/
theorem no_timelike_zero (D : ℕ) (v : Fin D → ℝ) : ¬ q D 0 v < 0 := by
  unfold q
  simp only [Nat.not_lt_zero, ite_false, one_mul, not_lt]
  exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)

/-- **Two or more time directions: no orientation, in every dimension.** -/
theorem no_orientation (d p : ℕ) (hp : 2 ≤ p) : ¬ ∃ f, Orientation (d + 2) p f := by
  rintro ⟨f, hf, hflip⟩
  let γ : ℝ → Fin (d + 2) → ℝ := fun t i =>
    if (i : ℕ) = 0 then Real.cos t else if (i : ℕ) = 1 then Real.sin t else 0
  have hγ : ∀ t, q (d + 2) p (γ t) < 0 := by
    intro t
    have h0 : (0 : ℕ) < p := by omega
    have h1 : (1 : ℕ) < p := by omega
    unfold q
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [γ, h0, h1, Fin.val_succ]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hγc : Continuous γ := by
    refine continuous_pi fun i => ?_
    simp only [γ]
    split_ifs <;> fun_prop
  have hcont : ContinuousOn (f ∘ γ) (Set.Icc 0 Real.pi) :=
    hf.comp hγc.continuousOn (fun t _ => hγ t)
  have hconst := isPreconnected_Icc.constant hcont
    (Set.left_mem_Icc.2 Real.pi_pos.le) (Set.right_mem_Icc.2 Real.pi_pos.le)
  have hneg : γ Real.pi = -γ 0 := by
    funext i
    simp only [γ, Pi.neg_apply]
    split_ifs <;> simp
  have := hflip (γ 0) (hγ 0)
  simp only [Function.comp, hneg] at hconst
  exact this hconst.symm

/-- With one time direction a timelike vector has non-zero time component. -/
theorem time_component_ne_zero (d : ℕ) {v : Fin (d + 1) → ℝ} (hv : q (d + 1) 1 v < 0) :
    v 0 ≠ 0 := by
  intro h
  unfold q at hv
  rw [Fin.sum_univ_succ] at hv
  simp only [h, Fin.val_zero, zero_lt_one, ite_true, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, Fin.val_succ,
    zero_add] at hv
  have hs : 0 ≤ ∑ i : Fin d, (if (i : ℕ) + 1 < 1 then (-1 : ℝ) else 1) * v i.succ ^ 2 :=
    Finset.sum_nonneg fun i _ => by
      have : ¬ ((i : ℕ) + 1 < 1) := by omega
      simp only [this, ite_false, one_mul]
      exact sq_nonneg _
  linarith

/-- **One time direction: the sign of the time component is an orientation, in every
dimension.** -/
theorem orientation_one (d : ℕ) : ∃ f, Orientation (d + 1) 1 f := by
  refine ⟨fun v => decide (0 < v 0), ?_, ?_⟩
  · intro v hv
    have h0 : v 0 ≠ 0 := time_component_ne_zero d hv
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · apply Filter.EventuallyEq.continuousAt (y := false)
      filter_upwards [(continuous_apply 0).continuousAt.eventually (eventually_lt_nhds hneg)]
        with w hw
      simp [not_lt.2 hw.le]
    · apply Filter.EventuallyEq.continuousAt (y := true)
      filter_upwards [(continuous_apply 0).continuousAt.eventually (eventually_gt_nhds hpos)]
        with w hw
      simp [hw]
  · intro v hv
    have h0 : v 0 ≠ 0 := time_component_ne_zero d hv
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · simp [hneg]; linarith
    · simp [hpos]; linarith

/-- **One time direction is realised**: it has timelike vectors and an orientation. -/
theorem one_time_realised (d : ℕ) :
    (∃ v, q (d + 1) 1 v < 0) ∧ ∃ f, Orientation (d + 1) 1 f := by
  refine ⟨⟨Pi.single 0 1, ?_⟩, orientation_one d⟩
  unfold q
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

/-- **In every dimension, L10 forces exactly one time direction.** -/
theorem one_time (D p : ℕ) (hpD : p ≤ D) (hT : ∃ v, q D p v < 0)
    (hO : ∃ f, Orientation D p f) : p = 1 := by
  rcases Nat.lt_or_ge p 2 with h | h
  · interval_cases p
    · obtain ⟨v, hv⟩ := hT
      exact absurd hv (no_timelike_zero D v)
    · rfl
  · obtain ⟨d, rfl⟩ : ∃ d, D = d + 2 := ⟨D - 2, by omega⟩
    exact absurd hO (no_orientation d p h)

end ToE.SignatureAnyDimension
