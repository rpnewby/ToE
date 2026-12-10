import UpperChainRankLaw
import FamilyCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# The remaining laws L10 to L13

Same treatment as `NewLaws`: each law is a postulate; what is proved is its consequence, a model,
and where possible why it is needed. Physical truth is not proved.

* **L10 arrow.** Timelike directions exist and admit a time orientation (a choice of future,
  continuous on the timelike vectors, putting v and −v on opposite sides); this realises the replay
  order of A0 as a past/future split, a link not formalised. Consequences: with no time direction
  there are no timelike vectors (`no_timelike_p0`); with two or more there is no orientation
  (`no_orientation`, any p ≥ 2); with one there is (`orientation_p1`); so with L7 (D = 4) the
  signature is (1, 3) (`signature_one_three`, Sylvester's law cited). Orientability on a whole
  manifold is a global condition this pointwise result does not settle. Falsified by a second time
  direction or a non-time-orientable spacetime region.
* **L11 unification.** The three gauge couplings meet at one scale. Consequences
  (`sm_running_refuted`, `mssm_B_value`): Standard-Model content gives B = 115/218 ≈ 0.53 against
  the required ≈ 0.72, so new light content must exist; minimal supersymmetric content gives
  B = 5/7 (arithmetic only). The test uses the 3/5 normalisation of b₁ (premise P3). Which content
  is not fixed, and L11 has no witness consistent with the canon: Canon P1279 records native
  supersymmetric pairing as absent. P8 stays open. Weakly falsifiable, since content can be added.
* **L12 balance.** A stipulated definition: transfers W between registrations are antisymmetric,
  W(x → y) = −W(y → x). Consequence (`balance`): Σ(W) = 0 over the complete structure, which is
  trivial given antisymmetry, with non-zero individual transfers possible
  (`balance_local_nonzero`). W is not otherwise defined and is not linked to burden, so the
  relation of balance to the burden sum stays open. The testable content is whether physical
  transfers are antisymmetric.
* **L13 readout coarse-graining.** Registrations are identified exactly when the readout cannot
  tell them apart; then transport is observational equivalence by definition, and for a linear
  readout the identified pairs are counted by the existing rank law (`readout_pairs` is
  `card_fibrePairs`). "Which coarse-graining" becomes "what is the readout", which stays open.
  Falsified by transport between registrations the readout distinguishes.
P17 Step 8 is a numerical programme obligation, not a law; it is tracked in the programme record.
-/

namespace ToE.NewLaws2

/-! ## L10 -/

def q13 (v : Fin 4 → ℝ) : ℝ := -(v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2
def q22 (v : Fin 4 → ℝ) : ℝ := -(v 0) ^ 2 - (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2

/-- One time direction: every timelike vector has non-zero time component, so the timelike
vectors split into v₀ > 0 and v₀ < 0, and v and −v always lie on opposite sides. -/
theorem one_time_has_arrow (v : Fin 4 → ℝ) (h : q13 v < 0) :
    v 0 ≠ 0 ∧ (0 < v 0 ↔ (-v) 0 < 0) := by
  refine ⟨fun h0 => ?_, ?_⟩
  · unfold q13 at h; rw [h0] at h; nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  · simp [Pi.neg_apply]

/-- Two time directions: e₀ and −e₀ are joined by a path of timelike vectors, so no global
past/future split of the timelike vectors separates them. -/
theorem two_times_no_arrow :
    let γ : ℝ → Fin 4 → ℝ := fun t => ![Real.cos t, Real.sin t, 0, 0]
    (∀ t, q22 (γ t) < 0) ∧ γ 0 = ![1, 0, 0, 0] ∧ γ Real.pi = ![-1, 0, 0, 0] := by
  refine ⟨fun t => ?_, ?_, ?_⟩
  · simp [q22]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

/-! ### Time orientation in every signature on ℝ⁴

`qp p` has p negative (time) signs. An orientation is a choice of future that is continuous on the
timelike vectors and puts v and −v on opposite sides. -/

def qp (p : ℕ) (v : Fin 4 → ℝ) : ℝ := ∑ i : Fin 4, (if (i : ℕ) < p then -1 else 1) * v i ^ 2

def Orientation (p : ℕ) (f : (Fin 4 → ℝ) → Bool) : Prop :=
  ContinuousOn f {v | qp p v < 0} ∧ ∀ v, qp p v < 0 → f (-v) ≠ f v

/-- No time direction: no timelike vectors. -/
theorem no_timelike_p0 (v : Fin 4 → ℝ) : ¬ qp 0 v < 0 := by
  simp only [qp, Fin.sum_univ_four]; simp; positivity

/-- Two or more time directions: no orientation. The rotation in the (e₀, e₁) plane is a
continuous timelike path from e₀ to −e₀, so any orientation is constant along it. -/
theorem no_orientation (p : ℕ) (hp : 2 ≤ p) : ¬ ∃ f, Orientation p f := by
  rintro ⟨f, hf, hflip⟩
  let γ : ℝ → Fin 4 → ℝ := fun t => ![Real.cos t, Real.sin t, 0, 0]
  have hγ : ∀ t, qp p (γ t) < 0 := by
    intro t
    have h0 : (0 : ℕ) < p := by omega
    have h1 : (1 : ℕ) < p := by omega
    simp only [qp, Fin.sum_univ_four, γ]
    simp [h0, h1]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hγc : Continuous γ := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [γ] <;> fun_prop
  have hcont : ContinuousOn (f ∘ γ) (Set.Icc 0 Real.pi) :=
    hf.comp hγc.continuousOn (fun t _ => hγ t)
  have hconst := isPreconnected_Icc.constant hcont
    (Set.left_mem_Icc.2 Real.pi_pos.le) (Set.right_mem_Icc.2 Real.pi_pos.le)
  have hneg : γ Real.pi = -γ 0 := by
    ext i; fin_cases i <;> simp [γ]
  have := hflip (γ 0) (hγ 0)
  simp only [Function.comp, hneg] at hconst
  exact this hconst.symm

/-- One time direction: the sign of the time component is an orientation. -/
theorem orientation_p1 : ∃ f, Orientation 1 f := by
  refine ⟨fun v => decide (0 < v 0), ?_, ?_⟩
  · intro v hv
    have hq : qp 1 v < 0 := hv
    have h0 : v 0 ≠ 0 := by
      intro h; simp only [qp, Fin.sum_univ_four] at hq; simp [h] at hq
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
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
    have h0 : v 0 ≠ 0 := by
      intro h; simp only [qp, Fin.sum_univ_four] at hv; simp [h] at hv
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · simp [hneg]; linarith
    · simp [hpos]; linarith

/-- With L7 (D = 4) and L10 (timelike vectors exist and admit an orientation), the number of time
directions is 1: signature (1, 3). The reduction of a non-degenerate quadratic form to a diagonal
sign pattern with the time signs first is Sylvester's law (cited). -/
theorem signature_one_three (p : ℕ) (hp : p ≤ 4) (hT : ∃ v, qp p v < 0)
    (hO : ∃ f, Orientation p f) : p = 1 := by
  rcases Nat.lt_or_ge p 2 with h | h
  · interval_cases p
    · obtain ⟨v, hv⟩ := hT; exact absurd hv (no_timelike_p0 v)
    · rfl
  · exact absurd hO (no_orientation p h)

/-! ## L11 -/

theorem mssm_B_value : ((1 : ℚ) - (-3)) / ((33/5 : ℚ) - 1) = 5 / 7 := by norm_num

/-! ## L12 -/

theorem balance {α : Type*} [Fintype α] (W : α → α → ℚ) (h : ∀ x y, W y x = -W x y) :
    ∑ x, ∑ y, W x y = 0 := by
  have hs : ∑ x, ∑ y, W x y = ∑ x, ∑ y, W y x := Finset.sum_comm
  have hn : ∑ x, ∑ y, W y x = -∑ x, ∑ y, W x y := by
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h x y]
    simp only [Finset.sum_neg_distrib]
  linarith

theorem balance_local_nonzero :
    let W : Fin 2 → Fin 2 → ℚ := fun x y => if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 0 then -1 else 0
    (∀ x y, W y x = -W x y) ∧ W 0 1 ≠ 0 ∧ ∑ x, ∑ y, W x y = 0 := by
  refine ⟨?_, by simp, by simp [Fin.sum_univ_two]⟩
  intro x y; fin_cases x <;> fin_cases y <;> simp

/-! ## L13 -/

theorem readout_pairs {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [DecidableEq W]
    (q : V →+ W) :
    Fintype.card {p : V × V // q p.1 = q p.2} = Fintype.card V * Fintype.card {k : V // q k = 0} :=
  GM.UpperChain.card_fibrePairs q

end ToE.NewLaws2
