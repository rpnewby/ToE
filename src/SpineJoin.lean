import Mathlib
import OperatorSpine

/-!
# Joining the counting κ to the operator spine

`OperatorSpine` proves the EKOS operator records' structure: κ a normal cone, τ a skew coupling,
σ a subgradient, ω the resolvent, whose fixed points are exactly the zeros of κ + τ + σ
(`resolvent_fixed_iff_zero`). `KappaFormation` and `ReplayFixed` give the counting κ: a completed,
single-valued, separating registration, which at closure is a bijection (`reentry_forces_bijection`).
The EKOS records do not name the feasible set K, the coupling A or the potential Φ.

Here they are taken from the chain, not chosen to fit. On `n` possibilities and `n` marks:

* K is the closure feasibility set: registration matrices that are nonnegative with every row
  summing to one (F, C relaxed) and every column summing to one (R at closure), i.e. the doubly
  stochastic matrices.
* σ is any linear forcing Φ(x) = ⟪c, x⟫.
* τ is κ acting on registration states by relabelling both sides, A = (κ × κ)⁎, coupled with its
  adjoint, L = A − A⋆.

Results:

* `zero_linear_iff`: for any set K, the zeros of κ + σ with linear forcing are exactly the
  minimisers of ⟪c, ·⟫ on K.
* `exists_completed_zero` (Birkhoff–von Neumann): every forcing has a zero of κ + σ that is a
  completed registration (a permutation matrix).
* `unique_zero_is_completed`: when the zero is unique it is a completed registration.
* `completed_unique_zero`: every completed registration is the unique zero for its own forcing.
* `tau_skew`, `tau_monotone`: κ self-action coupled with its adjoint is skew, hence monotone: the
  7 December τ (κ self-action) has the EKOS form (a coupling through A and A*).
* `tau_vanishes_at_completed`: τ does no work at the completed state of its own κ.
* `completed_zero_full`: the completed registration is a zero of the full κ + τ + σ, hence a fixed
  point of ω (`resolvent_fixed_iff_zero`).
-/

noncomputable section

namespace ToE.SpineJoin

open ToE.OperatorSpine Matrix
open scoped InnerProductSpace

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The state space: real registration weights on possibility–mark pairs. -/
abbrev E (n : Type) [Fintype n] := EuclideanSpace ℝ (n × n)

/-- A registration matrix as a point of the state space. -/
def toE (M : Matrix n n ℝ) : E n := WithLp.toLp 2 (fun p : n × n => M p.1 p.2)

theorem toE_apply (M : Matrix n n ℝ) (p : n × n) : toE M p = M p.1 p.2 := rfl

theorem inner_toE (A B : Matrix n n ℝ) :
    ⟪toE A, toE B⟫_ℝ = ∑ i, ∑ j, A i j * B i j := by
  simp [toE, PiLp.inner_apply, Fintype.sum_prod_type, mul_comm]

theorem toE_add (A B : Matrix n n ℝ) : toE (A + B) = toE A + toE B := rfl

theorem toE_smul (a : ℝ) (A : Matrix n n ℝ) : toE (a • A) = a • toE A := rfl

/-- The closure feasibility set K: doubly stochastic registration matrices. -/
def K (n : Type) [Fintype n] [DecidableEq n] : Set (E n) :=
  toE '' (doublyStochastic ℝ n : Set (Matrix n n ℝ))

/-- σ with linear forcing. -/
def linForce {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (c : F) : F → ℝ :=
  fun y => ⟪c, y⟫_ℝ

/-- For any feasible set, the zeros of κ + σ with linear forcing are the minimisers. -/
theorem zero_linear_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (S : Set F) (c x : F) :
    (0 : F) ∈ addOp (normalCone S) (subdiff (linForce c)) x ↔
      x ∈ S ∧ ∀ y ∈ S, ⟪c, x⟫_ℝ ≤ ⟪c, y⟫_ℝ := by
  constructor
  · rintro ⟨u, ⟨hx, hu⟩, g, hg, h0⟩
    refine ⟨hx, fun y hy => ?_⟩
    have h1 := hu y hy
    have h2 := hg y
    have hug : u = -g := eq_neg_of_add_eq_zero_left h0.symm
    rw [hug, inner_neg_left] at h1
    simp only [linForce] at h2
    linarith
  · rintro ⟨hx, hmin⟩
    refine ⟨-c, ⟨hx, fun y hy => ?_⟩, c, fun y => ?_, by simp⟩
    · rw [inner_neg_left, inner_sub_right]; linarith [hmin y hy]
    · simp only [linForce]; rw [inner_sub_right]; linarith

/-- A zero of κ + σ on the closure feasibility set. -/
def IsZero (c x : E n) : Prop := (0 : E n) ∈ addOp (normalCone (K n)) (subdiff (linForce c)) x

/-- A completed registration at closure, as a state. -/
def completed (σ : Equiv.Perm n) : E n := toE (σ.permMatrix ℝ)

/-- Every linear forcing has a zero of κ + σ that is a completed registration. -/
theorem exists_completed_zero (c : E n) : ∃ σ : Equiv.Perm n, IsZero c (completed σ) := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm n => ⟪c, completed σ⟫_ℝ) Finset.univ_nonempty
  refine ⟨σ, (zero_linear_iff _ _ _).2 ⟨⟨_, permMatrix_mem_doublyStochastic, rfl⟩, ?_⟩⟩
  rintro y ⟨M, hM, rfl⟩
  have hM' : M ∈ convexHull ℝ {P | ∃ τ : Equiv.Perm n, τ.permMatrix ℝ = P} := by
    rw [← doublyStochastic_eq_convexHull_permMatrix]; exact hM
  have hconv : Convex ℝ {M : Matrix n n ℝ | ⟪c, completed σ⟫_ℝ ≤ ⟪c, toE M⟫_ℝ} := by
    intro A hA B hB a b ha hb hab
    simp only [Set.mem_setOf_eq, toE_add, toE_smul, inner_add_right, inner_smul_right] at *
    have e : a * ⟪c, completed σ⟫_ℝ + b * ⟪c, completed σ⟫_ℝ = ⟪c, completed σ⟫_ℝ := by
      rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left hA ha, mul_le_mul_of_nonneg_left hB hb]
  refine convexHull_min ?_ hconv hM'
  rintro P ⟨τ, rfl⟩
  exact hσ τ (Finset.mem_univ _)

/-- A unique zero of κ + σ is a completed registration. -/
theorem unique_zero_is_completed (c x : E n) (huniq : ∀ y, IsZero c y → y = x) :
    ∃ σ : Equiv.Perm n, x = completed σ := by
  obtain ⟨σ, hσ⟩ := exists_completed_zero c
  exact ⟨σ, (huniq _ hσ).symm⟩

theorem permMatrix_entry (σ : Equiv.Perm n) (i j : n) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

theorem sum_entries {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n) :
    ∑ i, ∑ j, M i j = Fintype.card n := by
  simp [sum_row_of_mem_doublyStochastic hM]

theorem inner_completed_self (σ : Equiv.Perm n) :
    ⟪completed σ, completed σ⟫_ℝ = Fintype.card n := by
  rw [completed, inner_toE, ← sum_entries (permMatrix_mem_doublyStochastic (σ := σ))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [permMatrix_entry]; split_ifs <;> simp

theorem inner_self_le {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n) :
    ⟪toE M, toE M⟫_ℝ ≤ Fintype.card n := by
  rw [inner_toE, ← sum_entries hM]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h0 := nonneg_of_mem_doublyStochastic hM (i := i) (j := j)
  have h1 := le_one_of_mem_doublyStochastic hM (i := i) (j := j)
  nlinarith

theorem inner_completed_le (σ : Equiv.Perm n) {M : Matrix n n ℝ}
    (hM : M ∈ doublyStochastic ℝ n) : ⟪completed σ, toE M⟫_ℝ ≤ Fintype.card n := by
  rw [completed, inner_toE, ← sum_entries hM]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h0 := nonneg_of_mem_doublyStochastic hM (i := i) (j := j)
  rw [permMatrix_entry]; split_ifs <;> simp [h0]

/-- Every completed registration is the unique zero of κ + σ for its own forcing. -/
theorem completed_unique_zero (σ : Equiv.Perm n) :
    IsZero (-completed σ) (completed σ) ∧
      ∀ y, IsZero (-completed σ) y → y = completed σ := by
  constructor
  · refine (zero_linear_iff _ _ _).2 ⟨⟨_, permMatrix_mem_doublyStochastic, rfl⟩, ?_⟩
    rintro y ⟨M, hM, rfl⟩
    rw [inner_neg_left, inner_neg_left, inner_completed_self]
    linarith [inner_completed_le σ hM]
  · intro y hy
    obtain ⟨⟨M, hM, rfl⟩, hmin⟩ := (zero_linear_iff _ _ _).1 hy
    have h1 := hmin (completed σ) ⟨_, permMatrix_mem_doublyStochastic (σ := σ), rfl⟩
    rw [inner_neg_left, inner_neg_left, inner_completed_self] at h1
    have h2 := inner_self_le hM
    have h3 := inner_completed_self σ
    have hz : ⟪toE M - completed σ, toE M - completed σ⟫_ℝ ≤ 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (completed σ) (toE M)]
      change ⟪toE M, toE M⟫_ℝ - ⟪completed σ, toE M⟫_ℝ -
        (⟪completed σ, toE M⟫_ℝ - ⟪completed σ, completed σ⟫_ℝ) ≤ 0
      linarith
    exact sub_eq_zero.1 (real_inner_self_nonpos.1 hz)

/-! ## τ: κ self-action on states -/

/-- κ acting on registration states by relabelling possibilities and marks. -/
def selfAction (σ : Equiv.Perm n) : E n ≃ₗᵢ[ℝ] E n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (σ.prodCongr σ)

/-- τ: the self-action coupled with its adjoint, L = A − A⋆. -/
def tau (σ : Equiv.Perm n) : E n →L[ℝ] E n :=
  (selfAction σ).toContinuousLinearEquiv.toContinuousLinearMap -
    (selfAction σ).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem tau_skew (σ : Equiv.Perm n) (x : E n) : ⟪tau σ x, x⟫_ℝ = 0 := by
  have h : ⟪selfAction σ x, x⟫_ℝ = ⟪(selfAction σ).symm x, x⟫_ℝ :=
    calc ⟪selfAction σ x, x⟫_ℝ = ⟪selfAction σ x, selfAction σ ((selfAction σ).symm x)⟫_ℝ := by
          rw [(selfAction σ).apply_symm_apply]
      _ = ⟪x, (selfAction σ).symm x⟫_ℝ := (selfAction σ).inner_map_map _ _
      _ = ⟪(selfAction σ).symm x, x⟫_ℝ := real_inner_comm _ _
  simp [tau, inner_sub_left, h]

theorem tau_monotone (σ : Equiv.Perm n) : Mono (linOp (tau σ)) :=
  skew_monotone _ (tau_skew σ)

theorem selfAction_completed (σ : Equiv.Perm n) : selfAction σ (completed σ) = completed σ := by
  ext ⟨i, j⟩
  simp [selfAction, completed, toE, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.eq_symm_apply]

theorem tau_vanishes_at_completed (σ : Equiv.Perm n) : tau σ (completed σ) = 0 := by
  have h := selfAction_completed σ
  have h' : (selfAction σ).symm (completed σ) = completed σ := by
    conv_lhs => rw [← h]
    exact (selfAction σ).symm_apply_apply _
  simp [tau, h, h']

/-- The completed registration is a zero of the full κ + τ + σ for its own forcing. -/
theorem completed_zero_full (σ : Equiv.Perm n) :
    (0 : E n) ∈ addOp (addOp (normalCone (K n)) (linOp (tau σ)))
      (subdiff (linForce (-completed σ))) (completed σ) := by
  obtain ⟨u, hu, g, hg, h0⟩ := (completed_unique_zero σ).1
  refine ⟨u, ⟨u, hu, 0, ?_, by simp⟩, g, hg, h0⟩
  show (0 : E n) ∈ ({tau σ (completed σ)} : Set (E n))
  rw [tau_vanishes_at_completed]; rfl

end ToE.SpineJoin

end
