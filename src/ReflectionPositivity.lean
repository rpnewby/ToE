import Mathlib

/-!
# Reflection positivity of a transfer with finitely many modes (G07, first unit)

The open P17 Step 8 obligation (recorded in EKOS as `gm:research:p17:negative-results-and-continuity`)
is to prove that the reflection form is positive semidefinite on finite real combinations of
physical positive-time histories; the sign `η` is recorded as unresolved. This file makes that
obligation exact for a symmetric transfer resolved into finitely many modes, with eigenvalues
`λ : Fin k → ℝ`, acting on `Fin k → ℝ` by `(T v) i = λ i * v i`.

A positive-time history is a finite family of states `v 0, …, v N`, `v s` placed at time `s`.
Time reflection pairs the state at time `s` with the state at time `t` across the separation
`s + t + c`, where `c = 0` for reflection through a time slice and `c = 1` for reflection through
the link between two slices. The reflection form is
`form λ c v = ∑ s, ∑ t, ⟪v s, T ^ (s + t + c) v t⟫`.

## Results

* `form_eq`: the reflection form is `∑ i, λ i ^ c * (∑ s, λ i ^ s * v s i) ^ 2`.
* `site_rp`: reflection through a time slice is always positive (`c = 0`), whatever the signs.
* `link_rp_iff`: reflection through a link (`c = 1`) is positive on all histories iff every
  eigenvalue is non-negative.
* `link_rp_fails`: a negative eigenvalue makes the form negative on a single-time history in its
  mode.
* `link_null_iff`: when every eigenvalue is non-negative, a history has zero reflection norm iff
  in every mode with a positive eigenvalue its amplitude `∑ s, λ i ^ s * v s i` vanishes. The
  physical space is reconstructed on the modes with positive eigenvalue; modes with eigenvalue
  `0` are null.

Classification: exact reduction (an equivalence). For such a transfer the Step 8 positivity
obligation is equivalent to non-negativity of the spectrum. A negative eigenvalue is a certified
obstruction to link reflection positivity, and (`TimeGenerator`, rpnewby/ToE#65) also to any
calibration of its mode. Not shown: the binding of the physical cylinder amplitude to the
reflection-fixed reader (the other Step 8 obligation); whether the native transfer is symmetric
with finitely many modes; the sign of its eigenvalues, or how the unresolved `η` fixes it;
infinitely many modes.
-/

namespace ToE.ReflectionPositivity

open Finset

variable {k : ℕ} (lam : Fin k → ℝ)

/-- The reflection form of a history `v 0, …, v N` with separation offset `c`. -/
def form (c N : ℕ) (v : Fin (N + 1) → Fin k → ℝ) : ℝ :=
  ∑ s : Fin (N + 1), ∑ t : Fin (N + 1), ∑ i : Fin k,
    v s i * (lam i ^ ((s : ℕ) + t + c) * v t i)

/-- The amplitude of a history in mode `i`. -/
def amp {N : ℕ} (v : Fin (N + 1) → Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ s : Fin (N + 1), lam i ^ (s : ℕ) * v s i

/-- **The reflection form, mode by mode.** -/
theorem form_eq (c N : ℕ) (v : Fin (N + 1) → Fin k → ℝ) :
    form lam c N v = ∑ i : Fin k, lam i ^ c * amp lam v i ^ 2 := by
  unfold form amp
  have h : ∀ s t : Fin (N + 1), ∑ i : Fin k, v s i * (lam i ^ ((s : ℕ) + t + c) * v t i) =
      ∑ i : Fin k, lam i ^ c * ((lam i ^ (s : ℕ) * v s i) * (lam i ^ (t : ℕ) * v t i)) := by
    intro s t
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add, pow_add]
    ring
  simp_rw [h]
  calc ∑ s : Fin (N + 1), ∑ t : Fin (N + 1), ∑ i : Fin k,
        lam i ^ c * ((lam i ^ (s : ℕ) * v s i) * (lam i ^ (t : ℕ) * v t i))
      = ∑ s : Fin (N + 1), ∑ i : Fin k, ∑ t : Fin (N + 1),
        lam i ^ c * ((lam i ^ (s : ℕ) * v s i) * (lam i ^ (t : ℕ) * v t i)) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ i : Fin k, ∑ s : Fin (N + 1), ∑ t : Fin (N + 1),
        lam i ^ c * ((lam i ^ (s : ℕ) * v s i) * (lam i ^ (t : ℕ) * v t i)) := Finset.sum_comm
    _ = _ := by simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]

/-- **Reflection through a time slice is always positive.** -/
theorem site_rp (N : ℕ) (v : Fin (N + 1) → Fin k → ℝ) : 0 ≤ form lam 0 N v := by
  rw [form_eq]
  exact Finset.sum_nonneg fun i _ => by simpa using sq_nonneg (amp lam v i)

/-- **Reflection through a link is positive on all histories iff the spectrum is
non-negative.** -/
theorem link_rp_iff :
    (∀ N (v : Fin (N + 1) → Fin k → ℝ), 0 ≤ form lam 1 N v) ↔ ∀ i, 0 ≤ lam i := by
  constructor
  · intro h i
    have := h 0 (fun _ => Pi.single i 1)
    rw [form_eq] at this
    simpa [amp, Pi.single_apply, Finset.sum_ite_eq'] using this
  · intro h N v
    rw [form_eq]
    exact Finset.sum_nonneg fun i _ => by
      rw [pow_one]; exact mul_nonneg (h i) (sq_nonneg _)

/-- **A negative eigenvalue breaks link reflection positivity** on a single-time history in its
mode. -/
theorem link_rp_fails {i : Fin k} (hi : lam i < 0) :
    form lam 1 0 (fun _ => Pi.single i 1) < 0 := by
  rw [form_eq]
  simpa [amp, Pi.single_apply, Finset.sum_ite_eq'] using hi

/-- **Null histories.** With a non-negative spectrum, a history has zero link reflection norm
iff its amplitude vanishes in every mode with a positive eigenvalue. -/
theorem link_null_iff (h : ∀ i, 0 ≤ lam i) (N : ℕ) (v : Fin (N + 1) → Fin k → ℝ) :
    form lam 1 N v = 0 ↔ ∀ i, 0 < lam i → amp lam v i = 0 := by
  rw [form_eq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
    rw [pow_one]; exact mul_nonneg (h i) (sq_nonneg _)]
  constructor
  · intro hz i hi
    have := hz i (Finset.mem_univ i)
    rw [pow_one] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((mul_eq_zero.1 this).resolve_left hi.ne')
  · intro hz i _
    rw [pow_one]
    rcases (h i).lt_or_eq with hi | hi
    · rw [hz i hi]; ring
    · rw [← hi]; ring

end ToE.ReflectionPositivity
