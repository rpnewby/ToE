import Mathlib

/-!
# Which inner automorphisms preserve the observables (G05)

`ObservableAutomorphism` shows that every automorphism of the commutative observable algebra
(functions on the states, here the diagonal matrices) is a state permutation. G05's next check
asks which automorphisms of the full matrix algebra preserve that observable algebra. Every
automorphism of a matrix algebra over a field is inner (Skolem-Noether; not in this Mathlib), so
this file treats conjugation by an invertible matrix `P`.

* `PreservesDiagonal P`: for every diagonal `D` there is a diagonal `D'` with `P D = D' P`, that
  is, `P D P⁻¹` is diagonal.
* `Monomial P`: one nonzero entry in each column, on the rows of a permutation `σ`.
* `row_single`: if `P` preserves the diagonal matrices, every row that meets column `j` vanishes
  outside column `j`.
* `col_ne`: an invertible matrix has a nonzero entry in each column.
* `monomial_of_preserves`, `preserves_of_monomial`, `preserves_iff_monomial`: an invertible `P`
  preserves the diagonal matrices exactly when it is monomial, a permutation times an invertible
  diagonal.
* `monomial_mul_diagonal`, `conj_diagonal`: conjugation by a monomial `P` acts on the observables
  as the state permutation `d ↦ d ∘ σ⁻¹`; the diagonal factor (the phases) acts trivially.

Classification for G05: exact characterisation. The operator-level symmetries that preserve the
record observables are state permutations up to a diagonal of phases, and on the observables
they act only as the permutation. The continuous part, the torus of invertible diagonals, is
invisible on the observables, so no continuous group acts nontrivially on the record through
conjugations, consistent with `SymmetryLocus` and `SUNRootClosed`.
-/

namespace ToE.MonomialNormaliser

open Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Conjugation by `P` maps diagonal matrices to diagonal matrices. -/
def PreservesDiagonal (P : Matrix n n K) : Prop :=
  ∀ d : n → K, ∃ d' : n → K, P * diagonal d = diagonal d' * P

/-- One nonzero entry in each column, on the rows of a permutation. -/
def Monomial (P : Matrix n n K) : Prop :=
  ∃ σ : Equiv.Perm n, ∀ i j, P i j ≠ 0 ↔ i = σ j

/-- **A row meeting column `j` vanishes outside column `j`.** -/
theorem row_single {P : Matrix n n K} (h : PreservesDiagonal P) {i j : n} (hij : P i j ≠ 0) :
    ∀ k, k ≠ j → P i k = 0 := by
  obtain ⟨d', hd⟩ := h (Pi.single j 1)
  have hj := congrFun (congrFun hd i) j
  rw [mul_diagonal, diagonal_mul, Pi.single_eq_same, mul_one] at hj
  have hd1 : d' i = 1 := mul_right_cancel₀ hij (by rw [one_mul]; exact hj.symm)
  intro k hk
  have hk' := congrFun (congrFun hd i) k
  rw [mul_diagonal, diagonal_mul, Pi.single_eq_of_ne hk, mul_zero, hd1, one_mul] at hk'
  exact hk'.symm

/-- **An invertible matrix has a nonzero entry in every column.** -/
theorem col_ne {P : Matrix n n K} (hP : IsUnit P) (j : n) : ∃ i, P i j ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 : (P⁻¹ * P) j j = 1 := by
    rw [nonsing_inv_mul P ((isUnit_iff_isUnit_det P).1 hP), one_apply_eq]
  rw [mul_apply] at h1
  simp [hc] at h1

/-- **Preserving the diagonal matrices forces a monomial matrix.** -/
theorem monomial_of_preserves {P : Matrix n n K} (hP : IsUnit P) (h : PreservesDiagonal P) :
    Monomial P := by
  choose r hr using col_ne hP
  have hinj : Function.Injective r := by
    intro j j' hjj
    by_contra hne
    have h0 := row_single h (hr j) j' (Ne.symm hne)
    rw [hjj] at h0
    exact hr j' h0
  have hbij : Function.Bijective r := Finite.injective_iff_bijective.1 hinj
  refine ⟨Equiv.ofBijective r hbij, fun i j => ⟨fun hij => ?_, fun he => ?_⟩⟩
  · obtain ⟨j0, rfl⟩ := hbij.2 i
    by_contra hne
    have hjj : j ≠ j0 := fun e => hne (by subst e; rfl)
    exact hij (row_single h (hr j0) j hjj)
  · rw [he]
    exact hr j

/-- **A monomial matrix moves diagonals by its permutation.** -/
theorem monomial_mul_diagonal {P : Matrix n n K} {σ : Equiv.Perm n}
    (hσ : ∀ i j, P i j ≠ 0 ↔ i = σ j) (d : n → K) :
    P * diagonal d = diagonal (d ∘ σ.symm) * P := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases hij : P i j = 0
  · rw [hij, zero_mul, mul_zero]
  · rw [(hσ i j).1 hij, Function.comp_apply, Equiv.symm_apply_apply, mul_comm]

/-- **A monomial matrix preserves the diagonal matrices.** -/
theorem preserves_of_monomial {P : Matrix n n K} (h : Monomial P) : PreservesDiagonal P := by
  obtain ⟨σ, hσ⟩ := h
  exact fun d => ⟨d ∘ σ.symm, monomial_mul_diagonal hσ d⟩

/-- **An invertible matrix preserves the observables exactly when it is monomial.** -/
theorem preserves_iff_monomial {P : Matrix n n K} (hP : IsUnit P) :
    PreservesDiagonal P ↔ Monomial P :=
  ⟨monomial_of_preserves hP, preserves_of_monomial⟩

/-- **On the observables, conjugation by a monomial matrix is a state permutation.** -/
theorem conj_diagonal {P : Matrix n n K} (hP : IsUnit P) (h : Monomial P) :
    ∃ σ : Equiv.Perm n, ∀ d : n → K, P * diagonal d * P⁻¹ = diagonal (d ∘ σ.symm) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, fun d => ?_⟩
  rw [monomial_mul_diagonal hσ d, Matrix.mul_assoc,
    mul_nonsing_inv P ((isUnit_iff_isUnit_det P).1 hP), Matrix.mul_one]

end ToE.MonomialNormaliser
