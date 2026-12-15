import Mathlib
import SymmetryLocus

/-!
# Non-faithful symmetry on a finite record (G05, second unit)

`SymmetryLocus` showed that no infinite group acts *faithfully* on a finite record or on its
commutative observables. It left open the non-faithful case: an infinite group might still act,
with a kernel. This file settles how much of such a group can act.

## Results

* `ker_index_ne_zero`: every action of any group on a finite record, and every action by
  automorphisms on its commutative observables, has a kernel of finite index. All but a finite
  quotient of the group acts trivially.
* `hom_finite_trivial`, `action_trivial`, `commObs_action_trivial`: if every element of the group
  has an m-th root for every m ≥ 1 (`RootClosed`), every action on a finite record and every
  action on its commutative observables is trivial.
* `circle_rootClosed`, `circle_action_trivial`, `circle_commObs_trivial`: U(1) (Mathlib's
  `Circle`) is root-closed, so every action of U(1) on a finite record, and every action of U(1)
  by automorphisms on its commutative observables, is trivial.

So on a finite record a U(1) symmetry is either absent or pure redundancy: it can be carried
only as an action that moves nothing. A U(1) that acts at all must act on superpositions,
noncommuting observables (`SymmetryLocus.matrix_aut_infinite`) or a limit of records.

Classification: impossibility result (exact) for any nontrivial action of a root-closed group,
in particular U(1), on a finite record or its commutative observables; together with
`SymmetryLocus` it closes the finite-record level for U(1) in both the faithful and the
non-faithful case. Not shown here: that SU(2) and SU(3) are root-closed (true for compact
connected Lie groups, through maximal tori, but not formalised), so for them only the
finite-index statement is proved.
-/

namespace ToE.SymmetryKernel

/-! ## Finite-index kernels -/

/-- Every homomorphism to a finite group has a kernel of finite index. -/
theorem ker_index_ne_zero {G F : Type*} [Group G] [Group F] [Finite F] (φ : G →* F) :
    φ.ker.index ≠ 0 := by
  rw [Subgroup.index_ker]
  exact Nat.card_pos.ne'

/-- An action on a finite record has a kernel of finite index. -/
theorem action_ker_index_ne_zero (G α : Type*) [Group G] [MulAction G α] [Finite α] :
    (MulAction.toPermHom G α).ker.index ≠ 0 :=
  ker_index_ne_zero _

/-- An action by automorphisms on commutative observables has a kernel of finite index. -/
theorem commObs_ker_index_ne_zero (K : Type*) [Field K] (n : ℕ) {G : Type*} [Group G]
    (φ : G →* ((Fin n → K) ≃ₐ[K] (Fin n → K))) : φ.ker.index ≠ 0 :=
  have := ToE.SymmetryLocus.commObs_aut_finite K n
  ker_index_ne_zero φ

/-! ## Root-closed groups act trivially -/

/-- Every element has an m-th root for every m ≥ 1. -/
def RootClosed (G : Type*) [Monoid G] : Prop := ∀ m : ℕ, 0 < m → ∀ g : G, ∃ h : G, h ^ m = g

/-- A root-closed group has only the trivial homomorphism to a finite group. -/
theorem hom_finite_trivial {G F : Type*} [Group G] [Group F] [Finite F] (hG : RootClosed G)
    (φ : G →* F) (g : G) : φ g = 1 := by
  obtain ⟨h, rfl⟩ := hG (Nat.card F) Nat.card_pos g
  rw [map_pow, pow_card_eq_one']

/-- **A root-closed group acts trivially on a finite record.** -/
theorem action_trivial {G α : Type*} [Group G] [MulAction G α] [Finite α] (hG : RootClosed G)
    (g : G) (a : α) : g • a = a := by
  have h := congrArg (fun p : Equiv.Perm α => p a)
    (hom_finite_trivial hG (MulAction.toPermHom G α) g)
  simpa using h

/-- **A root-closed group acts trivially on commutative observables of a finite record.** -/
theorem commObs_action_trivial (K : Type*) [Field K] (n : ℕ) {G : Type*} [Group G]
    (hG : RootClosed G) (φ : G →* ((Fin n → K) ≃ₐ[K] (Fin n → K))) (g : G) : φ g = 1 :=
  have := ToE.SymmetryLocus.commObs_aut_finite K n
  hom_finite_trivial hG φ g

/-! ## U(1) -/

theorem circle_exp_mul (s : ℝ) : ∀ k : ℕ, Circle.exp (k * s) = Circle.exp s ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, ← circle_exp_mul s k, ← Circle.exp_add]
    congr 1
    push_cast
    ring

/-- **U(1) is root-closed.** -/
theorem circle_rootClosed : RootClosed Circle := by
  intro m hm z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine ⟨Circle.exp (t / m), ?_⟩
  rw [← circle_exp_mul]
  congr 1
  field_simp

/-- **Every action of U(1) on a finite record is trivial.** -/
theorem circle_action_trivial {α : Type*} [MulAction Circle α] [Finite α] (g : Circle) (a : α) :
    g • a = a :=
  action_trivial circle_rootClosed g a

/-- **Every action of U(1) by automorphisms on commutative observables of a finite record is
trivial.** -/
theorem circle_commObs_trivial (K : Type*) [Field K] (n : ℕ)
    (φ : Circle →* ((Fin n → K) ≃ₐ[K] (Fin n → K))) (g : Circle) : φ g = 1 :=
  commObs_action_trivial K n circle_rootClosed φ g

end ToE.SymmetryKernel
