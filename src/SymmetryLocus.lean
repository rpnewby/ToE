import Mathlib
import NativeSelection

/-!
# Where a continuous symmetry can live (G05, first unit)

`NativeSelection.infinite_group_moves_records`: on a space spanned by finitely many records,
every infinite set of linear maps moves some record. So a continuous group such as `U(1)` or
`SU(3)` cannot act by keeping the records. This file asks where such a group *can* act, level by
level, without assuming any group or representation.

## Results

* **Commutative observables** (`commObs_aut_finite`). Observables of a finite record are
  functions on finitely many future classes (`FutureSufficient.futureFunction_iff_factors_recipient`),
  an algebra `Fin n → K`. It has only finitely many algebra automorphisms: each is fixed by where
  it sends the `n` point indicators, and those go to idempotents, of which there are finitely
  many. So no infinite group, and in particular no continuous one, acts faithfully on commutative
  observables of a finite record.
* **Laws on the linear span** (`commutant_infinite`, `law_symmetries_move_records`). The linear
  maps commuting with a law form an infinite set whenever the field is infinite and the space is
  nonzero; the infinite family used is the scalar maps, the trivial symmetry. Only finitely many
  law symmetries keep the records, so every infinite family of law symmetries, scalar or not,
  contains maps that move a record. A law can carry an infinite symmetry only by mixing records,
  that is, on superpositions. Which non-scalar symmetries a given law has is not addressed.
* **Noncommutative observables** (`matrix_aut_infinite`, `conj_injective`). The 2 × 2 matrix
  algebra over an infinite field has infinitely many algebra automorphisms (conjugation by
  `diag(1, t)`, distinct for distinct `t`).

Together: on a finite record, an infinite symmetry group can act faithfully on the linear
envelope of the records or on a noncommutative observable algebra, never faithfully on the
records and never faithfully on commutative observables. Reading "the observables of a finite
record" as functions on its finitely many future classes is the identification of
`FutureSufficient`, not a new premise here. A continuous group acting faithfully must therefore
enter through superposition or noncommuting observables (G07). These are statements about
faithful actions only: finiteness of an automorphism group says nothing about the kernel of an
action, so an infinite group acting non-faithfully (for instance trivially, as a gauge
redundancy) is not excluded. This is an impossibility result for faithful actions at the record
and commutative levels and a conditional route through the other two. It does not
derive any group, and it does not address limits of finite records (see `TauCircle`).
-/

namespace ToE.SymmetryLocus

open Function

/-! ## Commutative observables of a finite record -/

section Commutative

variable (K : Type*) [Field K] (n : ℕ)

/-- An idempotent function takes only the values 0 and 1. -/
theorem idempotent_values {x : Fin n → K} (hx : IsIdempotentElem x) (i : Fin n) :
    x i = 0 ∨ x i = 1 := by
  have h : x i * x i = x i := congrFun hx i
  have : x i * (x i - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  rcases mul_eq_zero.1 this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

/-- There are finitely many idempotents in `Fin n → K`. -/
theorem idempotents_finite : {x : Fin n → K | IsIdempotentElem x}.Finite := by
  classical
  refine (Set.finite_range fun s : Fin n → Bool => fun i => if s i then (1 : K) else 0).subset ?_
  intro x hx
  refine ⟨fun i => decide (x i = 1), funext fun i => ?_⟩
  rcases idempotent_values K n hx i with h | h
  · simp [h]
  · simp [h]

variable {K n}

/-- An algebra automorphism is fixed by its values on the point indicators. -/
theorem aut_ext {φ ψ : (Fin n → K) ≃ₐ[K] (Fin n → K)}
    (h : ∀ i, φ (Pi.single i 1) = ψ (Pi.single i 1)) : φ = ψ := by
  ext x : 1
  have hx : x = ∑ i, x i • Pi.single i (1 : K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h]

variable (K n)

/-- **Commutative observables of a finite record admit only finitely many automorphisms.** -/
theorem commObs_aut_finite : Finite ((Fin n → K) ≃ₐ[K] (Fin n → K)) := by
  have : Finite {x : Fin n → K | IsIdempotentElem x} := (idempotents_finite K n).to_subtype
  refine Finite.of_injective
    (fun φ : (Fin n → K) ≃ₐ[K] (Fin n → K) => fun i : Fin n =>
      (⟨φ (Pi.single i 1), ?_⟩ : {x : Fin n → K | IsIdempotentElem x})) ?_
  · show IsIdempotentElem (φ (Pi.single i 1))
    have : IsIdempotentElem (Pi.single i (1 : K) : Fin n → K) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    exact this.map φ
  · intro φ ψ h
    exact aut_ext fun i => congrArg Subtype.val (congrFun h i)

/-- Hence every infinite set of automorphisms is impossible: no infinite group acts faithfully
on commutative observables of a finite record. -/
theorem no_infinite_commObs_symmetry (G : Set ((Fin n → K) ≃ₐ[K] (Fin n → K))) : G.Finite :=
  have := commObs_aut_finite K n
  Set.toFinite G

end Commutative

/-! ## Laws on the linear span -/

section Laws

variable {K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V] [Nontrivial V]

omit [Infinite K] in
/-- Scalar maps commute with every law, and distinct scalars give distinct maps. -/
theorem scalar_injective : Injective fun c : K => c • (LinearMap.id : V →ₗ[K] V) := by
  intro a b h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have := congrArg (fun f : V →ₗ[K] V => f v) h
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at this
  exact smul_left_injective K hv this

/-- The maps commuting with a law form an infinite set. -/
theorem commutant_infinite (P : V →ₗ[K] V) :
    {L : V →ₗ[K] V | L ∘ₗ P = P ∘ₗ L}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (scalar_injective (V := V)) fun c => ?_
  show (c • LinearMap.id) ∘ₗ P = P ∘ₗ (c • LinearMap.id)
  ext v
  simp

/-- **A law's continuous symmetries move records.** For any law on a space spanned by finitely
many records, infinitely many maps commute with the law and send some record off the record set.
Only finitely many law symmetries keep the records. -/
theorem law_symmetries_move_records {S : Set V} (hS : S.Finite)
    (hspan : Submodule.span K S = ⊤) (P : V →ₗ[K] V) :
    {L : V →ₗ[K] V | L ∘ₗ P = P ∘ₗ L ∧ ∃ x ∈ S, L x ∉ S}.Infinite := by
  have hfin := ToE.NativeSelection.record_symmetries_finite hS hspan
  refine ((commutant_infinite P).sdiff hfin).mono fun L hL => ⟨hL.1, ?_⟩
  by_contra h
  push Not at h
  exact hL.2 fun x hx => h x hx

end Laws

/-! ## Noncommutative observables -/

section Noncommutative

variable {K : Type*} [Field K]

/-- Conjugation `M ↦ A M B` by mutually inverse matrices is an algebra automorphism. -/
def conjBy {m : Type*} [Fintype m] [DecidableEq m] (A B : Matrix m m K) (h1 : A * B = 1)
    (h2 : B * A = 1) : Matrix m m K ≃ₐ[K] Matrix m m K :=
  AlgEquiv.ofLinearEquiv
    { toFun := fun M => A * M * B
      invFun := fun M => B * M * A
      map_add' := fun M N => by simp [mul_add, add_mul]
      map_smul' := fun c M => by simp
      left_inv := fun M => by
        show B * (A * M * B) * A = M
        simp only [← mul_assoc, h2, one_mul]
        rw [mul_assoc, h2, mul_one]
      right_inv := fun M => by
        show A * (B * M * A) * B = M
        simp only [← mul_assoc, h1, one_mul]
        rw [mul_assoc, h1, mul_one] }
    (by show A * 1 * B = 1; rw [mul_one, h1])
    (fun M N => by
      show A * (M * N) * B = (A * M * B) * (A * N * B)
      calc A * (M * N) * B = A * M * (B * A) * N * B := by rw [h2]; simp [mul_assoc]
        _ = (A * M * B) * (A * N * B) := by simp [mul_assoc])

/-- `diag(1, t)` and `diag(1, t⁻¹)`. -/
def dT (t : Kˣ) : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![1, (t : K)]
def dTinv (t : Kˣ) : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal ![1, (t : K)⁻¹]

theorem dT_mul (t : Kˣ) : dT t * dTinv t = 1 := by
  rw [dT, dTinv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; fin_cases i <;> simp [t.ne_zero]

theorem dTinv_mul (t : Kˣ) : dTinv t * dT t = 1 := by
  rw [dT, dTinv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; fin_cases i <;> simp [t.ne_zero]

/-- Conjugation by `diag(1, t)`. -/
def conj (t : Kˣ) : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] Matrix (Fin 2) (Fin 2) K :=
  conjBy (dT t) (dTinv t) (dT_mul t) (dTinv_mul t)

theorem conj_apply_single (t : Kˣ) :
    conj t (Matrix.single 0 1 1) 0 1 = (t : K)⁻¹ := by
  simp [conj, conjBy, dT, dTinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
    Matrix.single_apply]

/-- Distinct `t` give distinct automorphisms. -/
theorem conj_injective : Injective (conj (K := K)) := by
  intro s t h
  have := congrArg (fun φ : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] Matrix (Fin 2) (Fin 2) K =>
    φ (Matrix.single 0 1 1) 0 1) h
  simp only [conj_apply_single] at this
  exact Units.ext (inv_injective this)

/-- **Noncommutative observables carry infinite symmetry.** Over an infinite field the 2 × 2
matrix algebra has infinitely many algebra automorphisms. -/
theorem matrix_aut_infinite [Infinite K] :
    Infinite (Matrix (Fin 2) (Fin 2) K ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  have : Infinite Kˣ := by
    have hs : ({0}ᶜ : Set K).Infinite := (Set.finite_singleton (0 : K)).infinite_compl
    have := hs.to_subtype
    exact Infinite.of_injective (fun k : ({0}ᶜ : Set K) => Units.mk0 k.1 k.2)
      fun a b h => Subtype.ext (congrArg Units.val h)
  exact Infinite.of_injective _ conj_injective

end Noncommutative

end ToE.SymmetryLocus
