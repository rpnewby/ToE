import Mathlib
import A2Assembly

/-!
# P17-1: exact equality of the P17 matter states with the chain-built `Λ²F ⊕ F*`

Option C (7 Dec): build the chain downward to the first object the P17 source also has, and test
equality there. The chain side is `ExteriorMatter` / `AnomalyForcesFive` / `DeterminantOne`: the
minimal anomaly-free content `Λ²F ⊕ F*` on a five-dimensional `F`, with determinant one. The P17
side is the state table `A2Assembly.states` (the column-state order of the D24 test script used by
the native Higgs assembly; it is not among the definitions `A2Assembly` copies verbatim): fifteen states labelled by subsets of `Fin 5`, ten of size two and five of
size four. `A2Assembly` records "no equality with the chain-built object follows"; this module
supplies it.

**Index binding (kernel-checked).**
* `pair_states`: states `0 … 9` are the two-subsets `pairIdx a`, listed increasingly.
* `quad_states`: state `10 + k` is the four-subset `Fin 5 \ {miss k}` with `miss = (4, 3, 2, 1, 0)`,
  listed increasingly by `succAbove (miss k)` (strictly monotone).
So the P17 matter carrier is `Λ²F ⊕ Λ⁴F` in its increasing wedge basis, and a matrix `g` on `F`
acts on it by its `2 × 2` and `4 × 4` minors (`wedge2`, `wedge4`; the standard coordinate form of the
exterior power, stated as the definition).

**Equality.**
* `wedge4_adjugate`: for every `g` over any commutative ring, the `Λ⁴` block is the transposed
  adjugate with the Hodge signs `s k = (−1)^{miss k}`: `Λ⁴g (k, l) = s k · s l · adj g (miss l, miss k)`.
* `chain_equality_quad`: if `det g = 1`, `Λ⁴g (k, l) = s k · s l · (g⁻¹)ᵀ (miss k, miss l)`: the
  five four-subset states carry exactly the chain's `F*`.
* `chain_equality`: the whole fifteen-state action equals the chain-built `Λ²F ⊕ F*` action,
  conjugated by the fixed signed relabelling `1 ⊕ diag s` (its own inverse, `hodge_sq`).
* `unitary_equality`: for `g ∈ SU(5)`, the four-subset block is `s k · s l · conj g (miss k, miss l)`,
  the conjugate representation, exactly.
* `det_obstruction`: for invertible `g` in general, the block is `det g` times the `F*` block. On
  `U(5)` the two objects differ by the determinant character, so the equality holds exactly on the
  determinant-one group that `DeterminantOne` derives, and fails off it.

**Scope.** This is the equality at the first shared object: state labels and the induced linear
action. It does not identify the native Higgs block (`A2Assembly`, conjugate-linear, Nambu doubled)
with a chain-built Yukawa, does not use or admit amendment A2, and does not show that the native
dynamics realises the action; the native source itself fixes no action on the states
(`NativeShape` leaves `ρ` free), so the exterior action is the identification being tested.

**Independent review (19 Dec, Codex, review.json sha256 06419c48, SURVIVES WITH CORRECTION; SymPy
checks of `C_k(gh) = C_k(g) C_k(h)` for k = 2, 4 on the parsed states and of the adjugate formula,
including singular and `diag(i,1,1,1,1)`).** Survives: the index binding, the exterior coordinates,
`wedge4_adjugate` with Hodge signs `diag(1,−1,1,−1,1)`, `chain_equality`, `hodge_involutive`,
`unitary_equality`; `det_obstruction` survives and its converse holds (block equality forces
`det g = 1`). The table selects the `(0,1,0,1)` content of `ExteriorMatter.su5_minimal_chiral`, not its
conjugate, and `DeterminantOne`'s charges are the diagonal weights of the compared action. Fails: the
reading that an independently fixed native action equals the chain action, since `NativeShape` lets
`ρ` be any unitary (even trivial). Corrections applied: the equality is after a fixed basis
transport; the chain files give multiplicities and charges, not a separately defined group action;
`DeterminantOne` derives tracelessness, not a unique global group.

Classification: identification of the labelled carrier with exact equality on `SU(5)` and an exact
obstruction (`det g`) on `U(5)`, for the exterior action; the native source does not itself fix that
action.
-/

namespace ToE.ChainEquality

open Matrix

noncomputable section

/-- The ten two-subset states of `F`, listed increasingly (states `0 … 9`). -/
def pairIdx : Fin 10 → Fin 2 → Fin 5 :=
  ![![0, 1], ![0, 2], ![0, 3], ![0, 4], ![1, 2], ![1, 3], ![1, 4], ![2, 3], ![2, 4], ![3, 4]]

/-- The point missing from the four-subset state `10 + k`. -/
def miss : Fin 5 → Fin 5 := ![4, 3, 2, 1, 0]

def pairState (a : Fin 10) : Fin 15 := ⟨a.val, by omega⟩
def quadState (k : Fin 5) : Fin 15 := ⟨k.val + 10, by omega⟩

theorem pair_states : ∀ a : Fin 10,
    A2Assembly.states (pairState a) = Finset.univ.image (pairIdx a) ∧ pairIdx a 0 < pairIdx a 1 := by
  decide

theorem quad_states : ∀ k : Fin 5,
    A2Assembly.states (quadState k) = Finset.univ.image (miss k).succAbove := by
  decide

theorem quad_increasing (k : Fin 5) : StrictMono (miss k).succAbove := Fin.strictMono_succAbove _

/-- Every one of the fifteen states is a pair state or a four-subset state. -/
theorem states_cover : ∀ j : Fin 15, (∃ a, pairState a = j) ∨ ∃ k, quadState k = j := by
  decide

variable {R : Type*} [CommRing R]

/-- `Λ²g` in the increasing wedge basis: the `2 × 2` minors. -/
def wedge2 (g : Matrix (Fin 5) (Fin 5) R) : Matrix (Fin 10) (Fin 10) R :=
  fun a b => det (g.submatrix (pairIdx a) (pairIdx b))

/-- `Λ⁴g` in the increasing wedge basis of the four-subset states: the `4 × 4` minors. -/
def wedge4 (g : Matrix (Fin 5) (Fin 5) R) : Matrix (Fin 5) (Fin 5) R :=
  fun k l => det (g.submatrix (miss k).succAbove (miss l).succAbove)

/-- The Hodge sign of the four-subset state `10 + k`. -/
def s (k : Fin 5) : R := (-1) ^ (miss k : ℕ)

/-- The chain's `F*` written on the four-subset labels. -/
def dualMiss (g : Matrix (Fin 5) (Fin 5) R) : Matrix (Fin 5) (Fin 5) R :=
  fun k l => (g⁻¹)ᵀ (miss k) (miss l)

/-- **`Λ⁴` is the Hodge-signed transposed adjugate.** -/
theorem wedge4_adjugate (g : Matrix (Fin 5) (Fin 5) R) (k l : Fin 5) :
    wedge4 g k l = s k * s l * adjugate g (miss l) (miss k) := by
  rw [adjugate_fin_succ_eq_det_submatrix, s, s, ← pow_add]
  have h : ((-1 : R) ^ ((miss k : ℕ) + (miss l : ℕ))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  simp only [wedge4]
  linear_combination (-(det (g.submatrix (miss k).succAbove (miss l).succAbove))) * h

theorem inv_eq_adjugate {g : Matrix (Fin 5) (Fin 5) R} (hg : det g = 1) : g⁻¹ = adjugate g := by
  apply inv_eq_right_inv
  rw [mul_adjugate, hg, one_smul]

/-- **On determinant one, the four-subset states carry exactly the chain's `F*`.** -/
theorem chain_equality_quad {g : Matrix (Fin 5) (Fin 5) R} (hg : det g = 1) (k l : Fin 5) :
    wedge4 g k l = s k * s l * dualMiss g k l := by
  rw [wedge4_adjugate, dualMiss, transpose_apply, inv_eq_adjugate hg]

theorem hodge_sq (k : Fin 5) : (s k : R) * s k = 1 := by
  rw [s, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- The fixed signed relabelling `1 ⊕ diag s`. -/
def hodge : Matrix (Fin 10 ⊕ Fin 5) (Fin 10 ⊕ Fin 5) R := fromBlocks 1 0 0 (diagonal s)

/-- **Exact chain equality on the fifteen states.** For `det g = 1` the P17 action
`Λ²g ⊕ Λ⁴g` equals the chain-built `Λ²F ⊕ F*` action conjugated by `1 ⊕ diag s`. -/
theorem chain_equality {g : Matrix (Fin 5) (Fin 5) R} (hg : det g = 1) :
    fromBlocks (wedge2 g) 0 0 (wedge4 g) =
      hodge * fromBlocks (wedge2 g) 0 0 (dualMiss g) * hodge := by
  simp only [hodge, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]
  congr 1
  ext k l
  rw [chain_equality_quad hg, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

theorem hodge_involutive : (hodge : Matrix (Fin 10 ⊕ Fin 5) (Fin 10 ⊕ Fin 5) R) * hodge = 1 := by
  rw [hodge, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    diagonal_mul_diagonal, hodge_sq, diagonal_one, fromBlocks_one]

/-- **General invertible `g`: the obstruction is exactly `det g`.** -/
theorem det_obstruction {g : Matrix (Fin 5) (Fin 5) R} (hu : IsUnit (det g)) (k l : Fin 5) :
    wedge4 g k l = det g * (s k * s l * dualMiss g k l) := by
  have hadj : adjugate g = det g • g⁻¹ := by
    calc adjugate g = g⁻¹ * (g * adjugate g) := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul g hu, Matrix.one_mul]
      _ = det g • g⁻¹ := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  rw [wedge4_adjugate, hadj, dualMiss, transpose_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **On `SU(5)` the four-subset states are exactly the conjugate representation.** -/
theorem unitary_equality {g : Matrix (Fin 5) (Fin 5) ℂ} (hU : g ∈ Matrix.unitaryGroup (Fin 5) ℂ)
    (hg : det g = 1) (k l : Fin 5) :
    wedge4 g k l = s k * s l * star (g (miss k) (miss l)) := by
  have hinv : g⁻¹ = star g := inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.1 hU)
  rw [chain_equality_quad hg, dualMiss, transpose_apply, hinv, star_apply]

end

end ToE.ChainEquality
