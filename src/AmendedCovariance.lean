import A2RealSource

/-!
# Covariance of the full amended source reduces exactly to Higgs-term invariance

Bounded P17-1 step (19 Dec 2026). The realification maps `rlin` and `ranti` and the
identities `rlin_mul`, `ranti_left_mul`, `rlin_conjTranspose`, `ranti_mul_transpose`,
`rlin_cov`, `ranti_cov` are copied verbatim from the native
`GM.P17Step8RealificationCovariance` (Step8RealificationCovariance.lean).

For a complex action `V` on the 192 output states and `U` on the 180 input states, write
`P'` for the primitive with its links transformed. For the lifted unitary actions
`V = Grow ρ`, `U = Gcol ρ` with `ρᴴ ρ = 1`, `NativeShape.admitted_covariant` gives `V P = P' U`,
and since `U Uᴴ = 1` this yields `P' = V * P * Uᴴ`; that deduction is not formalised here, and the
theorems below assume the relation for general `V`, `U`. Given that relation:

* `amended_cov`: if `V * H * Uᵀ = H` for the amended Higgs term `H`, the realified amended
  source is covariant: `rlin V * S(P) * (rlin U)ᵀ = S(P')`.
* `amended_cov_iff`: for `r ≠ 0` the converse also holds, so covariance of the full amended
  source is equivalent to that one identity on the Higgs term.

Scope: this is a conditional theorem. It does not prove the Higgs identity for the admitted
families, does not fix which `(V, U)` form the physical subgroup, and changes no status.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace ToE.AmendedCovariance

open ToE.A2Assembly ToE.A2RealSource

variable {m n p : Type*} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- verbatim copy of native `rlin` -/
def rlin (A : Matrix m n ℂ) : Matrix (Sum m m) (Sum n n) ℝ
  | .inl i, .inl j => (A i j).re
  | .inl i, .inr j => -(A i j).im
  | .inr i, .inl j => (A i j).im
  | .inr i, .inr j => (A i j).re

/-- verbatim copy of native `ranti` -/
def ranti (A : Matrix m n ℂ) : Matrix (Sum m m) (Sum n n) ℝ
  | .inl i, .inl j => (A i j).re
  | .inl i, .inr j => (A i j).im
  | .inr i, .inl j => (A i j).im
  | .inr i, .inr j => -(A i j).re

theorem rlin_mul (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    rlin (A * B) = rlin A * rlin B := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [rlin, Matrix.mul_apply, Complex.mul_re, Complex.mul_im,
      Fintype.sum_sum_type, Finset.sum_add_distrib] <;> ring

theorem ranti_left_mul (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    ranti (A * B) = rlin A * ranti B := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [rlin, ranti, Matrix.mul_apply, Complex.mul_re, Complex.mul_im,
      Fintype.sum_sum_type, Finset.sum_add_distrib] <;> ring

theorem rlin_conjTranspose (A : Matrix m n ℂ) :
    rlin Aᴴ = (rlin A)ᵀ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [rlin, Matrix.transpose_apply, Matrix.conjTranspose_apply]

theorem ranti_mul_transpose (A : Matrix m n ℂ) (B : Matrix p n ℂ) :
    ranti (A * Bᵀ) = ranti A * rlin Bᴴ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [rlin, ranti, Matrix.mul_apply, Complex.mul_re, Complex.mul_im,
      Matrix.transpose_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Finset.sum_add_distrib] <;> ring

theorem rlin_cov (V : Matrix m m ℂ) (A : Matrix m n ℂ) (U : Matrix n n ℂ) :
    rlin (V * A * Uᴴ) = rlin V * rlin A * (rlin U)ᵀ := by
  rw [rlin_mul, rlin_mul, rlin_conjTranspose]

theorem ranti_cov (V : Matrix m m ℂ) (B : Matrix m n ℂ) (U : Matrix n n ℂ) :
    ranti (V * B * Uᵀ) = rlin V * ranti B * (rlin U)ᵀ := by
  rw [ranti_mul_transpose, ranti_left_mul, rlin_conjTranspose]

/-- `ranti` loses no information. -/
theorem ranti_injective : Function.Injective (ranti : Matrix m n ℂ → _) := by
  intro A B h
  ext i j
  have h1 := congrFun (congrFun h (.inl i)) (.inl j)
  have h2 := congrFun (congrFun h (.inl i)) (.inr j)
  simp only [ranti] at h1 h2
  exact Complex.ext h1 h2

theorem host_realifyLinear_eq (A : Full) : realifyLinear A = rlin A := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

theorem host_realifyAntilinear_eq (A : Full) : realifyAntilinear A = ranti A := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

variable (fam : Fin 4 → Family)
variable (V : Matrix (Fin 192) (Fin 192) ℂ) (U : Matrix (Fin 180) (Fin 180) ℂ)

/-- The transformed realified amended source splits into the transformed primitive and the
transformed Higgs term. -/
theorem amended_transform (P : Full) (r : ℝ) :
    rlin V * amendedRealSource fam P r * (rlin U)ᵀ =
      rlin (V * P * Uᴴ) + r • ranti (V * amendedHiggsFull fam * Uᵀ) := by
  rw [amendedRealSource, host_realifyLinear_eq, host_realifyAntilinear_eq,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, rlin_cov, ranti_cov]

/-- Conditional covariance: primitive covariance with transformed links plus Higgs-term
invariance give covariance of the full amended source. -/
theorem amended_cov (P P' : Full) (r : ℝ) (hP : V * P * Uᴴ = P')
    (hH : V * amendedHiggsFull fam * Uᵀ = amendedHiggsFull fam) :
    rlin V * amendedRealSource fam P r * (rlin U)ᵀ = amendedRealSource fam P' r := by
  rw [amended_transform, hP, hH, amendedRealSource, host_realifyLinear_eq,
    host_realifyAntilinear_eq]

/-- Exact reduction: given primitive covariance and `r ≠ 0`, the full amended source is
covariant if and only if the amended Higgs term satisfies `V * H * Uᵀ = H`. -/
theorem amended_cov_iff (P P' : Full) (r : ℝ) (hr : r ≠ 0) (hP : V * P * Uᴴ = P') :
    rlin V * amendedRealSource fam P r * (rlin U)ᵀ = amendedRealSource fam P' r ↔
      V * amendedHiggsFull fam * Uᵀ = amendedHiggsFull fam := by
  constructor
  · intro h
    rw [amended_transform, hP, amendedRealSource, host_realifyLinear_eq,
      host_realifyAntilinear_eq] at h
    have h' := add_left_cancel h
    exact ranti_injective (smul_right_injective _ hr h')
  · exact amended_cov fam V U P P' r hP

end ToE.AmendedCovariance
