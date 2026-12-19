import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Gauge covariance of the native P17 primitive (P17-1)

The native P17 Step 8 primitive (`R2AllRootNativeRadialApplication.nativePrimitive`) is
`fullJ M + Σ c q μ • familyLift (flatCoefficient μ (L q))`: a spin-family matrix `M` (the PCW
part, `sourceSmall`) tensored with the inclusion of the matter states into the rows with an
extra singlet row, plus spin matrices `Γ μ` tensored with the padded link differences `L q`
(the family factor is an identity, absorbed here into the spin-family index). Rows carry an
extra singlet (`Option σ`, `none` the singlet), columns the matter states `σ`.

Over any commutative ring (ℂ in the source), for any matrix `ρ` on the matter states with a left inverse (any gauge element, colour,
charge, weak or any element of U(5)), acting as `1 ⊕ ρ` on rows and `ρ` on columns:

* `rowAct_pad`, `pad_mul`: `(1 ⊕ ρ) pad L = pad (ρ L)` and `pad L ρ = pad (L ρ)`.
* `pcw_covariant`: the PCW part `M ⊗ incl` intertwines the two actions for every `M`: it is
  blind to the gauge, whatever its sign section.
* `link_covariant`: `Γ ⊗ pad L` intertwines them exactly when the link is transformed,
  `L ↦ ρ L ρ⁻¹`.
* `primitive_covariant`: the whole primitive with links transformed by `ρ` intertwines the actions:
  `(1 ⊗ (1 ⊕ ρ)) P(L) = P(ρ L ρ⁻¹) (1 ⊗ ρ)`.

So the native primitive is gauge covariant under every element, with links transforming as gauge
links. Only the Higgs term restricts the residual symmetry (to colour and electric charge, numerically
in `WORK/p17-1-fermi-lift-20261219`). Classification: general algebra on the admitted shape of the
primitive; the identification of `nativePrimitive` with this shape follows its definition
(`fullJ`, `familyLift`, `flatCoefficient` with its zero singlet row).
-/

namespace ToE.NativeLinkCovariance

open Matrix Kronecker

variable {R : Type*} [CommRing R]
variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-- Pad a matter matrix with a zero singlet row. -/
def pad (L : Matrix σ σ R) : Matrix (Option σ) σ R := fun r c => r.elim 0 (fun i => L i c)

/-- The inclusion of the matter states into the rows. -/
def incl : Matrix (Option σ) σ R := pad 1

/-- The action `1 ⊕ ρ` on the rows. -/
def rowAct (ρ : Matrix σ σ R) : Matrix (Option σ) (Option σ) R
  | none, none => 1
  | some i, some j => ρ i j
  | _, _ => 0

theorem rowAct_pad (ρ L : Matrix σ σ R) : rowAct ρ * pad L = pad (ρ * L) := by
  ext r c
  rcases r with _ | i
  · simp [mul_apply, rowAct, pad, Fintype.sum_option]
  · simp [mul_apply, rowAct, pad, Fintype.sum_option]

theorem pad_mul (L ρ : Matrix σ σ R) : pad L * ρ = pad (L * ρ) := by
  ext r c
  rcases r with _ | i <;> simp [mul_apply, pad]

theorem pcw_covariant (M : Matrix ι ι R) (ρ : Matrix σ σ R) :
    kronecker 1 (rowAct ρ) * kronecker M incl =
      kronecker M incl * kronecker 1 ρ := by
  simp only [kronecker]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, incl, rowAct_pad,
    pad_mul, Matrix.mul_one, Matrix.one_mul]

theorem link_covariant (Γ : Matrix ι ι R) {ρ ρi : Matrix σ σ R} (h : ρi * ρ = 1)
    (L : Matrix σ σ R) :
    kronecker 1 (rowAct ρ) * kronecker Γ (pad L) =
      kronecker Γ (pad (ρ * L * ρi)) * kronecker 1 ρ := by
  simp only [kronecker]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, rowAct_pad,
    pad_mul, Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]

/-- The native primitive shape: PCW part plus coframe-weighted link terms. -/
def primitive {Q : Type*} [Fintype Q] (M : Matrix ι ι R) (Γ : Q → Matrix ι ι R)
    (L : Q → Matrix σ σ R) : Matrix (ι × Option σ) (ι × σ) R :=
  kronecker M incl + ∑ q, kronecker (Γ q) (pad (L q))

/-- **The native primitive is gauge covariant, with links transforming as gauge links.** -/
theorem primitive_covariant {Q : Type*} [Fintype Q] (M : Matrix ι ι R)
    (Γ : Q → Matrix ι ι R) (L : Q → Matrix σ σ R) {ρ ρi : Matrix σ σ R} (h : ρi * ρ = 1) :
    kronecker 1 (rowAct ρ) * primitive M Γ L =
      primitive M Γ (fun q => ρ * L q * ρi) * kronecker 1 ρ := by
  rw [primitive, primitive, Matrix.mul_add, Matrix.add_mul, pcw_covariant, Matrix.mul_sum,
    Matrix.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun q _ => link_covariant (Γ q) h (L q)

end ToE.NativeLinkCovariance
