import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# Fermion modes from Majorana-type modes (C7)

In any complex *-algebra, let X, Y be self-adjoint involutions (X² = Y² = 1) with the uniform
cross-mode sign −1 (XY = −YX; `ExchangeSign.exchange_sign` shows any central sign c obeys
c² = 1). `car` gives a single CAR mode; `two_modes_anticommute` gives the inter-mode relations
{a₁, a₂} = 0 and {a₁, a₂†} = 0 for two modes built from four mutually anticommuting
involutions, which is the content of Fermi statistics. Then a = ½(X + iY) and a† = ½(X − iY) satisfy the canonical anticommutation relations
a² = 0, (a†)² = 0 and a a† + a† a = 1 (`car`, only the algebraic relations are used; the
anticommutator needs only X² = Y² = 1). In a *-algebra with X and Y self-adjoint, a† is
`star a` (`adjoint_eq`). That the physical cross-mode sign is −1 is the open premise P5 (in field theory it follows
from the spin-statistics theorem, which is cited, not formalised).
-/

namespace ToE.FermiMode

variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem car (X Y : A) (hX : X * X = 1) (hY : Y * Y = 1) (hXY : X * Y = -(Y * X)) :
    let a := (1/2 : ℂ) • X + (Complex.I / 2) • Y
    let ad := (1/2 : ℂ) • X - (Complex.I / 2) • Y
    a * a = 0 ∧ a * ad + ad * a = 1 := by
  intro a ad
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · simp only [a, add_mul, mul_add, smul_mul_smul_comm, hX, hY, hXY]
    have e : (Complex.I / 2 * (Complex.I / 2)) = -(1/4 : ℂ) := by
      rw [div_mul_div_comm, hI]; norm_num
    rw [e, show ((1:ℂ)/2 * (1/2)) = 1/4 by norm_num,
      show ((1:ℂ)/2 * (Complex.I / 2)) = Complex.I / 4 by ring,
      show (Complex.I / 2 * (1/2)) = Complex.I / 4 by ring]
    rw [smul_neg]
    module
  · simp only [a, ad, add_mul, mul_add, sub_mul, mul_sub, smul_mul_smul_comm, hX, hY, hXY]
    have e : (Complex.I / 2 * (Complex.I / 2)) = -(1/4 : ℂ) := by
      rw [div_mul_div_comm, hI]; norm_num
    rw [e, show ((1:ℂ)/2 * (1/2)) = 1/4 by norm_num,
      show ((1:ℂ)/2 * (Complex.I / 2)) = Complex.I / 4 by ring,
      show (Complex.I / 2 * (1/2)) = Complex.I / 4 by ring]
    rw [smul_neg]
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    rw [← one_smul ℂ (1 : A)]
    module

theorem car_adjoint_sq (X Y : A) (hX : X * X = 1) (hY : Y * Y = 1) (hXY : X * Y = -(Y * X)) :
    ((1/2 : ℂ) • X - (Complex.I / 2) • Y) * ((1/2 : ℂ) • X - (Complex.I / 2) • Y) = 0 := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [sub_mul, mul_sub, smul_mul_smul_comm, hX, hY, hXY]
  have e : (Complex.I / 2 * (Complex.I / 2)) = -(1/4 : ℂ) := by
    rw [div_mul_div_comm, hI]; norm_num
  rw [e, show ((1:ℂ)/2 * (1/2)) = 1/4 by norm_num,
    show ((1:ℂ)/2 * (Complex.I / 2)) = Complex.I / 4 by ring,
    show (Complex.I / 2 * (1/2)) = Complex.I / 4 by ring]
  rw [smul_neg]
  module

end ToE.FermiMode

namespace ToE.FermiMode

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Two modes from four mutually anticommuting involutions anticommute with each other and
with each other's adjoints. -/
theorem two_modes_anticommute (X1 X2 X3 X4 : A)
    (h13 : X1 * X3 = -(X3 * X1)) (h14 : X1 * X4 = -(X4 * X1))
    (h23 : X2 * X3 = -(X3 * X2)) (h24 : X2 * X4 = -(X4 * X2)) :
    let a1 := (1/2 : ℂ) • X1 + (Complex.I / 2) • X2
    let a2 := (1/2 : ℂ) • X3 + (Complex.I / 2) • X4
    let a2d := (1/2 : ℂ) • X3 - (Complex.I / 2) • X4
    a1 * a2 + a2 * a1 = 0 ∧ a1 * a2d + a2d * a1 = 0 := by
  intro a1 a2 a2d
  constructor
  · simp only [a1, a2, add_mul, mul_add, smul_mul_smul_comm, h13, h14, h23, h24, smul_neg]
    module
  · simp only [a1, a2d, add_mul, mul_add, sub_mul, mul_sub, smul_mul_smul_comm, h13, h14, h23,
      h24, smul_neg]
    module

end ToE.FermiMode

namespace ToE.FermiMode

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- With X and Y self-adjoint, the explicit a† is the adjoint of a. -/
theorem adjoint_eq (X Y : B) (hXs : star X = X) (hYs : star Y = Y) :
    star ((1/2 : ℂ) • X + (Complex.I / 2) • Y) = (1/2 : ℂ) • X - (Complex.I / 2) • Y := by
  rw [star_add, star_smul, star_smul, hXs, hYs]
  have h1 : star (1/2 : ℂ) = 1/2 := by simp
  have h2 : star (Complex.I / 2) = -(Complex.I / 2) := by
    simp [Complex.conj_I]; ring
  rw [h1, h2, neg_smul, sub_eq_add_neg]

end ToE.FermiMode
