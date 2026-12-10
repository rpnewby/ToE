import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# Fermi statistics from two Majorana-type modes (C7)

In any complex *-algebra, let X, Y be self-adjoint involutions (X² = Y² = 1) with the uniform
cross-mode sign −1 (XY = −YX; `ExchangeSign.exchange_sign` shows any central sign c obeys
c² = 1). Then a = ½(X + iY) and a† = ½(X − iY) (the adjoint of a when X and Y are self-adjoint)
satisfy the canonical anticommutation relations a² = 0 and a a† + a† a = 1. Only the algebraic
relations are used. That −1, rather than +1 (hard-core bosons), is the physical sign is
the open premise P5.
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

end ToE.FermiMode
