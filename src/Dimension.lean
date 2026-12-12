import Mathlib

/-!
# Coupling dimensions from a dimensionless action (removes the citation in L7)

L7 and the bridge (`persistence_iff_marginal`) give D = 4 from "a persistent coupling is
dimensionless" together with the cited formula [g] = (4 − D)/2 (`coupling_dimensionless`). This file
derives that formula, and the Yukawa and quartic analogues, by power counting.

Inputs (definitions of dimensional analysis in natural units, not physics premises): a derivative has
mass dimension 1; the action ∫ dᴰx 𝓛 is dimensionless, so every term of 𝓛 has dimension D.
* Gauge field `a`: the kinetic term (∂A)² gives 2a + 2 = D. The covariant derivative ∂ + gA is
  homogeneous, so g + a = 1. Hence g = (4 − D)/2 (`gauge_coupling_dimension`).
* Fermion `f`, scalar `s`: ψ̄∂ψ gives 2f + 1 = D; (∂φ)² gives 2s + 2 = D. The Yukawa term y ψ̄ψφ
  gives y + 2f + s = D, hence y = (4 − D)/2 (`yukawa_dimension`).
* Quartic λ φ⁴ gives λ + 4s = D, hence λ = 4 − D (`quartic_dimension`).
* `all_marginal_iff_four`: gauge, Yukawa and quartic couplings are all dimensionless exactly when
  D = 4. With L7 (persistent couplings are marginal) this fixes D = 4 without a cited formula.
Scope: D is the number of integrated dimensions; that it is the spacetime dimension (signature
(1, D − 1)) is part of open premise P7.
-/

namespace ToE.Dimension

theorem gauge_coupling_dimension (D a g : ℚ) (hkin : 2 * a + 2 = D) (hcov : g + a = 1) :
    g = (4 - D) / 2 := by linarith

theorem yukawa_dimension (D f s y : ℚ) (hψ : 2 * f + 1 = D) (hφ : 2 * s + 2 = D)
    (hy : y + 2 * f + s = D) : y = (4 - D) / 2 := by linarith

theorem quartic_dimension (D s q : ℚ) (hφ : 2 * s + 2 = D) (hq : q + 4 * s = D) :
    q = 4 - D := by linarith

theorem all_marginal_iff_four (D a g f s y q : ℚ) (hkin : 2 * a + 2 = D) (hcov : g + a = 1)
    (hψ : 2 * f + 1 = D) (hφ : 2 * s + 2 = D) (hy : y + 2 * f + s = D) (hq : q + 4 * s = D) :
    (g = 0 ∧ y = 0 ∧ q = 0) ↔ D = 4 := by
  constructor
  · rintro ⟨hg, -, -⟩; linarith
  · intro hD; refine ⟨?_, ?_, ?_⟩ <;> linarith

end ToE.Dimension
