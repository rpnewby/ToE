import Mathlib
import CycleTable

/-!
# Maximal lasting sector on four possibilities selects the three-cycle

For a settling permutation σ of four possibilities, the native coupling `τσ` acts on the
sixteen pairs. This file classifies all 24 permutations.

* `classify4`: every σ on four points is an involution, or has order 3 (a three-cycle with one
  fixed point, so that σ² fixes exactly one point), or has order 4 (σ² fixes no point).
* `single_frequency4`: for every σ on four points the nonzero spectrum of `(τσ)²` has at most one
  value (none for involutions), so the native complex structure `polarJ` is canonical (`polarJ_single`) for every
  history on four possibilities.
* `lasting_dim4`: the lasting sector `range τσ` has real dimension 0 (involutions), 8
  (order 4) or 10 (three-cycles).
* `lasting_max4`: its dimension is at most 10, with equality exactly for the three-cycles.

So on four possibilities the principle *the settling permutation maximises the lasting sector*
selects cycle type (3, 1) uniquely, giving complex dimension five. Since every frequency is
single, the burden isometries commuting with `τσ` and fixing its kernel form `U(d)` with
`2d` the lasting dimension (shown for both rows: `NativeComplex.n4_U5`, `U(5)`, and
`CycleTable.U_n4c4`, `U(4)`), so maximising the lasting sector and maximising the lasting
unitary symmetry pick the same histories. That equivalence holds only for symmetry measured on
the lasting sector (kernel fixed): letting the kernel move adds O(16 − 2d), and then involutions
maximise. The principle is a stated selection law, not a consequence of the six; it replaces the
cycle-type premise by an optimisation premise equivalent to it here, so it does not reduce the
number of independent premises. Other natural rules select differently (least nonzero lasting
sector, or largest frequency, select the four-cycles). The size four of the possibility set stays
an input.
-/

namespace ToE.MaximalLasting

open Module
open ToE.NativeComplex (spec Tσ skew_Tσ fixCount)
open ToE.CycleTable (finrank_involution finrank_div6 finrank_div4 spec_div6 spec_div4)

set_option maxRecDepth 100000 in
theorem classify4 (σ : Equiv.Perm (Fin 4)) :
    σ * σ = 1 ∨ (σ ^ 6 = 1 ∧ fixCount (σ * σ) = 1 ∧ σ ^ 3 = 1 ∧ σ ≠ 1) ∨
      (σ ^ 4 = 1 ∧ fixCount (σ * σ) = 0 ∧ σ ^ 3 ≠ 1) := by
  revert σ; decide +kernel

theorem single_frequency4 (σ : Equiv.Perm (Fin 4)) :
    ∃ c : ℝ, ∀ μ ∈ spec (skew_Tσ σ), μ = 0 ∨ μ = c := by
  rcases classify4 σ with h | ⟨h6, -⟩ | ⟨h4, -⟩
  · exact ⟨-3, fun μ hμ => spec_div6 σ (by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq, h, one_pow]) hμ⟩
  · exact ⟨-3, fun μ hμ => spec_div6 σ h6 hμ⟩
  · exact ⟨-4, fun μ hμ => spec_div4 σ h4 hμ⟩

theorem lasting_dim4 (σ : Equiv.Perm (Fin 4)) :
    (σ * σ = 1 ∧ finrank ℝ (LinearMap.range (Tσ σ)) = 0) ∨
      (σ ^ 3 = 1 ∧ σ ≠ 1 ∧ finrank ℝ (LinearMap.range (Tσ σ)) = 10) ∨
      (σ ^ 3 ≠ 1 ∧ σ * σ ≠ 1 ∧ finrank ℝ (LinearMap.range (Tσ σ)) = 8) := by
  rcases classify4 σ with h | ⟨h6, hf, h3, h1⟩ | ⟨h4, hf, h3⟩
  · exact Or.inl ⟨h, finrank_involution σ h⟩
  · refine Or.inr (Or.inl ⟨h3, h1, ?_⟩)
    have := finrank_div6 σ h6
    rw [hf, Fintype.card_fin] at this
    omega
  · refine Or.inr (Or.inr ⟨h3, fun h => ?_, ?_⟩)
    · have : fixCount (σ * σ) = 4 := by
        rw [h]; unfold fixCount; simp
      omega
    · have := finrank_div4 σ h4
      rw [hf, Fintype.card_fin] at this
      omega

theorem lasting_max4 (σ : Equiv.Perm (Fin 4)) :
    finrank ℝ (LinearMap.range (Tσ σ)) ≤ 10 ∧
      (finrank ℝ (LinearMap.range (Tσ σ)) = 10 ↔ σ ^ 3 = 1 ∧ σ ≠ 1) := by
  rcases lasting_dim4 σ with ⟨h, hd⟩ | ⟨h3, h1, hd⟩ | ⟨h3, h2, hd⟩
  · refine ⟨by omega, ⟨fun h' => by omega, fun ⟨h3, h1⟩ => ?_⟩⟩
    exfalso; apply h1
    have : σ = σ ^ 3 * (σ * σ)⁻¹ := by group
    rw [this, h3, h, inv_one, one_mul]
  · exact ⟨by omega, ⟨fun _ => ⟨h3, h1⟩, fun _ => hd⟩⟩
  · exact ⟨by omega, ⟨fun h' => by omega, fun ⟨h3', _⟩ => absurd h3' h3⟩⟩

end ToE.MaximalLasting
