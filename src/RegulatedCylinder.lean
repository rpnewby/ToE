import Mathlib
import TraceClassCylinder

/-!
# The cylinder summability hypothesis under a finite-cell regulator (P17-3)

`TraceClassCylinder` binds the cylinder amplitude to the vacuum reader under the hypothesis
`hs : ∑ᵢ ‖T bᵢ‖ < ∞`. P17-3's completion criterion allows that hypothesis to be replaced by a
stated regulator with its physical meaning.

**Regulator.** The transfer acts on a finite-dimensional state space: finitely many cells, each
keeping finitely many states (equivalently, an explicit finite-dimensional global projection), so
the Hilbert basis is indexed by a finite type. Physically this is a finite volume (an infrared
cutoff) of cells of one fixed size (an ultraviolet cutoff at the single ruler `ell_0`, GEO-4) with
a finite number of retained states per cell; no continuum is assumed. Finite volume alone is not
enough: one cell can carry an infinite-dimensional space on which `diag(1, 1/2, 1/3, ...)` has a
divergent column sum. WOP850's typing and its gap `q < 1` are assumed for the regulated transfer.

* `summable_of_finite_cells`: under the regulator the hypothesis holds for every transfer.
* `regulated_cylinder_tendsto`, `regulated_ratio_tendsto`: so the cylinder amplitude and the
  normalised cylinder expectation converge to the vacuum reader's expectation with no summability
  hypothesis left.

Scope. The regulator removes the hypothesis; it does not remove the limit. Whether the bound
survives as the number of cells grows (the infinite-volume limit) is the question carried by
P17-2 (Step 8) and GEO-3 (cell aggregation), where it is recorded as open. The bound itself,
`2 ‖A‖ qᴺ ∑ᵢ ‖T bᵢ‖`, may deteriorate with volume (for `T = diag(1, 1/2, ..., 1/2)` the error is
`(d - 1)/2ᴺ⁺¹` in dimension `d`). Uniformly bounded observable norms and column sums, with a uniform
gap, would give uniform decay by this estimate; that is not supplied here, and no infinite-volume
expectation follows. Corrected after independent review, 19 December 2026.
-/

namespace ToE.RegulatedCylinder

open ToE.WOP850Transfer ToE.VacuumReader ToE.TraceClassCylinder Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →ₗ[ℝ] E} {Ω : E} {q : ℝ}
variable {ι : Type*} [Finite ι] (b : HilbertBasis ι ℝ E)

/-- **Under the finite-cell regulator the summability hypothesis holds for every transfer.** -/
theorem summable_of_finite_cells (T : E →ₗ[ℝ] E) : Summable fun i => ‖T (b i)‖ :=
  Summable.of_finite

theorem regulated_cylinder_tendsto (h : Typing T Ω q) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (A : E →L[ℝ] E) :
    Tendsto (fun N => ∑' i, ⟪b i, A ((T ^ (N + 1)) (b i))⟫) atTop
      (𝓝 (⟪Ω, A Ω⟫ / ‖Ω‖ ^ 2)) :=
  cylinder_tendsto_tc (b := b) h hq0 hq1 (summable_of_finite_cells b T) A

/-- **Under the regulator, the normalised cylinder expectation converges to the vacuum reader's
expectation, with no summability hypothesis.** -/
theorem regulated_ratio_tendsto (h : Typing T Ω q) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (A : E →L[ℝ] E) :
    Tendsto (fun N => (∑' i, ⟪b i, A ((T ^ (N + 1)) (b i))⟫) /
      ∑' i, ⟪b i, (T ^ (N + 1)) (b i)⟫) atTop (𝓝 (⟪Ω, A Ω⟫ / ‖Ω‖ ^ 2)) :=
  cylinder_ratio_tendsto_tc (b := b) h hq0 hq1 (summable_of_finite_cells b T) A

end ToE.RegulatedCylinder
