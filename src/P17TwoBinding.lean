import NativeColourCharge
import A2GrassmannBinding

/-!
# P17-2 source binding: the 82 Step 8 tangents on the A2 source

Assembles `A2SourceGauge`, `A2GrassmannBinding`, `AdjointStability` and `NativeColourCharge` into
the restated Step 8 tensor law for the full 82-coordinate family on the A2-amended source.

**The family.** Coordinates `Fin 10 ⊕ (Fin 6 × Fin 12)`: ten geometry coordinates and, on each of
the six cotree edges, the twelve native gauge coordinates.
* Gauge tangent `(e, h)`: `linkTangent s (nativeDir G κ s.links e h)`, the exact derivative of the
  A2 source along the native affine gauge path (`native_path_is_shift`, `source_shift`), with `G`
  the native generators and `κ` the native normalisations (`1 / √normalizationSquared`).
* Geometry tangent `k`: `geomTangent s (M' k) (c' k)`, the derivative of the source along a
  geometry coordinate, given the derivative data `M' k` of the PCW matrix and `c' k` of the coframe
  (supplied as data; the native differentiability of `geometryPCWSmall` and `chartCoframe` is not
  re-proved here, and the native derivative uses a constant `sourceSmall`, i.e. `M' = 0`).

**Result.** `step8_82`: for every `X` in the anti-Hermitian colour × charge algebra, with
`ρ = exp (L X)` (an admitted move of the A2 source), there is a real 12 × 12 matrix `O` such that
the Step 8 Gram matrices of the 82 tangents satisfy
`G(s) = 𝒪 * G(move ρ s) * 𝒪ᵀ`, with `𝒪` the identity on geometry and
`κ a O a b / κ b` on each edge. This is the restated Step 8 contract (accepted 9 December), in the
native real Grassmann metric, on the A2-amended source, for the admitted colour × charge moves.

Premises: D1 for A2 (A2 not admitted); the wedge reading of the fifteen states; the geometry
derivative data. Scope: the native Application and decoder are not re-instantiated (the source
point carries the native data directly), and the radial coordinate is excluded as in the
restated contract. No status changes are made by this file.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix

namespace ToE.P17TwoBinding

open ToE.A2SourceGauge ToE.A2GrassmannBinding ToE.NativeColourCharge ToE.HiggsStabiliser
open ToE.NativeShape ToE.AmendedCovariance ToE.A2Assembly ToE.A2RealSource

abbrev Coord := Fin 10 ⊕ (Fin 6 × Fin 12)

/-- The 82 Step 8 tangents at a source point. -/
def tangents (κ : Fin 12 → ℝ) (M' : Fin 10 → Matrix (Fin 12) (Fin 12) ℂ)
    (c' : Fin 10 → Fin 4 → Fin 4 → ℝ) (s : SourcePoint) : Coord → RealFull
  | .inl k => geomTangent s (M' k) (c' k)
  | .inr p => linkTangent s (nativeDir G κ s.links p.1 p.2)

/-- The block mixing: identity on geometry, `κ a O a b / κ b` on each edge. -/
def mixing (κ : Fin 12 → ℝ) (O : Matrix (Fin 12) (Fin 12) ℝ) : Matrix Coord Coord ℝ
  | .inl k, .inl k' => if k = k' then 1 else 0
  | .inr p, .inr q => if p.1 = q.1 then κ p.2 * O p.2 q.2 / κ q.2 else 0
  | _, _ => 0

/-- **The restated Step 8 tensor law for the 82 tangents on the A2 source.** -/
theorem step8_82 (fam : Fin 4 → Family) (κ : Fin 12 → ℝ) (hκ : ∀ b, κ b ≠ 0)
    (M' : Fin 10 → Matrix (Fin 12) (Fin 12) ℂ) (c' : Fin 10 → Fin 4 → Fin 4 → ℝ)
    (X : Matrix (Fin 5) (Fin 5) ℂ) (hS : InStab X) (hX : Xᴴ = -X) (s : SourcePoint) :
    ∃ O : Matrix (Fin 12) (Fin 12) ℝ,
      stepGramI fam s (tangents κ M' c' s) =
        mixing κ O * stepGramI fam (move (NormedSpace.exp (L X)) s)
          (tangents κ M' c' (move (NormedSpace.exp (L X)) s)) * (mixing κ O)ᵀ := by
  obtain ⟨O, hO⟩ := colour_charge_normalises X hS hX
  have hρ : Admitted fam (NormedSpace.exp (L X)) := colourCharge_admitted fam X hS hX
  refine ⟨O, assembled_tensor_law fam hρ s _ _ _ fun i => ?_⟩
  rcases i with k | ⟨e, a⟩
  · -- geometry: identity mixing
    rw [show tangents κ M' c' s (.inl k) = geomTangent s (M' k) (c' k) from rfl,
      geomTangent_transport hρ.1, Fintype.sum_sum_type]
    simp only [mixing, tangents, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero]
  · -- gauge: the native mixing on the same edge
    rw [show tangents κ M' c' s (.inr (e, a)) = linkTangent s (nativeDir G κ s.links e a) from rfl,
      linkTangent_transport hρ.1, native_dir_normalises hρ.1 G κ hκ O hO s.links e a,
      linkTangent_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [mixing, tangents, zero_smul, Finset.sum_const_zero, zero_add, ite_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single e (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp only [if_true]
    rfl

end ToE.P17TwoBinding
