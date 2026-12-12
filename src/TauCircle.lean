import Mathlib

/-!
# τ and U(1)

`TauSelfAction` shows κ self-action on a finite set generates a cyclic group. Here:

* `tau_embeds_in_circle`: that cyclic group is the group of m-th roots of unity in U(1), where m
  is the order of κ: there is ζ in the circle group with the same order, and σ^j = σ^k exactly
  when ζ^j = ζ^k.
* `circle_infinite`, `circle_not_in_tau`: U(1) itself cannot be realised. No injective map
  takes the circle group into the permutations of a finite set.

So under finiteness A, τ gives Z_m ⊂ U(1), never the continuous U(1). The continuum needs
an unbounded number of possibilities, which A excludes: it is a further premise (a limit), not
a consequence of the chain.
-/

namespace ToE.TauCircle

open Real

/-- The generator of the m-th roots of unity in the circle group. -/
noncomputable def rootGen (m : ℕ) : Circle := Circle.exp (2 * π / m)

theorem rootGen_primitive (m : ℕ) (hm : m ≠ 0) : IsPrimitiveRoot (rootGen m) m := by
  have h := Complex.isPrimitiveRoot_exp m hm
  have e : ((Circle.coeHom (rootGen m)) : ℂ) = Complex.exp (2 * π * Complex.I / m) := by
    show ((Circle.exp (2 * π / m) : Circle) : ℂ) = _
    rw [Circle.coe_exp]
    congr 1
    push_cast
    ring
  rw [← e] at h
  exact h.of_map_of_injective Circle.coe_injective

/-- κ self-action's cyclic group is the m-th roots of unity in U(1). -/
theorem tau_embeds_in_circle {Ω : Type} [Finite Ω] (σ : Equiv.Perm Ω) :
    ∃ ζ : Circle, orderOf ζ = orderOf σ ∧ ∀ j k : ℤ, σ ^ j = σ ^ k ↔ ζ ^ j = ζ ^ k := by
  have hpos : 0 < orderOf σ := orderOf_pos σ
  refine ⟨rootGen (orderOf σ), ((rootGen_primitive _ hpos.ne').eq_orderOf).symm, ?_⟩
  intro j k
  rw [zpow_eq_zpow_iff_modEq, zpow_eq_zpow_iff_modEq,
    ← (rootGen_primitive _ hpos.ne').eq_orderOf]

theorem circle_infinite : Infinite Circle := by
  have hI : (Set.Ico (0 : ℝ) (2 * π)).Infinite := Set.Ico_infinite (by positivity)
  have himg := hI.image (Circle.exp_injOn_Ico (by linarith))
  exact Set.infinite_univ_iff.1 (himg.mono (Set.subset_univ _))

/-- U(1) cannot be realised by κ self-action on a finite set. -/
theorem circle_not_in_tau {Ω : Type} [Finite Ω] :
    ¬ ∃ f : Circle → Equiv.Perm Ω, Function.Injective f := by
  have := circle_infinite
  rintro ⟨f, hf⟩
  exact not_injective_infinite_finite f hf

end ToE.TauCircle
