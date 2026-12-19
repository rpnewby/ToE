import Mathlib
import LeastDisturbance

/-!
# NA-H1 candidate C3: least disturbance is least endpoint burden

Protocol: rpnewby/GRA `docs/NA_H1_PROTOCOL.md` (PR #179), Part B, candidate C3 ("endpoint economy:
the economy that characterises the six, least burden, applied to the pair of endpoint
registrations"), target P2 (least disturbance).

A history with native σ has two endpoint registrations: the settled one, which up to relabelling
of marks is the identity graph, and the first complete one, the graph of σ. Its burden is the number
of distinct registered pairs across both.

* `endpointPairs`, `endpoint_burden`: the burden of the two endpoints is `n + |support σ|`.
* `burden_three`: every non-involution has endpoint burden at least `n + 3`, with equality exactly
  for three-cycles.
* `economy_iff_three_cycle`: on at least three possibilities, a non-involution has least endpoint
  burden among all non-involutions exactly when it is a three-cycle.

Reading. Least disturbance (P2) is, exactly, global minimisation of the distinct pairs registered
across the two endpoint registrations, among non-involutions on a fixed carrier. So C3 restates P2
as an endpoint-economy principle. It is not a derivation from the six: a four-cycle in a model of
the six satisfies P1 and fails P2, and without the restriction to non-involutions the identity is
the minimiser.

Independent review (19 Dec, Codex, review.json sha256 cfa4dbf4, SURVIVES WITH CORRECTION; every
permutation checked up to eight possibilities): the counting theorems and the relocation survive,
as an exact reformulation conditional on P1, a fixed carrier and global minimisation of distinct
pairs across the two endpoints (the protocol does not independently justify deduplicating or
minimising over this class, and the count is not a cost of the whole history). The reading that
this is literally the economy of `EconomicalRecord` and `LocalStability` FAILS: those concern a
single readable record with different admissible alternatives (for `(0 1 2)` the endpoint rows
`{0,1}, {1,2}, {2,0}` are improved by `LocalStable`'s moves), so only a shared counting objective, an
analogy, remains.

Classification: relocation (C3: P2 equals least endpoint burden among non-involutions).
-/

namespace ToE.EndpointEconomy

open ToE.LeastDisturbance

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The distinct pairs registered at the two endpoints: the settled identity graph and the graph
of σ (the first complete registration, relabelled). -/
def endpointPairs (σ : Equiv.Perm α) : Finset (α × α) :=
  Finset.univ.image (fun x => (x, x)) ∪ Finset.univ.image (fun x => (x, σ x))

/-- The settled (diagonal) pairs. -/
def diag (α : Type) [Fintype α] [DecidableEq α] : Finset (α × α) :=
  Finset.univ.image (fun x => (x, x))

theorem endpoint_eq (σ : Equiv.Perm α) :
    endpointPairs σ = diag α ∪ σ.support.image (fun x => (x, σ x)) := by
  ext ⟨a, b⟩
  simp only [endpointPairs, diag, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.mk.injEq, Equiv.Perm.mem_support]
  constructor
  · rintro (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · exact Or.inl ⟨x, rfl, rfl⟩
    · by_cases hx : σ x = x
      · exact Or.inl ⟨x, rfl, hx.symm⟩
      · exact Or.inr ⟨x, hx, rfl, rfl⟩
  · rintro (⟨x, rfl, rfl⟩ | ⟨x, -, rfl, rfl⟩)
    · exact Or.inl ⟨x, rfl, rfl⟩
    · exact Or.inr ⟨x, rfl, rfl⟩

theorem diag_disjoint (σ : Equiv.Perm α) :
    Disjoint (diag α) (σ.support.image (fun x => (x, σ x))) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [diag, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
  obtain ⟨y, rfl⟩ := hp
  obtain ⟨x, hx, hxy⟩ := hq
  rw [Prod.mk.injEq] at hxy
  obtain ⟨rfl, h2⟩ := hxy
  exact (Equiv.Perm.mem_support.1 hx) h2

/-- **The burden of the two endpoints is `n + |support σ|`.** -/
theorem endpoint_burden (σ : Equiv.Perm α) :
    (endpointPairs σ).card = Fintype.card α + σ.support.card := by
  rw [endpoint_eq, Finset.card_union_of_disjoint (diag_disjoint σ), diag,
    Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).1), Finset.card_univ,
    Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).1)]

/-- Every non-involution has endpoint burden at least `n + 3`, with equality exactly for
three-cycles. -/
theorem burden_three (σ : Equiv.Perm α) (h : σ * σ ≠ 1) :
    Fintype.card α + 3 ≤ (endpointPairs σ).card ∧
      ((endpointPairs σ).card = Fintype.card α + 3 ↔ σ.IsThreeCycle) := by
  rw [endpoint_burden, ← support_three_iff]
  have := three_le_support σ h
  constructor <;> omega

/-- **Least endpoint burden among non-involutions is exactly the three-cycles.** -/
theorem economy_iff_three_cycle (h3 : 3 ≤ Fintype.card α) (σ : Equiv.Perm α) (h : σ * σ ≠ 1) :
    (∀ τ : Equiv.Perm α, τ * τ ≠ 1 → (endpointPairs σ).card ≤ (endpointPairs τ).card) ↔
      σ.IsThreeCycle := by
  constructor
  · intro hmin
    obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 h3
    have hτ := Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hac hbc
    have hle := hmin _ (threeCycle_not_involution hτ)
    have hτb := (burden_three _ (threeCycle_not_involution hτ)).2.2 hτ
    have hσb := (burden_three σ h).1
    exact (burden_three σ h).2.1 (by omega)
  · intro hσ τ hτ
    rw [(burden_three σ h).2.2 hσ]
    exact (burden_three τ hτ).1

end ToE.EndpointEconomy
