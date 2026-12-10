import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Fintype.Prod

/-!
# Upper-chain burden rank law: fibre-pair counting core

For an additive group homomorphism `q : V →+ W` on a finite group, the ordered
pairs merged by `q` are in bijection with `V × {k // q k = 0}`, so their number
is `|V| · |ker q|`. Applied to `q`, to the joint map `(q, o)` (observation) and
to `(q, o, t)` (tests), this gives the merged, observation-equal and test-equal
pair counts whose differences are the burden counts Delta_M, Delta_X, Delta_E.
-/

namespace GM.UpperChain

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- Ordered pairs merged by `q` correspond to a base point and a kernel element. -/
def fibrePairEquiv (q : V →+ W) : {p : V × V // q p.1 = q p.2} ≃ V × {k : V // q k = 0} where
  toFun p := (p.1.1, ⟨p.1.2 - p.1.1, by rw [map_sub, p.2, sub_self]⟩)
  invFun z := ⟨(z.1, z.1 + z.2.1), by
    show q z.1 = q (z.1 + z.2.1)
    rw [map_add, z.2.2, add_zero]⟩
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, h⟩
    apply Subtype.ext
    show (a, a + (b - a)) = (a, b)
    rw [add_sub_cancel]
  right_inv z := by
    rcases z with ⟨x, ⟨k, hk⟩⟩
    show (x, (⟨x + k - x, _⟩ : {k : V // q k = 0})) = (x, ⟨k, hk⟩)
    congr 1
    apply Subtype.ext
    show x + k - x = k
    rw [add_sub_cancel_left]

/-- Fibre-pair count: ordered pairs merged by `q` number `|V| * |ker q|`. -/
theorem card_fibrePairs [Fintype V] [DecidableEq W] (q : V →+ W) :
    Fintype.card {p : V × V // q p.1 = q p.2} =
      Fintype.card V * Fintype.card {k : V // q k = 0} := by
  rw [Fintype.card_congr (fibrePairEquiv q), Fintype.card_prod]

end GM.UpperChain
