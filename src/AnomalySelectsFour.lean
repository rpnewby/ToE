import Mathlib
import LeastDisturbance
import AnomalyForcesFive

/-!
# NA-H1 candidate C4: anomaly freedom of the lasting matter content and the retained point

Protocol: rpnewby/GRA `docs/NA_H1_PROTOCOL.md` (PR #179), Part B, candidate C4 ("anomaly freedom of
the lasting matter content"), targets P3 (one retained point) and P4 (four possibilities).

With σ a single three-cycle (P1 lasting motion and P2 least disturbance, `LeastDisturbance`), the
lasting sector on `n` possibilities has real dimension `4n − 6`
(`LeastDisturbance.lasting_dim_three_cycle`), so complex dimension `2n − 3`.

* `fix_of_three_cycle`: a three-cycle on `n` possibilities fixes exactly `n − 3` of them.
* `four_of_dim_ten`: if that lasting sector has real dimension ten (complex five), then `n = 4` and
  σ fixes exactly one possibility.
* `anomaly_selects_four`: if the lasting complex dimension is `p + s` for two non-abelian blocks,
  one of size at least three, carrying one `Λ²F ⊕ F*` free of both cubic anomalies
  (`AnomalyForcesFive.AnomalyFree`), then `n = 4` and σ has exactly one fixed point; the blocks are
  `{3, 2}`.
* `four_consistent`: conversely the three-cycle on four possibilities has real lasting dimension ten,
  and `{3, 2}` is anomaly-free, so the hypotheses are satisfiable.

Reading, against the protocol's rule. C4 forces P3 and P4 from P1, P2 and the matter premise
(exactly one `Λ²F ⊕ F*`, block structure). `AnomalyForcesFive`'s own review records that the
multiplicity "one F*" is equivalent to `dim F = 5` (`general_family_anomaly_free`), so this is a
relocation: the retained point is equivalent, given least disturbance, to the matter content being
one `Λ²F ⊕ F*`. It is not a derivation from the six. It does tie the two premises together: the
retained point and the Georgi-Glashow matter content are the same assumption.

Classification: relocation (C4: P3, P4 equivalent to the matter-content premise given P1, P2).
-/

namespace ToE.AnomalySelectsFour

open ToE.NativeComplex ToE.LeastDisturbance ToE.AnomalyForcesFive Module

/-- A three-cycle on `n` possibilities fixes exactly `n − 3` of them. -/
theorem fix_of_three_cycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : σ.IsThreeCycle) :
    fixCount σ + 3 = n := by
  have := fixCount_add_support σ
  rw [h.card_support, Fintype.card_fin] at this
  exact this

/-- **Complex dimension five selects four possibilities and one retained point.** -/
theorem four_of_dim_ten {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : σ.IsThreeCycle)
    (h10 : finrank ℝ (LinearMap.range (Tσ σ)) = 10) : n = 4 ∧ fixCount σ = 1 := by
  have hd := lasting_dim_three_cycle σ h
  have hf := fix_of_three_cycle σ h
  omega

/-- **C4: anomaly freedom of the lasting matter content selects four possibilities.** -/
theorem anomaly_selects_four {n p s : ℕ} (σ : Equiv.Perm (Fin n)) (h : σ.IsThreeCycle)
    (hdim : finrank ℝ (LinearMap.range (Tσ σ)) = 2 * (p + s))
    (hp : 2 ≤ p) (hs : 2 ≤ s) (h3 : 3 ≤ p ∨ 3 ≤ s) (hA : AnomalyFree p s) :
    n = 4 ∧ fixCount σ = 1 ∧ ((p = 3 ∧ s = 2) ∨ (p = 2 ∧ s = 3)) := by
  have hb := dim_forced p s hp hs h3 hA
  have h10 : finrank ℝ (LinearMap.range (Tσ σ)) = 10 := by
    rw [hdim]; rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  exact ⟨(four_of_dim_ten σ h h10).1, (four_of_dim_ten σ h h10).2, hb⟩

/-- The hypotheses are satisfiable: the three-cycle on four possibilities has real lasting
dimension ten, and `{3, 2}` is anomaly-free. -/
theorem four_consistent (σ : Equiv.Perm (Fin 4)) (h : σ.IsThreeCycle) :
    finrank ℝ (LinearMap.range (Tσ σ)) = 2 * (3 + 2) ∧ AnomalyFree 3 2 :=
  ⟨by rw [lasting_dim_three_cycle σ h], three_two_anomaly_free⟩

end ToE.AnomalySelectsFour
