import LayerRobustness

/-!
# Commuting maps on five states that are not robust (G11)

`RobustCommute` shows that commutation and robustness are independent, using the torus
translations on nine states. GRA's exhaustive census (rpnewby/GRA#137) decides robustness of
every pair of maps on small state spaces. Every commuting pair on at most four states is robust,
and five states is the first size with a commuting pair that is not. That census is computed
evidence. This file kernel-checks one five-state witness, found by the census and replayed with
`gra.joint_meet_search.lean_replay`.

* `F`: two maps on five states, `F 0 = (0, 0, 0, 1, 2)` and `F 1 = (0, 0, 1, 0, 3)`.
* `commute`: they commute.
* `witness`: with the readout seeing only state 1, states 0 and 4 are meet-equivalent but not
  joint-equivalent. The word "F 0 then F 1" separates them.
* `not_robust`: the family is not robust.

Classification for G11: impossibility result, sharp in size by the census. Commutation implies
robustness on at most four states (computed, not proved here) and fails from five.
-/

namespace ToE.CommutingWitness

open ToE.Composition ToE.FutureQuotient ToE.LayerRobustness

def F : Fin 2 → Fin 5 → Fin 5 := ![![0, 0, 0, 1, 2], ![0, 0, 1, 0, 3]]

def r : Fin 5 → Fin 2 := ![0, 1, 0, 0, 0]

/-- **The two maps commute.** -/
theorem commute : ∀ x, F 0 (F 1 x) = F 1 (F 0 x) := by decide

def K0 : Fin 5 → Fin 5 := ![0, 1, 0, 2, 0]

theorem future0 : futureEquiv (F 0) r 0 4 :=
  le_futureEquiv _ r (fun a b => K0 a = K0 b) (by decide) (by decide) (by decide)

def K1 : Fin 5 → Fin 5 := ![0, 1, 2, 0, 0]

theorem future1 : futureEquiv (F 1) r 0 4 :=
  le_futureEquiv _ r (fun a b => K1 a = K1 b) (by decide) (by decide) (by decide)

/-- **Meet-equivalent, not joint-equivalent.** -/
theorem witness : meetEquiv F r 0 4 ∧ ¬ jointEquiv F r 0 4 := by
  refine ⟨fun i => ?_, fun h => absurd (h [0, 1]) (by decide)⟩
  fin_cases i
  exacts [future0, future1]

/-- **The commuting family is not robust.** -/
theorem not_robust : ¬ Robust.{0} F := fun h => witness.2 (h (Fin 2) r 0 4 witness.1)

end ToE.CommutingWitness
