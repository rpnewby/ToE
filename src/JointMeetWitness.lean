import Composition

/-! Replay of a joint-versus-meet witness found by `gra.joint_meet_search` (G12). -/

namespace ToE.JointMeetWitness.minimal

open ToE.Composition ToE.FutureQuotient

def F : Fin 2 → Fin 4 → Fin 4 := ![![0, 0, 1, 0], ![0, 3, 0, 0]]

def r : Fin 4 → Fin 2 := ![0, 0, 0, 1]

def K0 : Fin 4 → Fin 4 := ![0, 0, 0, 1]

theorem future0 : futureEquiv (F 0) r 0 2 :=
  le_futureEquiv _ r (fun a b => K0 a = K0 b) (by decide) (by decide) (by decide)

def K1 : Fin 4 → Fin 4 := ![0, 1, 0, 2]

theorem future1 : futureEquiv (F 1) r 0 2 :=
  le_futureEquiv _ r (fun a b => K1 a = K1 b) (by decide) (by decide) (by decide)

theorem witness : meetEquiv F r 0 2 ∧ ¬ jointEquiv F r 0 2 := by
  refine ⟨fun i => ?_, fun h => absurd (h [0, 1]) (by decide)⟩
  fin_cases i
  exacts [future0, future1]

end ToE.JointMeetWitness.minimal
