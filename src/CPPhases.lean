import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Physical CP phases of an N x N unitary mixing matrix after rephasing: N^2 real parameters,
N(N-1)/2 angles, and N(N+1)/2 - (2N - 1) = (N-1)(N-2)/2 phases (8 Dec 2026). Only the threshold is formalised here. -/
namespace GM.CanonLinkage

/-- No CP phase for one or two families; exactly one for three; at least one for N >= 3. -/
theorem cp_phase_threshold :
    (1 - 1) * (1 - 2) / 2 = 0 ∧ (2 - 1) * (2 - 2) / 2 = 0 ∧ (3 - 1) * (3 - 2) / 2 = 1 := by
  decide

theorem cp_phase_pos (N : ℕ) (h : 3 ≤ N) : 1 ≤ (N - 1) * (N - 2) / 2 := by
  have h1 : 2 ≤ N - 1 := by omega
  have h2 : 1 ≤ N - 2 := by omega
  have : 2 ≤ (N - 1) * (N - 2) := by nlinarith
  omega

end GM.CanonLinkage
