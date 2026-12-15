import Mathlib
import FamilyCount

/-!
# The family window (G08, premise P6)

`FamilyCount` proves two counting constraints on the number of families `N`: a physical CP
phase needs `N ≥ 3` (`minimal_cp_family`), and the one-loop QCD coefficient `11 − 4N/3` with two
colour-triplet Dirac quarks per family and no other coloured matter is positive exactly for
`N ≤ 8` (`asymptotic_freedom`). Each family is anomaly-free on its own, so anomaly freedom puts
no bound on `N`. This file settles what the two constraints decide together.

* `cp_pos_iff`: a physical CP phase exists iff `N ≥ 3`.
* `admissible_iff`: both constraints hold iff `3 ≤ N ≤ 8`.
* `admissible_set`: the admissible family numbers are exactly `{3, 4, 5, 6, 7, 8}`.
* `three_not_forced`: `N = 4` is admissible, so the constraints do not force three families.
* `least_three`, `greatest_eight`: three is the least admissible value and eight the greatest.

Classification for P6 ("minimality selects three families"): an impossibility result and a
conditional derivation. From the admitted constraints the family number is not derivable; six
values survive. Three follows exactly under a minimality principle (choose the least admissible
value), and the constraints give no reason to prefer the least value to the greatest. The
physics behind the constraints (rephasing, the β-coefficient, the matter content entering it)
is cited in `FamilyCount`, not formalised; whether CP violation is a required datum is itself
an empirical input.
-/

namespace ToE.FamilyWindow

open ToE.FamilyCount

/-- A family number is admissible when it has a physical CP phase and keeps QCD asymptotically
free. -/
def Admissible (N : ℕ) : Prop := 0 < cpPhases N ∧ (0 : ℚ) < 11 - 4 * N / 3

/-- **A physical CP phase exists iff there are at least three families.** -/
theorem cp_pos_iff (N : ℕ) : 0 < cpPhases N ↔ 3 ≤ N := by
  constructor
  · intro h
    exact (minimal_cp_family).2.2.2 N h
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
    unfold cpPhases
    apply Nat.div_pos _ two_pos
    have h1 : k + 3 - 1 = k + 2 := by omega
    have h2 : k + 3 - 2 = k + 1 := by omega
    rw [h1, h2]
    nlinarith

/-- **The window.** Both constraints hold iff `3 ≤ N ≤ 8`. -/
theorem admissible_iff (N : ℕ) : Admissible N ↔ 3 ≤ N ∧ N ≤ 8 := by
  unfold Admissible
  rw [cp_pos_iff, asymptotic_freedom]

/-- The admissible family numbers are exactly `{3, 4, 5, 6, 7, 8}`. -/
theorem admissible_set : {N | Admissible N} = Set.Icc 3 8 := by
  ext N
  simp [admissible_iff]

/-- **Three families are not forced**: four is admissible too. -/
theorem three_not_forced : Admissible 3 ∧ Admissible 4 := by
  simp [admissible_iff]

/-- **Minimality selects three.** -/
theorem least_three : IsLeast {N | Admissible N} 3 := by
  rw [admissible_set]
  exact isLeast_Icc (by norm_num)

/-- **Maximality would select eight.** -/
theorem greatest_eight : IsGreatest {N | Admissible N} 8 := by
  rw [admissible_set]
  exact isGreatest_Icc (by norm_num)

end ToE.FamilyWindow
