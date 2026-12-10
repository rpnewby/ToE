import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

/-!
# One family from the occupation states of five fermionic modes

If the five carrier roles are fermionic modes (`FermiMode.two_modes_anticommute`), the matter
states are their occupation patterns: one state for each subset S of the five modes, carrying
U(1) charge Σ_{i ∈ S} yᵢ (the Fock space of n CAR modes is the exterior algebra Λ•ℂⁿ, cited).
Fermion parity, |S| mod 2, is superselected (cited), so physical matter lies in one parity
sector.

* `even_sector`: the even sector has 16 states: 1 with no mode occupied, 10 with two, 5 with
  four. That is Λ⁰ ⊕ Λ²F ⊕ Λ⁴F, and Λ⁴F ≅ F* for SU(5): one family plus a singlet.
* `odd_sector`: the odd sector has 5 + 10 + 1 states, Λ¹ ⊕ Λ³ ⊕ Λ⁵: the conjugate family.
* `even_sector_anomaly_free`: for every traceless charge the cubic anomaly over the even
  sector vanishes.
So "matter is one Λ²F and one F*" follows, up to conjugation and a singlet, from: matter states
are the occupation states of the five carrier modes, and matter keeps exactly one parity sector,
once. Keeping one sector is the chirality (SO(10) Weyl) premise: superselection forbids
superposing the sectors but does not remove one, and the full Fock space 16 ⊕ 16̄ is vector-like.
Keeping it once is an irreducibility premise. What this removes is the dimension-minimisation
over anomaly-free contents used in `minimal_family`. Anomaly freedom does not select the sector:
the odd sector and the whole Fock space are anomaly-free too (complementing S negates the
charge). This is the Wilczek–Zee spinor 16 of SO(10) restricted to SU(5); the mixed,
gravitational and global anomalies hold but are cited, and the identification of occupation
states with Weyl field components is interpretive. The link between the five carrier roles and
`Fin 5` is not formalised.
-/

open Finset

namespace ToE.FockMatter

def evenSubsets : Finset (Finset (Fin 5)) := univ.filter (fun S => S.card % 2 = 0)
def oddSubsets : Finset (Finset (Fin 5)) := univ.filter (fun S => S.card % 2 = 1)

theorem even_sector : evenSubsets.card = 16 ∧
    (evenSubsets.filter (fun S => S.card = 0)).card = 1 ∧
    (evenSubsets.filter (fun S => S.card = 2)).card = 10 ∧
    (evenSubsets.filter (fun S => S.card = 4)).card = 5 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem odd_sector : oddSubsets.card = 16 ∧
    (oddSubsets.filter (fun S => S.card = 1)).card = 5 ∧
    (oddSubsets.filter (fun S => S.card = 3)).card = 10 ∧
    (oddSubsets.filter (fun S => S.card = 5)).card = 1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem even_explicit : evenSubsets = {∅, {0,1}, {0,2}, {0,3}, {0,4}, {1,2}, {1,3}, {1,4},
    {2,3}, {2,4}, {3,4}, {1,2,3,4}, {0,2,3,4}, {0,1,3,4}, {0,1,2,4}, {0,1,2,3}} := by
  decide

theorem even_sector_anomaly_free (y : Fin 5 → ℚ) (h : y 0 + y 1 + y 2 + y 3 + y 4 = 0) :
    ∑ S ∈ evenSubsets, (∑ i ∈ S, y i) ^ 3 = 0 := by
  rw [even_explicit]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Finset.sum_empty]
  simp only [Finset.sum_singleton]
  have e : (∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 5)), y i) = y 0 + y 1 + y 2 + y 3 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  rw [e]
  linear_combination (8*y 0^2 + 4*y 0*y 1 + 4*y 0*y 2 + 4*y 0*y 3 + 4*y 0*y 4 + 8*y 1^2 +
    4*y 1*y 2 + 4*y 1*y 3 + 4*y 1*y 4 + 8*y 2^2 + 4*y 2*y 3 + 4*y 2*y 4 + 8*y 3^2 + 4*y 3*y 4 +
    8*y 4^2) * h

end ToE.FockMatter
