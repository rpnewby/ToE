import Mathlib
import NativeSigma
import NativeComplex

/-!
# A U(3) colour block from a history of the six, and why the six do not force it (SYM-2)

`NativeComplex` builds a complex structure J from the lasting coupling τσ and shows, for the
permutation σ₄ of four possibilities (a three-cycle with one fixed point), that the norm-
preserving maps commuting with τσ₄ and fixing its kernel are exactly U(5) acting through J
(`n4_U5`), and that the joint closure constraint cuts this to the U(2) × U(3) block form
(`joint_unitary`). `NativeSU3.tau_yields` gives SU(3) on a native ℂ³ from burden and the
lasting coupling. None of these inserts the group: it is the symmetry of native structure,
read in an explicitly supplied and verified frame `e4`. What they take as given is σ.
`NativeSigma` fixes σ from the history.

* `su3_history`: there is a model of the six on four possibilities whose native σ (the
  relative permutation from the settled registration to the first complete one) is σ₄. For
  that history J ≠ 0, the symmetry of the lasting sector is exactly U(5) through J, and under
  the joint closure constraint exactly the U(2) × U(3) block form. So a U(3) block (which
  contains SU(3)) arises from a history of the six; the group is not inserted, the frame is
  explicit, and the reference rule is stipulated.
* `no_su3_history`: there is a model of the six on four possibilities whose native σ is the
  identity; there J = 0, so the lasting coupling gives no complex structure and no colour
  block.
* `six_leave_colour_open`: both kinds of history satisfy the six. The six neither force nor
  forbid the colour block; whether it appears is a fact about how the history settled.

Reading. The U(3) block is reduced to one native fact about the history: its settling
permutation has cycle type (3, 1) on four possibilities (independent review, 19 Dec: an
enumeration of all 24 permutations finds no other cycle type giving the jointly constrained
U(3) factor; that enumeration is not formalised here). The group is not inserted; the frame
`e4` is explicit. Not shown: that the six (or any further law) select histories of that type,
the restriction from U(3) to determinant one (SU(3)), and that the block is physical colour
(the operator-to-gauge assignment). Classification: existence and separation.
-/

namespace ToE.NativeColour

open ToE.SixConditions ToE.ConditionNeighbourhood ToE.NativeSigma ToE.NativeComplex

/-- **SU(3) from a history of the six.** -/
theorem su3_history :
    P (refSys σ4) ∧
      nativeSigma (refSys_first σ4).2 Function.injective_id = σ4 ∧
      polarJ (skew_Tσ (nativeSigma (refSys_first σ4).2 Function.injective_id)) ≠ 0 ∧
      (∀ U : SpineJoin.E (Fin 4) →ₗ[ℝ] SpineJoin.E (Fin 4),
        ((∀ x, ‖U x‖ = ‖x‖) ∧
            U * Tσ (nativeSigma (refSys_first σ4).2 Function.injective_id) =
              Tσ (nativeSigma (refSys_first σ4).2 Function.injective_id) * U ∧
            ∀ x, Tσ (nativeSigma (refSys_first σ4).2 Function.injective_id) x = 0 → U x = x) ↔
          ∃ W ∈ Matrix.unitaryGroup (Fin 5) ℂ, U = act J4 e4 W) ∧
      (∀ W ∈ Matrix.unitaryGroup (Fin 5) ℂ,
        PresJoint (act J4 e4 W) ↔
          ∀ k l, (k = 0 ∨ k = 1) → l ≠ 0 → l ≠ 1 → W k l = 0 ∧ W l k = 0) := by
  obtain ⟨hP, hσ⟩ := nativeSigma_any (by norm_num : 2 ≤ 4) σ4
  refine ⟨hP, hσ, ?_, ?_, fun W hW => joint_unitary hW⟩
  · rw [hσ, spine_J_ne_zero_iff]
    exact ⟨0, by decide⟩
  · intro U
    rw [hσ]
    exact n4_U5 U

/-- **No colour block from the identity history.** -/
theorem no_su3_history :
    P (refSys (1 : Equiv.Perm (Fin 4))) ∧
      nativeSigma (refSys_first (1 : Equiv.Perm (Fin 4))).2 Function.injective_id = 1 ∧
      polarJ (skew_Tσ (nativeSigma (refSys_first (1 : Equiv.Perm (Fin 4))).2
        Function.injective_id)) = 0 := by
  obtain ⟨hP, hσ⟩ := nativeSigma_any (by norm_num : 2 ≤ 4) (1 : Equiv.Perm (Fin 4))
  refine ⟨hP, hσ, ?_⟩
  rw [hσ]
  by_contra h
  obtain ⟨a, ha⟩ := (spine_J_ne_zero_iff (1 : Equiv.Perm (Fin 4))).1 h
  exact ha rfl

/-- **The six leave the colour block open.** -/
theorem six_leave_colour_open :
    (∃ s : System, P s ∧ ∃ (N t : ℕ) (κ k : s.Ω → s.Λ) (hκ : Function.Injective κ)
        (hk : FirstComplete s κ t k), SettledBy s N κ ∧ ∃ e : s.Ω ≃ Fin 4,
          e.permCongr (nativeSigma hk hκ) = σ4) ∧
      (∃ s : System, P s ∧ ∃ (N t : ℕ) (κ k : s.Ω → s.Λ) (hκ : Function.Injective κ)
        (hk : FirstComplete s κ t k), SettledBy s N κ ∧ nativeSigma hk hκ = 1 ∧
          Nat.card s.Ω = 4) := by
  refine ⟨⟨refSys σ4, (nativeSigma_any (by norm_num) σ4).1, 1, 0, id, ⇑σ4, Function.injective_id,
    (refSys_first σ4).2, (refSys_first σ4).1, Equiv.refl _, ?_⟩,
    ⟨refSys 1, (nativeSigma_any (by norm_num) (1 : Equiv.Perm (Fin 4))).1, 1, 0, id, ⇑(1 : Equiv.Perm (Fin 4)),
      Function.injective_id, (refSys_first 1).2, (refSys_first 1).1,
      (nativeSigma_any (by norm_num) (1 : Equiv.Perm (Fin 4))).2, by simp⟩⟩
  ext x
  simp only [Equiv.permCongr_apply, Equiv.refl_apply, Equiv.refl_symm]
  exact congrArg (fun p : Equiv.Perm (Fin 4) => (p x : ℕ)) (nativeSigma_any (by norm_num) σ4).2

end ToE.NativeColour
