import Mathlib
import NativeComplexOrientation
import LeastDisturbance

/-!
# NA-H2: second-round principles (E1, E2) and block-frame covariance (SYM-3, F1)

Protocol: rpnewby/GRA `docs/NA_H2_PROTOCOL.md` (PR #181), committed before these tests.

**E1, self-oriented history (target P1).** A history is self-oriented when reversing the compared
order changes what it records: σ⁻¹ ≠ σ.
* `self_oriented_iff`: σ⁻¹ ≠ σ exactly when σ² ≠ 1.
* `reversal_changes_J`: the native complex structure of the reversed history is `−J`
  (`NativeComplexOrientation.polarJ_inv`), so reversal changes `J` exactly when `J ≠ 0`, which by
  `NativeComplex.spine_J_ne_zero_iff` is lasting motion.
Reading: P1 (lasting motion) is equivalent to the history being distinguishable from its own
reversal. Relocation, with a physical reading: a world whose settling history carries its own arrow.

**E2, fewest elementary exchanges (target P2).**
* `swap_involutive`: no exchange or a single exchange gives an involution.
* `two_swaps`: a product of two exchanges is either an involution or a three-cycle; it is a
  non-involution exactly when it is a three-cycle.
* `three_cycle_two_swaps`: every three-cycle is a product of two exchanges.
Reading: among non-involutions, those reached by the fewest exchanges (two) are exactly the
three-cycles. E2 selects the same σ as least disturbance (P2) and as least endpoint burden (NA-H1
C3), with a different cost. Relocation, now by three independent costs that agree.

**F1, block-frame covariance (SYM-3, premise F).**
* `Aσ_mul`: the relabelling is multiplicative.
* `link_transform`: a change of frame `g_x` at the source and `g_y` at the target sends a native link
  `τ` to `g_y τ g_x⁻¹`, and its relabelling to `A g_y · A τ · (A g_x)⁻¹`.
* `mean_transform`: so, with frames constant on a block, the block mean of links transforms as a
  gauge link: `M ↦ A g_y · M · (A g_x)⁻¹`.
* `commutant_preserves_J`: frame changes that commute with σ commute with its native `J`.
Reading: under premise F the block mean is a gauge link. That its polar factor transforms the same
way, and the continuum limit of the phases, are the remaining steps of Part B.

Classification: E1, E2 relocations; F1 conditional derivation (first step of the SYM-3 route).
-/

namespace ToE.RoundTwo

open ToE.NativeComplex ToE.NativeComplexOrientation
open ToE.SpineJoin (E)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### E1 -/

theorem self_oriented_iff (σ : Equiv.Perm ι) : σ⁻¹ ≠ σ ↔ σ * σ ≠ 1 := by
  rw [not_iff_not, inv_eq_iff_mul_eq_one]

theorem reversal_changes_J (σ : Equiv.Perm ι) :
    polarJ (skew_Tσ σ⁻¹) ≠ polarJ (skew_Tσ σ) ↔ polarJ (skew_Tσ σ) ≠ 0 := by
  rw [polarJ_inv]
  constructor
  · intro h h0; apply h; rw [h0, neg_zero]
  · intro h heq
    apply h
    have : (2 : ℝ) • polarJ (skew_Tσ σ) = 0 := by rw [two_smul]; nth_rewrite 1 [← heq]; simp
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)

/-! ### E2 -/

theorem swap_involutive (a b : ι) : Equiv.swap a b * Equiv.swap a b = 1 :=
  Equiv.swap_mul_self a b

/-- **A product of two exchanges is a non-involution exactly when it is a three-cycle.** -/
theorem two_swaps {a b c d : ι} (hab : a ≠ b) (hcd : c ≠ d) :
    (Equiv.swap a b * Equiv.swap c d) * (Equiv.swap a b * Equiv.swap c d) ≠ 1 ↔
      (Equiv.swap a b * Equiv.swap c d).IsThreeCycle := by
  refine ⟨fun h => ?_, fun h => ToE.LeastDisturbance.threeCycle_not_involution h⟩
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd; simp at h
    · exact Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hcd hbd
  by_cases had : a = d
  · subst had
    by_cases hbc : b = c
    · subst hbc; rw [Equiv.swap_comm c a] at h; simp at h
    · rw [Equiv.swap_comm c a]
      exact Equiv.Perm.isThreeCycle_swap_mul_swap_same hab (Ne.symm hcd) hbc
  by_cases hbc : b = c
  · subst hbc
    rw [Equiv.swap_comm a b]
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (Ne.symm hab) hcd (Ne.symm had)
  by_cases hbd : b = d
  · subst hbd
    rw [Equiv.swap_comm a b, Equiv.swap_comm c b]
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (Ne.symm hab) (Ne.symm hcd) hac
  · exfalso
    apply h
    have hcomm : Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b :=
      Equiv.swap_mul_swap_mul_swap_of_disjoint hac had hbc hbd |>.symm ▸ by
        exact (Equiv.Perm.Disjoint.commute (Equiv.Perm.disjoint_iff_disjoint_support.2
          (by
            rw [Equiv.Perm.support_swap hab, Equiv.Perm.support_swap hcd]
            simp [Finset.disjoint_left, hac, had, hbc, hbd]))).eq
    calc (Equiv.swap a b * Equiv.swap c d) * (Equiv.swap a b * Equiv.swap c d)
        = Equiv.swap a b * (Equiv.swap c d * Equiv.swap a b) * Equiv.swap c d := by group
      _ = Equiv.swap a b * (Equiv.swap a b * Equiv.swap c d) * Equiv.swap c d := by rw [hcomm]
      _ = 1 := by simp [← mul_assoc]

theorem three_cycle_two_swaps {σ : Equiv.Perm ι} (h : σ.IsThreeCycle) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ σ = Equiv.swap a b * Equiv.swap a c := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := h.exists_swap_mul_swap_same
  exact ⟨a, b, c, hab, hac, hbc, rfl⟩

/-! ### F1 -/

theorem Aσ_mul (σ τ : Equiv.Perm ι) : Aσ σ * Aσ τ = Aσ (σ * τ) := by
  refine LinearMap.ext fun x => ?_
  ext p
  simp only [Module.End.mul_apply, Aσ_apply]
  rfl

theorem Aσ_one : Aσ (1 : Equiv.Perm ι) = 1 := by
  refine LinearMap.ext fun x => ?_
  ext p
  simp [Aσ_apply]

/-- **A change of frame at both ends transforms a link's relabelling as a gauge link.** -/
theorem link_transform (gx gy τ : Equiv.Perm ι) :
    Aσ (gy * τ * gx⁻¹) = Aσ gy * Aσ τ * Aσ gx⁻¹ := by
  rw [Aσ_mul, Aσ_mul]

/-- **The block mean transforms as a gauge link under block-constant frames.** -/
theorem mean_transform (gx gy : Equiv.Perm ι) {k : ℕ} (τ : Fin k → Equiv.Perm ι) (w : Fin k → ℝ) :
    (∑ i, w i • Aσ (gy * τ i * gx⁻¹)) = Aσ gy * (∑ i, w i • Aσ (τ i)) * Aσ gx⁻¹ := by
  simp only [link_transform, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- **Frame changes commuting with σ commute with its native `J`.** -/
theorem commutant_preserves_J (σ g : Equiv.Perm ι) (h : g * σ = σ * g) :
    Aσ g * polarJ (skew_Tσ σ) = polarJ (skew_Tσ σ) * Aσ g := by
  have hT : Aσ g * Tσ σ = Tσ σ * Aσ g := by
    refine LinearMap.ext fun x => ?_
    ext p
    simp only [Module.End.mul_apply, Aσ_apply, Tσ_apply]
    have h1 : ∀ q : ι × ι, (σ.prodCongr σ) ((g.prodCongr g).symm q) =
        (g.prodCongr g).symm ((σ.prodCongr σ) q) := by
      intro q
      have hs : σ * g⁻¹ = g⁻¹ * σ := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← h, ← mul_assoc, inv_mul_cancel, one_mul]
      ext <;> simp [Equiv.Perm.mul_apply] <;> [exact congrArg (· q.1) hs; exact congrArg (· q.2) hs]
    rw [Tσ_apply, Tσ_apply]
    congr 1
    · simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply]
      congr 1
      ext <;> simp [← Equiv.Perm.mul_apply, h]
    · rw [h1]
  exact cs_comm (skew_Tσ σ) gInv hT

end ToE.RoundTwo
