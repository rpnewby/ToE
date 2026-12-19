import Mathlib
import NativeComplexOrientation
import LeastDisturbance

/-!
# NA-H2: second-round principles (E1, E2) and block-frame covariance (SYM-3, F1)

Protocol: rpnewby/GRA `docs/NA_H2_PROTOCOL.md` (PR #181), committed before these tests.

**E1, self-oriented history (target P1).** For a fixed labelled comparison, reversal is inversion,
and a history is self-oriented when σ⁻¹ ≠ σ.
* `self_oriented_iff`: σ⁻¹ ≠ σ exactly when σ² ≠ 1.
* `reversal_changes_J`: the native complex structure of the reversed history is `−J`
  (`NativeComplexOrientation.polarJ_inv`), so reversal changes `J` exactly when `J ≠ 0`, which by
  `NativeComplex.spine_J_ne_zero_iff` is σ² ≠ 1; lasting replay is `InitialState.lasting_iff_J`
  (with λ ≠ 0).
Reading: with labels fixed, P1 is equivalent to the history being distinguishable from its own
reversal. Relocation: it does not force P1 from the six, and since σ and σ⁻¹ are conjugate, unlabelled
cycle data cannot tell them apart, so no intrinsic arrow is shown.

**E2, fewest elementary exchanges (target P2).**
* `swap_involutive`: a single exchange gives an involution (and the empty word the identity).
* `two_swaps`: a product of two exchanges is a non-involution exactly when it is a three-cycle.
* `overlap_three_cycle`: overlapping exchanges give a three-cycle.
Reading (with one step not formalised here: every three-cycle `(a b c)` is `(a c)(a b)`): on at least
three points the fewest exchanges giving a non-involution is two, and the non-involutions so reached
are exactly the three-cycles, the same class as P2. Word length and the global minimum are not
formalised. Selects a class, not a unique σ. Relocation.

**F1, block-frame covariance (SYM-3, premise F).**
* `Aσ_mul`, `Aσ_one`: the relabelling is a representation.
* `link_transform`: a change of frame `g_x` at the source and `g_y` at the target sends a native link
  `τ` to `g_y τ g_x⁻¹`, and its relabelling to `A g_y · A τ · (A g_x)⁻¹`.
* `mean_transform`: with frames constant on a block, any weighted block mean of links is a covariant
  operator, `M ↦ A g_y · M · (A g_x)⁻¹`. It need not be invertible or unitary.
* `commutant_preserves_J`: frame changes that commute with σ commute with its native `J`
  (sufficient; the converse for σ of order three is a further argument).
Reading (independent review, 19 Dec): for a three-cycle on four possibilities, exactly `1, σ, σ²`
commute with σ, so the native frame group that preserves `J` is `Z3`, acting by cube roots of unity;
a swap inside the cycle reverses `J`. Premise F with native (permutation) frames therefore gives only a
discrete `Z3` frame symmetry, not a continuous `U(1)` gauge field. Continuous local frames are a
further premise beyond `NativeGauge`.

Classification: E1, E2 relocations; F1 conditional derivation of covariance, and a no-go for a native
continuous `U(1)` from premise F alone.
-/

namespace ToE.RoundTwo

open ToE.NativeComplex ToE.NativeComplexOrientation
open ToE.SpineJoin (E)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### E1 -/

omit [Fintype ι] [DecidableEq ι] in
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

omit [Fintype ι] in
theorem swap_involutive (a b : ι) : Equiv.swap a b * Equiv.swap a b = 1 :=
  Equiv.swap_mul_self a b

omit [Fintype ι] in
/-- Exchanges on disjoint pairs commute. -/
theorem swap_comm_disjoint {a b c d : ι} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases hxa : x = a
  · subst hxa; simp [Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hbc hbd]
  by_cases hxb : x = b
  · subst hxb; simp [Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_of_ne_of_ne hac had]
  by_cases hxc : x = c
  · subst hxc
    simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hbd)]
  by_cases hxd : x = d
  · subst hxd
    simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hbd),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)]
  rw [Equiv.swap_apply_of_ne_of_ne hxc hxd, Equiv.swap_apply_of_ne_of_ne hxa hxb,
    Equiv.swap_apply_of_ne_of_ne hxc hxd]

/-- **A product of two exchanges is a non-involution exactly when it is a three-cycle.** -/
theorem two_swaps {a b c d : ι} (hab : a ≠ b) (hcd : c ≠ d) :
    (Equiv.swap a b * Equiv.swap c d) * (Equiv.swap a b * Equiv.swap c d) ≠ 1 ↔
      (Equiv.swap a b * Equiv.swap c d).IsThreeCycle := by
  refine ⟨fun h => ?_, fun h => ToE.LeastDisturbance.threeCycle_not_involution h⟩
  by_cases hac : a = c
  · rw [← hac] at h hcd ⊢
    by_cases hbd : b = d
    · rw [← hbd] at h; simp at h
    · exact Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hcd hbd
  by_cases had : a = d
  · rw [← had] at h hcd ⊢
    rw [Equiv.swap_comm c a] at h ⊢
    by_cases hbc : b = c
    · rw [← hbc] at h; simp at h
    · exact Equiv.Perm.isThreeCycle_swap_mul_swap_same hab (Ne.symm hcd) hbc
  by_cases hbc : b = c
  · rw [← hbc] at h hcd ⊢
    rw [Equiv.swap_comm a b] at h ⊢
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (Ne.symm hab) hcd had
  by_cases hbd : b = d
  · rw [← hbd] at h hcd ⊢
    rw [Equiv.swap_comm a b, Equiv.swap_comm c b] at h ⊢
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (Ne.symm hab) (Ne.symm hcd) hac
  · exfalso
    apply h
    have hcomm := swap_comm_disjoint hac had hbc hbd
    calc (Equiv.swap a b * Equiv.swap c d) * (Equiv.swap a b * Equiv.swap c d)
        = Equiv.swap a b * (Equiv.swap c d * Equiv.swap a b) * Equiv.swap c d := by
          simp only [mul_assoc]
      _ = Equiv.swap a b * (Equiv.swap a b * Equiv.swap c d) * Equiv.swap c d := by rw [hcomm]
      _ = 1 := by simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- Every product `swap a b * swap a c` of overlapping exchanges is a three-cycle (Mathlib). -/
theorem overlap_three_cycle {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Equiv.swap a b * Equiv.swap a c).IsThreeCycle :=
  Equiv.Perm.isThreeCycle_swap_mul_swap_same hab hac hbc

/-! ### F1 -/

omit [DecidableEq ι] in
theorem Aσ_mul (σ τ : Equiv.Perm ι) : Aσ σ * Aσ τ = Aσ (σ * τ) := by
  refine LinearMap.ext fun x => ?_
  ext p
  simp only [Module.End.mul_apply, Aσ_apply]
  rfl

omit [DecidableEq ι] in
theorem Aσ_one : Aσ (1 : Equiv.Perm ι) = 1 := by
  refine LinearMap.ext fun x => ?_
  ext p
  rfl

omit [DecidableEq ι] in
/-- **A change of frame at both ends transforms a link's relabelling as a gauge link.** -/
theorem link_transform (gx gy τ : Equiv.Perm ι) :
    Aσ (gy * τ * gx⁻¹) = Aσ gy * Aσ τ * Aσ gx⁻¹ := by
  rw [Aσ_mul, Aσ_mul]

omit [DecidableEq ι] in
/-- **The block mean transforms as a gauge link under block-constant frames.** -/
theorem mean_transform (gx gy : Equiv.Perm ι) {k : ℕ} (τ : Fin k → Equiv.Perm ι) (w : Fin k → ℝ) :
    (∑ i, w i • Aσ (gy * τ i * gx⁻¹)) = Aσ gy * (∑ i, w i • Aσ (τ i)) * Aσ gx⁻¹ := by
  simp only [link_transform, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- **Frame changes commuting with σ commute with its native `J`.** -/
theorem commutant_preserves_J (σ g : Equiv.Perm ι) (h : g * σ = σ * g) :
    Aσ g * polarJ (skew_Tσ σ) = polarJ (skew_Tσ σ) * Aσ g := by
  have c1 : σ⁻¹ * g⁻¹ = g⁻¹ * σ⁻¹ := by rw [← mul_inv_rev, ← mul_inv_rev, h]
  have c2 : σ * g⁻¹ = g⁻¹ * σ := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← h, ← mul_assoc, inv_mul_cancel, one_mul]
  have e1 : ∀ q : ι × ι, (σ.prodCongr σ).symm ((g.prodCongr g).symm q) =
      (g.prodCongr g).symm ((σ.prodCongr σ).symm q) := fun q =>
    Prod.ext (congrArg (· q.1) c1) (congrArg (· q.2) c1)
  have e2 : ∀ q : ι × ι, (σ.prodCongr σ) ((g.prodCongr g).symm q) =
      (g.prodCongr g).symm ((σ.prodCongr σ) q) := fun q =>
    Prod.ext (congrArg (· q.1) c2) (congrArg (· q.2) c2)
  have hT : Aσ g * Tσ σ = Tσ σ * Aσ g := by
    refine LinearMap.ext fun x => ?_
    ext p
    simp only [Module.End.mul_apply, Aσ_apply, Tσ_apply]
    rw [e1, e2]
  exact cs_comm (skew_Tσ σ) gInv hT

end ToE.RoundTwo
