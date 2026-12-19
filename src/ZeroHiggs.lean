import Mathlib

/-!
# The zero-Higgs boundary of a gauge-covariant source (P17-4)

Conditionally on the primitive's shape (below), the amended native source has the form
`S r = P + r • H`: the primitive `P` (which `NativeLinkCovariance` shows intertwines a gauge element
when the links are transformed with it, `P ↦ P'`) plus the Higgs term `H` scaled by the radial
value `r`. The Higgs table is invariant only
under a subgroup (colour and electric charge, recorded in EKOS 8 December). Everything here is over
the reals, so the conjugate-linear Higgs term enters as a real-linear matrix after realification.

* `covariant_iff`: for a gauge element `(Lr, Lc)` under which `P` is covariant, the source at
  radius `r` is covariant exactly when `r = 0` or the element preserves the Higgs term.
* `symmetry_at_zero`, `symmetry_off_zero`: so, among the actions for which `P` is covariant, at
  `r = 0` every one is a symmetry and at every `r ≠ 0` exactly those that also preserve `H`. The
  symmetry is constant on `r ≠ 0`; it strictly enhances at `r = 0` exactly when some such action
  fails to preserve `H` (the EKOS-recorded Higgs stabiliser says weak SU(2) and hypercharge do).
* `source_continuous`, `source_zero`: the source depends continuously (affinely) on `r` and equals
  the primitive at `r = 0`, so the `r = 0` sector is the continuous limit of the `r ≠ 0` sector.
* `gram_continuous`: the Gram matrix `Sᵀ S`, whose eigenvalues are the squared masses, is continuous
  in `r` too, so the spectrum at `r = 0` is the limit of the spectra at `r ≠ 0`.

Scope. This characterises the boundary for any source of the stated form. The admitted radial
source has this form by definition: `nativeRadialSource root z links r = nativePrimitive root z links
+ r • reconstructedQH` (`R2AllRootNativeRadialApplication.lean`, sha256 2221a9df, in the native
section-recovery build). What stays open is that `nativePrimitive` has the covariant shape of
`NativeLinkCovariance` (the identity recorded under P17-1), and the Higgs stabiliser is the
EKOS-recorded result, not proved here. Not characterised here: the conjugate-linear Higgs block
and any Nambu doubling or constraints in the physical state count (this is a real-matrix theorem
after realification), and any universal mass multiplicity or massless mode at `r = 0` (the Gram
spectrum at zero is whatever `P` gives). Corrected after independent review, 19 December 2026.
-/

namespace ToE.ZeroHiggs

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The source at radius `r`. -/
def source (P H : Matrix m n ℝ) (r : ℝ) : Matrix m n ℝ := P + r • H

/-- **Covariance at radius `r` holds exactly when `r = 0` or the element preserves `H`.** -/
theorem covariant_iff {P P' H : Matrix m n ℝ} {Lr : Matrix m m ℝ} {Lc : Matrix n n ℝ}
    (hP : Lr * P = P' * Lc) (r : ℝ) :
    Lr * source P H r = source P' H r * Lc ↔ r = 0 ∨ Lr * H = H * Lc := by
  unfold source
  rw [Matrix.mul_add, Matrix.add_mul, hP, Matrix.mul_smul, Matrix.smul_mul]
  constructor
  · intro h
    have h' : r • (Lr * H - H * Lc) = 0 := by
      rw [smul_sub]
      exact sub_eq_zero.2 (add_left_cancel h)
    rcases smul_eq_zero.1 h' with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h0)
  · rintro (h0 | h0)
    · simp [h0]
    · rw [h0]

/-- **At `r = 0` every element under which `P` is covariant is a symmetry.** -/
theorem symmetry_at_zero {P P' H : Matrix m n ℝ} {Lr : Matrix m m ℝ} {Lc : Matrix n n ℝ}
    (hP : Lr * P = P' * Lc) : Lr * source P H 0 = source P' H 0 * Lc :=
  (covariant_iff hP 0).2 (Or.inl rfl)

/-- **At every `r ≠ 0` the symmetry is exactly the stabiliser of the Higgs term.** -/
theorem symmetry_off_zero {P P' H : Matrix m n ℝ} {Lr : Matrix m m ℝ} {Lc : Matrix n n ℝ}
    (hP : Lr * P = P' * Lc) {r : ℝ} (hr : r ≠ 0) :
    Lr * source P H r = source P' H r * Lc ↔ Lr * H = H * Lc := by
  rw [covariant_iff hP r]
  exact ⟨fun h => h.resolve_left hr, Or.inr⟩

theorem source_zero (P H : Matrix m n ℝ) : source P H 0 = P := by simp [source]

/-- **The source depends continuously on the radius.** -/
theorem source_continuous (P H : Matrix m n ℝ) : Continuous (source P H) :=
  continuous_const.add (continuous_id.smul continuous_const)

/-- **The Gram matrix, whose eigenvalues are the squared masses, is continuous in the radius.** -/
theorem gram_continuous (P H : Matrix m n ℝ) :
    Continuous fun r => (source P H r)ᵀ * source P H r :=
  ((source_continuous P H).matrix_transpose).matrix_mul (source_continuous P H)

end ToE.ZeroHiggs
