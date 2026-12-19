import Mathlib
import NativeComplex
import NativeComplexOrientation

/-!
# Comparison maps from the native lasting sector to a complex carrier

The owner's obligation (19 December 2026): the missing step is not another computation of the
native complex structure `J_nat = T_σ(-T_σ²)^{-1/2}` but a comparison map
`I : range T_σ → M_ℝ` with `I J_nat = J_M I`, built from native data, together with its
orientation, its compatibility with matter conjugation, and its canonicity or the exact symmetry
it is unique up to. This module proves what the complex structures, and the native closure
constraints, determine.

**General (any complex frame).** A comparison map (`IsIntertwiner`) is a real-linear map to
`ℂ^d` with `I (J x) = i · I x` that vanishes on `ker J`.
* `chiL_intertwiner`: the frame coordinates `chiL J e` are one.
* `intertwiner_eq`, `intertwiner_iff`, `colMat_comp`: every comparison map is
  `W ∘ chiL J e` for exactly one complex matrix `W`, its matrix of values on the frame, and every
  `W` gives one. So the complex structures alone determine `I` only up to `GL(d, ℂ)` acting on
  the target (`intertwiner_torsor`: two comparisons with invertible matrices differ by one
  matrix), and up to `U(d)` among those with unitary matrix. There is no canonical comparison
  from `J` alone.
* Orientation and conjugation: `chiL_neg`, `frame_neg`: for `-J` the frame coordinates are the
  complex conjugates; `star_I_smul` is `C J_M = -J_M C` for matter conjugation `C`;
  `conj_intertwiner`: if `I` is a comparison for `J`, then `C ∘ I` is one for `-J`.

**The spine (`σ`).** `reversed_comparison`: reversing the order of the two compared replays
replaces `σ` by `σ⁻¹` and `J_nat` by `-J_nat` (`NativeComplexOrientation.polarJ_inv`), and the
comparison maps for the reversed order are exactly the conjugates of those for the original
order. So the comparison respects conjugation and does not silently choose a sign; which order
is forward is the input from `S`.

**`n = 4`, σ a three-cycle with one fixed point.** The lasting sector is ten-dimensional
(`NativeComplex.finrank_range4`) and `chiL J4 e4` is a comparison onto `ℂ⁵`. The native joint
closure constraint (row and column sums zero) singles out a complex three-dimensional subspace
of the lasting sector. Call a comparison `RespectsSplit` when it sends every native direction
with row and column sums zero into the last three coordinates, the colour block of a carrier
split `ℂ² ⊕ ℂ³`. Then
* `respects_iff`: a comparison respects the split iff its matrix has no entries from the colour
  columns into the first two rows;
* `respects_unitary`: a comparison with unitary matrix respects the split iff that matrix is block
  diagonal for `{0, 1} ⊔ {2, 3, 4}`, i.e. lies in `U(2) × U(3)`;
* `split_class`: the split-respecting comparisons with unitary matrix are exactly
  `W ∘ chiL J4 e4` with `W ∈ U(2) × U(3)`. The predicate is native (row and column sums), so this
  class does not depend on the frame chosen; only its representative `chiL J4 e4` does.

**Corrections from independent review (19 Dec, Codex, review.json sha256 fda08d19,
SURVIVES WITH CORRECTION).** The factorisation needs a complete frame (`hspan`, discharged for
`n = 4` by `span4`). The torsor statement is for isomorphisms: two comparisons with invertible
matrices differ by one invertible matrix, unitary if both are. "Unitary matrix" is equivalent to
the comparison being an isometry on `range J` for the Euclidean metric on `ℂ^d` (via
`inner_Phi_Phi` and polarisation); that equivalence is not stated here, and Lean's plain function
type `Fin d → ℂ` carries the sup norm, not that metric. `reversed_comparison` is for the same
frame. `RespectsSplit` uses native row and column data on the source side and is independent of
`e4`; its target plane, and the requirement to match it, are premises, and dimensions separate
the blocks without naming colour or weak. Under a change of complete orthonormal frame the matrix
changes by a unitary, so the class is frame-independent (reviewer's argument, not formalised);
`split_class` states the `e4` instance. Further native data can cut the freedom: the projected
row indicators form a triangle on line `0` and the column indicators one on line `1`; matching
both unordered triangles to given target triangles leaves `ℤ₃ × ℤ₃ × U(3)` (reviewer's
computation, not formalised), but that may exclude intended weak rotations and should be imposed
only for independently meaningful target data.

**Reading.** The native data fix the comparison up to `U(2) × U(3)`, not uniquely. That is the
correct weaker result in the owner's item 6, and it is the freedom of the lasting symmetry left
by the joint closure constraint (`NativeComplex.joint_unitary`). It is "canonical up to gauge" only
if `U(2) × U(3)` is the gauge freedom the physical claim intends; the split `ℂ² ⊕ ℂ³` of the
matter carrier, and which block is colour, are matter-side premises matched by dimension, not
derived here. Not addressed: the Higgs coefficient's antilinear block and its Nambu doubling
(item 5 beyond `C J = -J C`), and the native justification for the three premises that select σ.

Classification: characterisation (all comparison maps) and no-go (no canonical comparison from
the complex structures alone).
-/

namespace ToE.NativeComparison

open ToE.NativeComplex
open scoped InnerProductSpace Matrix

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ} {J : E →ₗ[ℝ] E} {e : Fin d → E}

/-- A comparison map: real-linear, taking `J` to multiplication by `i`, zero on `ker J`. -/
def IsIntertwiner (J : E →ₗ[ℝ] E) (I : E →ₗ[ℝ] (Fin d → ℂ)) : Prop :=
  (∀ x, I (J x) = Complex.I • I x) ∧ ∀ x, J x = 0 → I x = 0

/-- The matrix of a comparison map on the frame: column `l` is `I (e l)`. -/
def colMat (e : Fin d → E) (I : E →ₗ[ℝ] (Fin d → ℂ)) : Matrix (Fin d) (Fin d) ℂ :=
  fun k l => I (e l) k

/-- The comparison map of a matrix: `W ∘ chiL J e`. -/
noncomputable def ofMat (J : E →ₗ[ℝ] E) (e : Fin d → E) (W : Matrix (Fin d) (Fin d) ℂ) :
    E →ₗ[ℝ] (Fin d → ℂ) :=
  (W.mulVecLin.restrictScalars ℝ) ∘ₗ chiL J e

theorem ofMat_apply (W : Matrix (Fin d) (Fin d) ℂ) (x : E) : ofMat J e W x = W *ᵥ chiL J e x :=
  rfl

/-- **The frame coordinates are a comparison map.** -/
theorem chiL_intertwiner (h : IsFrame J e) : IsIntertwiner J (chiL J e) :=
  ⟨chi_J h, fun _ hx => chi_ker h hx⟩

theorem ofMat_intertwiner (h : IsFrame J e) (W : Matrix (Fin d) (Fin d) ℂ) :
    IsIntertwiner J (ofMat J e W) := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [ofMat_apply, ofMat_apply, chi_J h, Matrix.mulVec_smul]
  · rw [ofMat_apply, chi_ker h hx, Matrix.mulVec_zero]

theorem intertwiner_Phi {I : E →ₗ[ℝ] (Fin d → ℂ)} (hI : ∀ x, I (J x) = Complex.I • I x)
    (z : Fin d → ℂ) : I (Phi J e z) = colMat e I *ᵥ z := by
  funext k
  simp only [Phi_apply, map_sum, map_add, map_smul, hI, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, Matrix.mulVec, dotProduct, colMat]
  refine Finset.sum_congr rfl fun l _ => ?_
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- **Every comparison map is its matrix applied to the frame coordinates.** -/
theorem intertwiner_eq (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0)
    {I : E →ₗ[ℝ] (Fin d → ℂ)} (hI : IsIntertwiner J I) (x : E) :
    I x = colMat e I *ᵥ chiL J e x := by
  have h0 := hI.2 _ (hspan x)
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, intertwiner_Phi hI.1]

/-- The matrix of `ofMat W` is `W`. -/
theorem colMat_ofMat (h : IsFrame J e) (W : Matrix (Fin d) (Fin d) ℂ) :
    colMat e (ofMat J e W) = W := by
  ext k l
  simp [colMat, ofMat_apply, chi_e h, Matrix.mulVec_single]

/-- **Comparison maps are exactly the matrices.** -/
theorem intertwiner_iff (h : IsFrame J e) (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0)
    (I : E →ₗ[ℝ] (Fin d → ℂ)) :
    IsIntertwiner J I ↔ ∃ W, I = ofMat J e W := by
  refine ⟨fun hI => ⟨colMat e I, LinearMap.ext fun x => intertwiner_eq hspan hI x⟩, ?_⟩
  rintro ⟨W, rfl⟩
  exact ofMat_intertwiner h W

/-- The matrix determines the comparison map, and conversely. -/
theorem ofMat_injective (h : IsFrame J e) {W W' : Matrix (Fin d) (Fin d) ℂ}
    (hW : ofMat J e W = ofMat J e W') : W = W' := by
  rw [← colMat_ofMat h W, ← colMat_ofMat h W', hW]

/-- **No canonical comparison from the complex structures alone.** Two comparison maps whose
matrices are invertible differ by one complex matrix acting on the target. -/
theorem intertwiner_torsor (hspan : ∀ x, J (x - Phi J e (chiL J e x)) = 0)
    {I I' : E →ₗ[ℝ] (Fin d → ℂ)} (hI : IsIntertwiner J I) (hI' : IsIntertwiner J I')
    (hW : IsUnit (colMat e I)) :
    ∀ x, I' x = (colMat e I' * (colMat e I)⁻¹) *ᵥ I x := by
  intro x
  have hd : IsUnit (colMat e I).det := (Matrix.isUnit_iff_isUnit_det _).1 hW
  rw [intertwiner_eq hspan hI' x, intertwiner_eq hspan hI x, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]

/-! ### Orientation and conjugation -/

/-- For `-J` the frame coordinates are the complex conjugates. -/
theorem chiL_neg (x : E) : chiL (-J) e x = star (chiL J e x) := by
  funext k
  apply Complex.ext
  · rfl
  · simp [chiL_im, inner_neg_left]

theorem frame_neg (h : IsFrame J e) : IsFrame (-J) e where
  skew x := by simp [inner_neg_left, h.skew x]
  jj k := by simp [h.jj]
  orth := h.orth
  orthJ k l := by simp [inner_neg_right, h.orthJ]

/-- **Matter conjugation anticommutes with multiplication by `i`:** `C J_M = -J_M C`. -/
theorem star_I_smul (z : Fin d → ℂ) : star (Complex.I • z) = -(Complex.I • star z) := by
  funext k
  simp [Complex.conj_I]

/-- The conjugate of a comparison map for `J` is a comparison map for `-J`. -/
theorem conj_intertwiner {I : E →ₗ[ℝ] (Fin d → ℂ)} (hI : IsIntertwiner J I) :
    (∀ x, star (I ((-J) x)) = Complex.I • star (I x)) ∧ ∀ x, (-J) x = 0 → star (I x) = 0 := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [LinearMap.neg_apply, map_neg, hI.1, star_neg, star_I_smul, neg_neg]
  · rw [LinearMap.neg_apply, neg_eq_zero] at hx
    rw [hI.2 x hx, star_zero]

end General

/-! ## The spine: reversing the compared order conjugates every comparison -/

section Spine

open ToE.SpineJoin (E)
open ToE.NativeComplexOrientation (polarJ_inv)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- **Reversal.** With `J_nat` for `σ` and a frame for it, the frame coordinates for the reversed
order `σ⁻¹` are the complex conjugates of those for `σ`: reversing the arrow conjugates the
comparison, on both sides at once. -/
theorem reversed_comparison (σ : Equiv.Perm ι) {e : Fin d → E ι}
    (h : IsFrame (polarJ (skew_Tσ σ)) e) :
    IsFrame (polarJ (skew_Tσ σ⁻¹)) e ∧
      ∀ x, chiL (polarJ (skew_Tσ σ⁻¹)) e x = star (chiL (polarJ (skew_Tσ σ)) e x) := by
  rw [polarJ_inv]
  exact ⟨frame_neg h, chiL_neg⟩

end Spine

/-! ## `n = 4`: the native joint closure constraint fixes the comparison up to `U(2) × U(3)` -/

section N4

open ToE.SpineJoin (E)

/-- A comparison respects the split when every native direction with all row and column sums
zero goes into the colour block (coordinates `2, 3, 4`). -/
def RespectsSplit (I : E (Fin 4) →ₗ[ℝ] (Fin 5 → ℂ)) : Prop :=
  ∀ x, (∀ i, rowS x i = 0) → (∀ j, colS x j = 0) → I x 0 = 0 ∧ I x 1 = 0

theorem chiL4_intertwiner : IsIntertwiner J4 (chiL J4 e4) := chiL_intertwiner frame4

/-- **The split in matrix terms.** -/
theorem respects_iff {I : E (Fin 4) →ₗ[ℝ] (Fin 5 → ℂ)} (hI : IsIntertwiner J4 I) :
    RespectsSplit I ↔ ∀ l, l ≠ 0 → l ≠ 1 → colMat e4 I 0 l = 0 ∧ colMat e4 I 1 l = 0 := by
  constructor
  · intro hR l hl0 hl1
    exact hR (e4 l) (rows_e4 l hl0) (cols_e4 l hl1)
  · intro hW x hr hc
    have h0 := chi0_of_rows hr
    have h1 := chi1_of_cols hc
    rw [intertwiner_eq span4 hI x]
    refine ⟨mulVec_zero_of _ _ 0 fun l => ?_, mulVec_zero_of _ _ 1 fun l => ?_⟩ <;>
    · by_cases hl0 : l = 0
      · right; rw [hl0, h0]
      by_cases hl1 : l = 1
      · right; rw [hl1, h1]
      · left
        first
          | exact (hW l hl0 hl1).1
          | exact (hW l hl0 hl1).2

/-- **With a unitary matrix, the split is `U(2) × U(3)`.** -/
theorem respects_unitary {I : E (Fin 4) →ₗ[ℝ] (Fin 5 → ℂ)} (hI : IsIntertwiner J4 I)
    (hW : colMat e4 I ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    RespectsSplit I ↔ ∀ k l, (k = 0 ∨ k = 1) → l ≠ 0 → l ≠ 1 →
      colMat e4 I k l = 0 ∧ colMat e4 I l k = 0 := by
  rw [respects_iff hI]
  constructor
  · intro h k l hk hl0 hl1
    have hb := unitary_block hW {0, 1} (fun k hk l hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
      rcases hk with rfl | rfl
      · exact (h l hl.1 hl.2).1
      · exact (h l hl.1 hl.2).2)
    refine ⟨?_, hb k (by simpa using hk) l (by simp [hl0, hl1])⟩
    rcases hk with rfl | rfl
    · exact (h l hl0 hl1).1
    · exact (h l hl0 hl1).2
  · intro h l hl0 hl1
    exact ⟨(h 0 l (Or.inl rfl) hl0 hl1).1, (h 1 l (Or.inr rfl) hl0 hl1).1⟩

/-- **The native class of comparisons.** The split-respecting comparisons with unitary matrix
are exactly `W ∘ chiL J4 e4` with `W` unitary and block diagonal for `{0, 1} ⊔ {2, 3, 4}`. -/
theorem split_class (I : E (Fin 4) →ₗ[ℝ] (Fin 5 → ℂ)) :
    (IsIntertwiner J4 I ∧ colMat e4 I ∈ Matrix.unitaryGroup (Fin 5) ℂ ∧ RespectsSplit I) ↔
      ∃ W ∈ Matrix.unitaryGroup (Fin 5) ℂ,
        (∀ k l, (k = 0 ∨ k = 1) → l ≠ 0 → l ≠ 1 → W k l = 0 ∧ W l k = 0) ∧
          I = ofMat J4 e4 W := by
  constructor
  · rintro ⟨hI, hW, hR⟩
    refine ⟨colMat e4 I, hW, (respects_unitary hI hW).1 hR, ?_⟩
    exact LinearMap.ext fun x => intertwiner_eq span4 hI x
  · rintro ⟨W, hW, hb, rfl⟩
    have hI := ofMat_intertwiner frame4 W
    rw [colMat_ofMat frame4] at *
    exact ⟨hI, hW, (respects_unitary hI (by rwa [colMat_ofMat frame4])).2
      (by rwa [colMat_ofMat frame4])⟩

end N4

end ToE.NativeComparison
