import Mathlib
import SymmetryKernel

/-!
# SU(n) is root-closed, so SU(3) acts trivially on finite records (G05)

`SymmetryKernel` shows that a root-closed group (every element has an m-th root for every
m ≥ 1) acts trivially on a finite record and on its commutative observables. `SU2RootClosed`
proved SU(2) root-closed and left SU(3) open, for want of a spectral theorem for unitary
matrices. This file closes it for every `n`, SU(3) included, without diagonalising.

For `U ∈ SU(n)` and `m ≥ 1`:
* Mathlib's continuous functional calculus for normal elements of the C*-algebra of matrices
  gives `V₀ = cfc r U`, with `r z = exp (log z / m)`. Since `U` is unitary, its spectrum lies on
  the unit circle and is finite, so `r` is continuous there. `V₀` is unitary, and `V₀ ^ m = U`.
* `det V₀ = ω` with `ω ^ m = 1` but possibly `ω ≠ 1`. Take a unit eigenvector `v` of `V₀` and the
  rank-one projection `Q` onto it. `W = 1 + (ω⁻¹ − 1) Q` is unitary, commutes with `V₀`, has
  `W ^ m = 1`, and has `det W = ω⁻¹` by the matrix determinant lemma.
* So `V = V₀ W ∈ SU(n)` and `V ^ m = U`.

Results:
* `sun_rootClosed`: SU(n) is root-closed for every nonempty finite index type.
* `su3_rootClosed`, `su3_action_trivial`, `su3_commObs_trivial`: every action of SU(3) on a finite
  set is trivial, and so is every action by automorphisms on the commutative observables of a
  finite record.

Classification for G05: impossibility result, extending `SymmetryKernel` from U(1) and SU(2) to
SU(n). An SU(3) that acts at all acts on superpositions, noncommuting observables or a limit of
records, never on the records themselves.
-/

open scoped Matrix.Norms.L2Operator ComplexOrder

namespace ToE.SUNRootClosed

open Matrix Complex

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `m`-th root used on the spectrum. -/
noncomputable def root (m : ℕ) (z : ℂ) : ℂ := Complex.exp (Complex.log z / m)

theorem root_pow {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ≠ 0) : root m z ^ m = z := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [root, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hm', Complex.exp_log hz]

theorem root_unit (m : ℕ) {z : ℂ} (hz : star z * z = 1) : star (root m z) * root m z = 1 := by
  have hn : ‖z‖ = 1 := by
    have h1 : (Complex.normSq z : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]; exact hz
    have h2 : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast h1
    nlinarith [norm_nonneg z]
  have hre : (Complex.log z / m).re = 0 := by
    rw [Complex.div_natCast_re, Complex.log_re, hn, Real.log_one, zero_div]
  rw [show star (root m z) = (starRingEnd ℂ) (root m z) from rfl,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, root, Complex.norm_exp, hre,
    Real.exp_zero]
  simp

/-- The rank-one projection onto `v`, scaled by `(star v ⬝ᵥ v)⁻¹`. -/
noncomputable def proj (v : n → ℂ) : Matrix n n ℂ := (star v ⬝ᵥ v)⁻¹ • vecMulVec v (star v)

theorem proj_mul_self {v : n → ℂ} (hv : v ≠ 0) : proj v * proj v = proj v := by
  have hs : star v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_star_self_eq_zero.1 h)
  ext i j
  simp only [proj, Matrix.smul_apply, Matrix.mul_apply, vecMulVec_apply, smul_eq_mul]
  have : ∑ k, (star v ⬝ᵥ v)⁻¹ * (v i * star v k) * ((star v ⬝ᵥ v)⁻¹ * (v k * star v j)) =
      (star v ⬝ᵥ v)⁻¹ * (star v ⬝ᵥ v)⁻¹ * ((star v ⬝ᵥ v) * (v i * star v j)) := by
    rw [dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]
  field_simp

theorem proj_star (v : n → ℂ) : star (proj v) = proj v := by
  have hr : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := by
    unfold dotProduct
    rw [star_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [star_mul', Pi.star_apply, star_star, mul_comm]
  ext i j
  simp only [proj, Matrix.star_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, star_mul',
    star_inv₀, hr, Pi.star_apply, star_star]
  ring

/-- `(1 + a Q) (1 + b Q) = 1 + (a + b + a b) Q` for an idempotent `Q`. -/
theorem one_add_smul_mul {Q : Matrix n n ℂ} (hQ : Q * Q = Q) (a b : ℂ) :
    (1 + a • Q) * (1 + b • Q) = 1 + (a + b + a * b) • Q := by
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, hQ, add_smul, add_smul]
  abel

theorem one_add_smul_pow {Q : Matrix n n ℂ} (hQ : Q * Q = Q) (a : ℂ) (k : ℕ) :
    (1 + a • Q) ^ k = 1 + ((1 + a) ^ k - 1) • Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, one_add_smul_mul hQ]
    congr 2
    ring

omit [DecidableEq n] in
theorem mul_vecMulVec (M : Matrix n n ℂ) (v w : n → ℂ) :
    M * vecMulVec v w = vecMulVec (M *ᵥ v) w := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

omit [DecidableEq n] in
theorem vecMulVec_mul (M : Matrix n n ℂ) (v w : n → ℂ) :
    vecMulVec v w * M = vecMulVec v (w ᵥ* M) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Finset.mul_sum, mul_assoc]

/-- **SU(n) is root-closed.** -/
theorem sun_rootClosed [Nonempty n] :
    ToE.SymmetryKernel.RootClosed (specialUnitaryGroup n ℂ) := by
  intro m hm g
  obtain ⟨U, hU⟩ := g
  obtain ⟨hUu, hUd⟩ := mem_specialUnitaryGroup_iff.1 hU
  have hUu' : U ∈ unitary (Matrix n n ℂ) := hUu
  have : IsStarNormal U := isStarNormal_of_mem_unitary hUu'
  have hspec := spectrum_subset_unitary_of_mem_unitary hUu'
  have hcont : ContinuousOn (root m) (spectrum ℂ U) := (Matrix.finite_spectrum U).continuousOn _
  set V₀ := cfc (root m) U with hV₀
  -- `V₀` is unitary and an `m`-th root of `U`.
  have hV₀u : V₀ ∈ unitary (Matrix n n ℂ) := by
    rw [hV₀, cfc_unitary_iff (root m) U]
    intro x hx
    exact root_unit m (Unitary.star_mul_self_of_mem (hspec hx))
  have hV₀m : V₀ ^ m = U := by
    rw [hV₀, ← cfc_pow (root m) m U]
    conv_rhs => rw [← cfc_id' ℂ U]
    refine cfc_congr fun x hx => root_pow hm ?_
    intro h0
    have := Unitary.star_mul_self_of_mem (hspec hx)
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  set ω := V₀.det with hω
  have hωm : ω ^ m = 1 := by rw [hω, ← det_pow, hV₀m, hUd]
  have hωu : star ω * ω = 1 :=
    Unitary.star_mul_self_of_mem (det_of_mem_unitary (show V₀ ∈ unitaryGroup n ℂ from hV₀u))
  have hω0 : ω ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hωu; exact zero_ne_one hωu
  -- A unit eigenvector of `V₀`, and the eigenvalue's modulus.
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' V₀)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hVv : V₀ *ᵥ v = μ • v := by rw [← Matrix.toLin'_apply]; exact hv.apply_eq_smul
  have hμspec : μ ∈ spectrum ℂ V₀ := by
    rw [← AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)) V₀]
    exact Module.End.hasEigenvalue_iff_mem_spectrum.1 hμ
  have hμu : star μ * μ = 1 :=
    Unitary.star_mul_self_of_mem (spectrum_subset_unitary_of_mem_unitary hV₀u hμspec)
  have hμ0 : μ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hμu; exact zero_ne_one hμu
  -- `star v` is a left eigenvector: `star v ᵥ* V₀ = μ • star v`.
  have hVstar : star V₀ * V₀ = 1 := Unitary.star_mul_self_of_mem hV₀u
  have hVhv : V₀ᴴ *ᵥ v = μ⁻¹ • v := by
    have h1 : V₀ᴴ *ᵥ (V₀ *ᵥ v) = v := by
      rw [mulVec_mulVec, ← Matrix.star_eq_conjTranspose, hVstar, one_mulVec]
    rw [hVv, mulVec_smul] at h1
    calc V₀ᴴ *ᵥ v = μ⁻¹ • (μ • V₀ᴴ *ᵥ v) := by rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul]
      _ = μ⁻¹ • v := by rw [h1]
  have hleft : star v ᵥ* V₀ = μ • star v := by
    have h2 := Matrix.star_mulVec V₀ᴴ v
    rw [conjTranspose_conjTranspose, hVhv, star_smul] at h2
    rw [← h2]
    congr 1
    have : star μ = μ⁻¹ := eq_inv_of_mul_eq_one_left hμu
    rw [star_inv₀, this, inv_inv]
  -- The correction `W`.
  set Q := proj v with hQ
  have hQQ : Q * Q = Q := proj_mul_self hv0
  have hQs : star Q = Q := proj_star v
  have hcomm : Commute V₀ Q := by
    show V₀ * Q = Q * V₀
    rw [hQ, proj, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, hVv, hleft]
    ext i j
    simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    ring
  set a : ℂ := ω⁻¹ - 1 with ha
  set W : Matrix n n ℂ := 1 + a • Q with hW
  have hWm : W ^ m = 1 := by
    rw [hW, one_add_smul_pow hQQ, ha, add_sub_cancel, inv_pow, hωm, inv_one, sub_self, zero_smul,
      add_zero]
  have hWu : W ∈ unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff, hW, star_add, star_one, star_smul, hQs, one_add_smul_mul hQQ]
    have : a + star a + a * star a = 0 := by
      have h1 : (1 + a) * (1 + star a) = 1 := by
        rw [ha, star_sub, star_one, star_inv₀, add_sub_cancel, add_sub_cancel, ← mul_inv,
          mul_comm, hωu, inv_one]
      linear_combination h1
    rw [this, zero_smul, add_zero]
  have hWd : W.det = ω⁻¹ := by
    have hs : star v ⬝ᵥ v ≠ 0 := fun h => hv0 (dotProduct_star_self_eq_zero.1 h)
    have : W = 1 + replicateCol Unit ((a * (star v ⬝ᵥ v)⁻¹) • v) * replicateRow Unit (star v) := by
      rw [hW, hQ, proj, smul_smul, ← vecMulVec_eq, ← smul_vecMulVec]
    rw [this, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul,
      mul_assoc, inv_mul_cancel₀ hs, mul_one, ha]
    ring
  -- The root.
  refine ⟨⟨V₀ * W, ?_⟩, ?_⟩
  · rw [mem_specialUnitaryGroup_iff]
    refine ⟨Submonoid.mul_mem _ hV₀u hWu, ?_⟩
    rw [det_mul, hWd, ← hω, mul_inv_cancel₀ hω0]
  · apply Subtype.ext
    have hVW : Commute V₀ W := by
      rw [hW]
      exact (Commute.one_right V₀).add_right (hcomm.smul_right a)
    rw [SubmonoidClass.coe_pow, hVW.mul_pow, hV₀m, hWm, mul_one]

/-- **SU(3) is root-closed.** -/
theorem su3_rootClosed : ToE.SymmetryKernel.RootClosed (specialUnitaryGroup (Fin 3) ℂ) :=
  sun_rootClosed

/-- **Every action of SU(3) on a finite set is trivial.** -/
theorem su3_action_trivial {α : Type*} [MulAction (specialUnitaryGroup (Fin 3) ℂ) α] [Finite α]
    (g : specialUnitaryGroup (Fin 3) ℂ) (x : α) : g • x = x :=
  ToE.SymmetryKernel.action_trivial su3_rootClosed g x

/-- **Every action of SU(3) by automorphisms on the commutative observables of a finite record is
trivial.** -/
theorem su3_commObs_trivial (K : Type*) [Field K] (k : ℕ)
    (φ : specialUnitaryGroup (Fin 3) ℂ →* ((Fin k → K) ≃ₐ[K] (Fin k → K)))
    (g : specialUnitaryGroup (Fin 3) ℂ) : φ g = 1 :=
  ToE.SymmetryKernel.commObs_action_trivial K k su3_rootClosed φ g

end ToE.SUNRootClosed
