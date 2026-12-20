import A2SourceGauge

/-!
# P17-2: the Step 8 Grassmann metric on the A2-amended source

`A2SourceGauge` bound the Step 8 source-Gauge relation to the realified A2-amended source and
proved tensor identities for the Frobenius pairing; its review (d746417c) noted that the
Frobenius pairing is not the Step 8 metric. This file uses the Step 8 metric itself.

**Source.** `realGrassmannMetricInner` and the lemmas `trace_orthogonal_shared_invariant`,
`nonsing_inv_orthogonal_conjugation`, `input_inverse_gram_covariant`,
`output_inverse_gram_covariant`, `realGrassmannMetricInner_native_action_invariant` are copied
verbatim (namespace adapted) from the native `GM.P17Step8RealGrassmannMetric`
(`Step8RealGrassmannMetric.lean`, sha256
`6a6889935f99a905c3d083b544402460c35678cea88b4b7faff8911886cb24d2`), the real Grassmann graph
metric written for the realified corrected Step 8 source:
`g_R(H, K) = trace ((1 + RᵀR)⁻¹ Hᵀ (1 + RRᵀ)⁻¹ K)`.
The admitted complex `G82` (`Step8RestatedContractDraft.lean`) uses the complex analogue on the
complex-linear evaluator; on the realified source this real metric is the one the native tree
supplies. Scale: for purely complex-linear `R = rlin P`, `H = rlin A`, `K = rlin B` this real metric
equals `2 Re tr((1 + PᴴP)⁻¹ Aᴴ (1 + PPᴴ)⁻¹ B)`; the prefactor of the admitted complex metric is
not checked here, and with a nonzero antilinear Higgs part no pure `rlin` comparison applies, so
no numerical rescaling of the old `G82` is claimed. A common constant factor cancels from the
tensor law.

**Results.**
* `gram_units`: `1 + RᵀR` and `1 + RRᵀ` are invertible for every real `R`, so the metric needs no
  invertibility hypothesis on the source.
* `rlin_Grow_orthogonal'`, `rlin_Gcol_orthogonal'`: the lifted actions are orthogonal on both sides.
* `grassmann_invariant`: for every admitted move and every source point, the Step 8 metric at the
  moved source on transported tangents equals the metric at the source:
  `g_{S(move ρ s)}(V H Wᵀ, V K Wᵀ) = g_{S(s)}(H, K)`.
* `grassmann_tensor_law`: if the tangents at the moved point are
  `T' i = ∑ j, O i j • (V * T j * Wᵀ)`, then the Step 8 Gram matrices satisfy
  `G'(moved) = O * G(s) * Oᵀ`, the restated Step 8 tensor law, now in the Step 8 metric.

* `primitive_add`, `source_shift`: the primitive, and so the A2 source, is exactly affine along
  every link direction `W`, `S(links + tW) = S(links) + t * linkTangent s W`; link tangents are
  exact derivatives, with no limit to take, and real-linear in the direction (`linkTangent_sum`).
* `linkTangent_transport`: under a unitary move the tangent along `W` at `s` goes to the tangent
  along `ρ W ρᴴ` at the moved point.
* `link_tensor_law` (fixed directions, pullback convention): if the move normalises fixed link
  directions with a real mixing, `ρ Wd i ρᴴ = ∑ j, O i j • Wd j`, then `G(s) = O * G(moved) * Oᵀ`
  for the Step 8 Gram matrices of the exact link tangents.
* `link_tensor_law'` (point-dependent directions): the same with directions `Wd` at `s` and `Wd'` at
  the moved point, `ρ Wd i ρᴴ = ∑ j, O i j • Wd' j`; `generator_normalises` derives that hypothesis
  for generator-times-link directions `X i * L e` from `ρ X i ρᴴ = ∑ j, O i j • X j`.
* `nativeDir`, `native_path_is_shift`, `native_dir_normalises`: the native gauge coordinate path
  (`affineLinkPath` along `κ h • X h (L e + 1)`, the shape of `sameApplicationGaugeTangent`) is a
  `shift`, and its directions map to those at the moved links with the real mixing
  `κ a O a b / κ b` whenever `ρ X a ρᴴ = ∑ b, O a b • X b`.
* `geomTangent`, `geomTangent_transport`: geometry tangents `rlin (nativePrimitive M' root c' links)`
  (the primitive is real-linear in `(M, c)` at fixed links) are transported to themselves.
* `assembled_tensor_law`: the pullback tensor law for any finite tangent family, so the 82 = 10
  geometry + 72 link tangents assemble with one block mixing.

Numerical evidence (not formalised; `WORK/p17-2-source-binding-20261220/adjoint_stability_check.py`,
native generators parsed from `R2NativeGaugeCoordinateFamily.lean`, sha256 ba99d560): for 50 random
colour × charge `X`, `L X` lies in the real span of the twelve native generators (residual 1e-14)
and `exp (L X)` keeps that span stable with real coefficients (residual 9e-15); a random unitary
fails (10.6).

**Scope.** Premises: D1 for A2 (A2 not admitted); the wedge reading of the fifteen states. Open:
binding the native coordinate path velocities (`tangentAdm`, `generatedMatterLie`) to these
directions, and proving `ρ X i ρᴴ ∈ spanℝ X` for the intended moves (the 9 December gap (i),
adjoint stability of the represented real Lie algebra; the exponential is one route, not a
requirement; supplied by `AdjointStability`, its native instance pending formalisation of the
generator identities), the varying PCW-section derivative for the geometry tangents (the
transport is proved for any `M'`, `c'`), and instantiating the complete transport `hT` of
`assembled_tensor_law` for the 82 native coordinates; the induced metric scale also remains. Independent review 20 Dec (Codex, review.json sha256 3ba8cbd7):
SURVIVES WITH CORRECTION; corrections applied. No status changes.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace ToE.A2GrassmannBinding

/-! ## Verbatim native definitions -/

variable {I J : Type*}
variable [Fintype I] [DecidableEq I]
variable [Fintype J] [DecidableEq J]

def realGrassmannMetricInner
    (R H K : Matrix J I ℝ) : ℝ :=
  Matrix.trace
    ((1 + R.transpose * R)⁻¹ * H.transpose *
      (1 + R * R.transpose)⁻¹ * K)

theorem trace_orthogonal_shared_invariant
    (A : Matrix I I ℝ) (B : Matrix J J ℝ)
    (H K : Matrix J I ℝ) (U : Matrix I I ℝ) (V : Matrix J J ℝ)
    (hu : U.transpose * U = 1)
    (hv : V.transpose * V = 1) :
    Matrix.trace
        ((U * A * U.transpose) *
          (V * H * U.transpose).transpose *
          (V * B * V.transpose) *
          (V * K * U.transpose)) =
      Matrix.trace (A * H.transpose * B * K) := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.transpose U, hu, Matrix.one_mul]
  rw [← Matrix.mul_assoc V.transpose V, hv, Matrix.one_mul]
  rw [← Matrix.mul_assoc V.transpose V, hv, Matrix.one_mul]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  rw [hu, Matrix.one_mul]

theorem nonsing_inv_orthogonal_conjugation
    (A U : Matrix I I ℝ)
    (hu_left : U.transpose * U = 1)
    (hu_right : U * U.transpose = 1)
    (hA : IsUnit A.det) :
    (U * A * U.transpose)⁻¹ = U * A⁻¹ * U.transpose := by
  apply Matrix.inv_eq_right_inv
  calc
    (U * A * U.transpose) * (U * A⁻¹ * U.transpose) =
        U * (A * A⁻¹) * U.transpose := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U.transpose U, hu_left, Matrix.one_mul]
    _ = U * U.transpose := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
    _ = 1 := hu_right

theorem input_inverse_gram_covariant
    (R R' : Matrix J I ℝ) (U : Matrix I I ℝ) (V : Matrix J J ℝ)
    (hR : R' = V * R * U.transpose)
    (hu_left : U.transpose * U = 1)
    (hu_right : U * U.transpose = 1)
    (hv_left : V.transpose * V = 1)
    (hGram : IsUnit (1 + R.transpose * R).det) :
    (1 + R'.transpose * R')⁻¹ =
      U * (1 + R.transpose * R)⁻¹ * U.transpose := by
  have hconj :
      1 + R'.transpose * R' =
        U * (1 + R.transpose * R) * U.transpose := by
    rw [hR]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.transpose V, hv_left, Matrix.one_mul]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, hu_right]
    simp only [Matrix.mul_assoc]
  rw [hconj]
  exact nonsing_inv_orthogonal_conjugation
    (1 + R.transpose * R) U hu_left hu_right hGram

theorem output_inverse_gram_covariant
    (R R' : Matrix J I ℝ) (U : Matrix I I ℝ) (V : Matrix J J ℝ)
    (hR : R' = V * R * U.transpose)
    (hu_left : U.transpose * U = 1)
    (hv_left : V.transpose * V = 1)
    (hv_right : V * V.transpose = 1)
    (hGram : IsUnit (1 + R * R.transpose).det) :
    (1 + R' * R'.transpose)⁻¹ =
      V * (1 + R * R.transpose)⁻¹ * V.transpose := by
  have hconj :
      1 + R' * R'.transpose =
        V * (1 + R * R.transpose) * V.transpose := by
    rw [hR]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.transpose U, hu_left, Matrix.one_mul]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, hv_right]
    simp only [Matrix.mul_assoc]
  rw [hconj]
  exact nonsing_inv_orthogonal_conjugation
    (1 + R * R.transpose) V hv_left hv_right hGram

theorem realGrassmannMetricInner_native_action_invariant
    (R R' H H' K K' : Matrix J I ℝ)
    (U : Matrix I I ℝ) (V : Matrix J J ℝ)
    (hu_left : U.transpose * U = 1)
    (hu_right : U * U.transpose = 1)
    (hv_left : V.transpose * V = 1)
    (hv_right : V * V.transpose = 1)
    (hR : R' = V * R * U.transpose)
    (hH : H' = V * H * U.transpose)
    (hK : K' = V * K * U.transpose)
    (inputGramUnit : IsUnit (1 + R.transpose * R).det)
    (outputGramUnit : IsUnit (1 + R * R.transpose).det) :
    realGrassmannMetricInner R' H' K' =
      realGrassmannMetricInner R H K := by
  unfold realGrassmannMetricInner
  rw [input_inverse_gram_covariant R R' U V hR hu_left hu_right hv_left inputGramUnit]
  rw [output_inverse_gram_covariant R R' U V hR hu_left hv_left hv_right outputGramUnit]
  rw [hH, hK]
  exact trace_orthogonal_shared_invariant
    (1 + R.transpose * R)⁻¹
    (1 + R * R.transpose)⁻¹ H K U V hu_left hv_left

/-! ## The metric needs no invertibility hypothesis -/

theorem one_add_gram_unit {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (R : Matrix n m ℝ) : IsUnit (1 + Rᵀ * R).det := by
  have hpsd : (Rᵀ * R).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self R
  exact isUnit_iff_ne_zero.mpr (((Matrix.PosDef.one).add_posSemidef hpsd).det_pos).ne'

theorem gram_units (R : Matrix J I ℝ) :
    IsUnit (1 + Rᵀ * R).det ∧ IsUnit (1 + R * Rᵀ).det := by
  refine ⟨one_add_gram_unit R, ?_⟩
  simpa using one_add_gram_unit Rᵀ

/-! ## Bilinearity -/

theorem metric_sum_left {n : ℕ} (R : Matrix J I ℝ) (a : Fin n → ℝ) (T : Fin n → Matrix J I ℝ)
    (K : Matrix J I ℝ) :
    realGrassmannMetricInner R (∑ j, a j • T j) K = ∑ j, a j * realGrassmannMetricInner R (T j) K := by
  unfold realGrassmannMetricInner
  rw [Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

theorem metric_sum_right {n : ℕ} (R : Matrix J I ℝ) (a : Fin n → ℝ) (H : Matrix J I ℝ)
    (T : Fin n → Matrix J I ℝ) :
    realGrassmannMetricInner R H (∑ j, a j • T j) = ∑ j, a j * realGrassmannMetricInner R H (T j) := by
  unfold realGrassmannMetricInner
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-! ## The A2 source -/

open ToE.A2SourceGauge ToE.NativeShape ToE.A2RealSource ToE.AmendedCovariance ToE.A2Assembly

variable (fam : Fin 4 → Family)

theorem rlin_Grow_orthogonal' {ρ : M15} (hu : ρᴴ * ρ = 1) :
    rlin (Grow ρ) * (rlin (Grow ρ))ᵀ = 1 := by
  rw [← rlin_conjTranspose, ← rlin_mul, ← Grow_conjTranspose, ← Grow_mul,
    mul_eq_one_comm.mp hu, Grow_one, rlin_one]

theorem rlin_Gcol_orthogonal' {ρ : M15} (hu : ρᴴ * ρ = 1) :
    rlin (Gcol ρ) * (rlin (Gcol ρ))ᵀ = 1 := by
  rw [← rlin_conjTranspose, ← rlin_mul, ← Gcol_conjTranspose, ← Gcol_mul,
    mul_eq_one_comm.mp hu, Gcol_one, rlin_one]

/-- **The Step 8 metric is invariant under admitted moves on the A2 source.** -/
theorem grassmann_invariant {ρ : M15} (hρ : Admitted fam ρ) (s : SourcePoint) (H K : RealFull) :
    realGrassmannMetricInner (source fam (move ρ s))
        (rlin (Grow ρ) * H * (rlin (Gcol ρ))ᵀ) (rlin (Grow ρ) * K * (rlin (Gcol ρ))ᵀ) =
      realGrassmannMetricInner (source fam s) H K :=
  realGrassmannMetricInner_native_action_invariant _ _ _ _ _ _ _ _
    (rlin_Gcol_orthogonal hρ.1) (rlin_Gcol_orthogonal' hρ.1)
    (rlin_Grow_orthogonal hρ.1) (rlin_Grow_orthogonal' hρ.1)
    (source_covariant fam hρ s) rfl rfl (gram_units _).1 (gram_units _).2

/-- The Step 8 Gram matrix of a tangent family at a source point. -/
def stepGram {n : ℕ} (s : SourcePoint) (T : Fin n → RealFull) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => realGrassmannMetricInner (source fam s) (T i) (T j)

/-- **The restated Step 8 tensor law on the A2 source, in the Step 8 metric.** -/
theorem grassmann_tensor_law {n : ℕ} {ρ : M15} (hρ : Admitted fam ρ) (s : SourcePoint)
    (T T' : Fin n → RealFull) (O : Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ i, T' i = ∑ j, O i j • (rlin (Grow ρ) * T j * (rlin (Gcol ρ))ᵀ)) :
    stepGram fam (move ρ s) T' = O * stepGram fam s T * Oᵀ := by
  ext i k
  show realGrassmannMetricInner (source fam (move ρ s)) (T' i) (T' k) = _
  rw [hT i, hT k, metric_sum_left]
  simp only [metric_sum_right, grassmann_invariant fam hρ s, Matrix.mul_apply,
    Matrix.transpose_apply, stepGram, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## Link tangents are exact -/

/-- The link part of the primitive: the primitive with the PCW matrix set to zero. -/
def linkPrim (root : Fin 5) (c : Fin 4 → Fin 4 → ℝ) (W : Cotree) : Full :=
  nativePrimitive 0 root c W

/-- The Step 8 tangent of the source along a link direction `W`. -/
def linkTangent (s : SourcePoint) (W : Cotree) : RealFull := rlin (linkPrim s.root s.c W)

theorem fullJ_zero : fullJ 0 = 0 := by
  ext i j; simp [fullJ, tensorJ]

theorem tree_add (links W : Cotree) (t : ℝ) (r q : Fin 5) :
    treeGaugeDifferences (fun k => links k + (t : ℂ) • W k) r q =
      treeGaugeDifferences links r q + (t : ℂ) • treeGaugeDifferences W r q := by
  fin_cases r <;> fin_cases q <;>
    simp [treeGaugeDifferences, Matrix.conjTranspose_add, Matrix.conjTranspose_smul]

theorem padded_add (A B : Matrix (Fin 15) (Fin 15) ℂ) (t : ℂ) :
    padded (A + t • B) = padded A + t • padded B := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
  · show (0 : ℂ) = 0 + t * 0
    simp
  · show (A + t • B) k j = A k j + t • B k j
    simp

theorem flatCoefficient_add (mu : Fin 4) (A B : Matrix (Fin 15) (Fin 15) ℂ) (t : ℂ) :
    flatCoefficient mu (A + t • B) = flatCoefficient mu A + t • flatCoefficient mu B := by
  ext i j
  simp only [flatCoefficient, coefficient, padded_add, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

theorem familyLift_add (A B : Matrix (Fin 64) (Fin 60) ℂ) (t : ℂ) :
    familyLift (A + t • B) = familyLift A + t • familyLift B := by
  ext i j
  simp only [familyLift, threeFamilies, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **The primitive is exactly affine along every link direction.** -/
theorem primitive_add (M : Matrix (Fin 12) (Fin 12) ℂ) (root : Fin 5) (c : Fin 4 → Fin 4 → ℝ)
    (links W : Cotree) (t : ℝ) :
    nativePrimitive M root c (fun k => links k + (t : ℂ) • W k) =
      nativePrimitive M root c links + (t : ℂ) • linkPrim root c W := by
  simp only [linkPrim, nativePrimitive, fullJ_zero, zero_add, tree_add, flatCoefficient_add,
    familyLift_add, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  rw [add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun mu _ => ?_
  rw [smul_comm]

theorem rlin_add {m n : Type*} (A B : Matrix m n ℂ) : rlin (A + B) = rlin A + rlin B := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [rlin] <;> ring

theorem rlin_real_smul {m n : Type*} (t : ℝ) (A : Matrix m n ℂ) :
    rlin ((t : ℂ) • A) = t • rlin A := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [rlin]

/-- Moving the links along `W` by `t`. -/
def shift (s : SourcePoint) (W : Cotree) (t : ℝ) : SourcePoint :=
  { s with links := fun k => s.links k + (t : ℂ) • W k }

/-- **The A2 source is exactly affine along every link direction, with slope `linkTangent`.**
So `linkTangent s W` is the derivative of the source along `W`, with no limit to take. -/
theorem source_shift (s : SourcePoint) (W : Cotree) (t : ℝ) :
    source fam (shift s W t) = source fam s + t • linkTangent s W := by
  show amendedRealSource fam (nativePrimitive s.M s.root s.c (fun k => s.links k + (t : ℂ) • W k))
      s.r = amendedRealSource fam (nativePrimitive s.M s.root s.c s.links) s.r +
        t • rlin (linkPrim s.root s.c W)
  rw [primitive_add]
  unfold amendedRealSource
  rw [ToE.AmendedCovariance.host_realifyLinear_eq, ToE.AmendedCovariance.host_realifyLinear_eq,
    rlin_add, rlin_real_smul]
  abel

theorem linkPrim_zero_add (root : Fin 5) (c : Fin 4 → Fin 4 → ℝ) (A B : Cotree) (t : ℝ) :
    linkPrim root c (fun k => A k + (t : ℂ) • B k) = linkPrim root c A + (t : ℂ) • linkPrim root c B := by
  rw [linkPrim, primitive_add]; rfl

theorem linkPrim_zero (root : Fin 5) (c : Fin 4 → Fin 4 → ℝ) : linkPrim root c 0 = 0 := by
  have h := linkPrim_zero_add root c 0 0 1
  simp only [Pi.zero_apply, add_zero, smul_zero] at h
  have h' : linkPrim root c (fun _ => 0) = linkPrim root c 0 := rfl
  rw [h'] at h
  simp only [Complex.ofReal_one, one_smul] at h
  simpa using (congrArg (· - linkPrim root c 0) h).symm

/-- Link tangents are real-linear in the direction. -/
theorem linkTangent_sum {n : ℕ} (s : SourcePoint) (a : Fin n → ℝ) (W : Fin n → Cotree) :
    linkTangent s (fun k => ∑ j, (a j : ℂ) • W j k) = ∑ j, a j • linkTangent s (W j) := by
  unfold linkTangent
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [show (fun _ : Fin 6 => (0 : LinkDifference)) = 0 from rfl, linkPrim_zero]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [rlin]
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    have h := linkPrim_zero_add s.root s.c (fun k => ∑ j : Fin n, (a j.succ : ℂ) • W j.succ k)
      (W 0) (a 0)
    rw [show (fun k => (a 0 : ℂ) • W 0 k + ∑ j : Fin n, (a j.succ : ℂ) • W j.succ k) =
        (fun k => (∑ j : Fin n, (a j.succ : ℂ) • W j.succ k) + (a 0 : ℂ) • W 0 k) by
          funext k; rw [add_comm]]
    rw [h, rlin_add, rlin_real_smul, ih (fun j => a j.succ) (fun j => W j.succ), add_comm]

/-- **Transport of link tangents.** Under a unitary move, the tangent along `W` at `s` goes to the
tangent along `ρ W ρᴴ` at the moved point. -/
theorem linkTangent_transport {ρ : M15} (hu : ρᴴ * ρ = 1) (s : SourcePoint) (W : Cotree) :
    rlin (Grow ρ) * linkTangent s W * (rlin (Gcol ρ))ᵀ =
      linkTangent (move ρ s) (fun k => ρ * W k * ρᴴ) := by
  have h := primitive_cov hu { s with M := 0, links := W }
  simp only [linkTangent, linkPrim, move]
  rw [← rlin_cov, h]
  rfl

/-- **The restated Step 8 tensor law for link-coordinate tangents, in the Step 8 metric.**
Let `Wd` be link coordinate directions and suppose the admitted move normalises them with a real
mixing, `ρ Wd i ρᴴ = ∑ j, O i j • Wd j`. Then the Step 8 Gram matrices of the exact link tangents
satisfy `G(s) = O * G(moved) * Oᵀ`. -/
theorem link_tensor_law {n : ℕ} {ρ : M15} (hρ : Admitted fam ρ) (s : SourcePoint)
    (Wd : Fin n → Cotree) (O : Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ i, (fun k => ρ * Wd i k * ρᴴ) = fun k => ∑ j, (O i j : ℂ) • Wd j k) :
    stepGram fam s (fun i => linkTangent s (Wd i)) =
      O * stepGram fam (move ρ s) (fun i => linkTangent (move ρ s) (Wd i)) * Oᵀ := by
  have hT : ∀ i, rlin (Grow ρ) * linkTangent s (Wd i) * (rlin (Gcol ρ))ᵀ =
      ∑ j, O i j • linkTangent (move ρ s) (Wd j) := by
    intro i
    rw [linkTangent_transport hρ.1, hN i, linkTangent_sum]
  ext i k
  show realGrassmannMetricInner (source fam s) (linkTangent s (Wd i)) (linkTangent s (Wd k)) = _
  rw [← grassmann_invariant fam hρ s, hT i, hT k, metric_sum_left]
  simp only [metric_sum_right, Matrix.mul_apply, Matrix.transpose_apply, stepGram,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Point-dependent link coordinates.** The native gauge coordinate paths have directions that
depend on the current links (a generator times the link). If the directions `Wd` at `s` and `Wd'`
at the moved point satisfy `ρ Wd i ρᴴ = ∑ j, O i j • Wd' j` with real `O`, the Step 8 Gram
matrices of the exact link tangents satisfy `G(s) = O * G(moved) * Oᵀ`. -/
theorem link_tensor_law' {n : ℕ} {ρ : M15} (hρ : Admitted fam ρ) (s : SourcePoint)
    (Wd Wd' : Fin n → Cotree) (O : Matrix (Fin n) (Fin n) ℝ)
    (hN : ∀ i, (fun k => ρ * Wd i k * ρᴴ) = fun k => ∑ j, (O i j : ℂ) • Wd' j k) :
    stepGram fam s (fun i => linkTangent s (Wd i)) =
      O * stepGram fam (move ρ s) (fun i => linkTangent (move ρ s) (Wd' i)) * Oᵀ := by
  have hT : ∀ i, rlin (Grow ρ) * linkTangent s (Wd i) * (rlin (Gcol ρ))ᵀ =
      ∑ j, O i j • linkTangent (move ρ s) (Wd' j) := by
    intro i
    rw [linkTangent_transport hρ.1, hN i, linkTangent_sum]
  ext i k
  show realGrassmannMetricInner (source fam s) (linkTangent s (Wd i)) (linkTangent s (Wd k)) = _
  rw [← grassmann_invariant fam hρ s, hT i, hT k, metric_sum_left]
  simp only [metric_sum_right, Matrix.mul_apply, Matrix.transpose_apply, stepGram,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Real normalisation reduces to the generators.** For generator-times-link directions on one
edge `e`, `Wd i = update 0 e (X i * L e)`, if `ρ X i ρᴴ = ∑ j, O i j • X j` (real `O`, the 9 December
`RealNormalises` in the forward convention), the hypothesis of `link_tensor_law'` holds with
`Wd' j = update 0 e (X j * (ρ L e ρᴴ))`, the same directions at the moved links. -/
theorem generator_normalises {n : ℕ} {ρ : M15} (hu : ρᴴ * ρ = 1) (L : Cotree) (e : Fin 6)
    (X : Fin n → M15) (O : Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ i, ρ * X i * ρᴴ = ∑ j, (O i j : ℂ) • X j) (i : Fin n) :
    (fun k => ρ * Function.update (0 : Cotree) e (X i * L e) k * ρᴴ) =
      fun k => ∑ j, (O i j : ℂ) •
        Function.update (0 : Cotree) e (X j * (ρ * L e * ρᴴ)) k := by
  funext k
  by_cases hk : k = e
  · subst hk
    simp only [Function.update_self]
    rw [show ρ * (X i * L k) * ρᴴ = (ρ * X i * ρᴴ) * (ρ * L k * ρᴴ) by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc ρᴴ ρ, hu, Matrix.one_mul], hX i,
      Finset.sum_mul]
    simp only [Matrix.smul_mul]
  · simp [Function.update_of_ne hk]

/-! ## The native gauge coordinate directions -/

/-- The native gauge coordinate direction on edge `e` for generator `h` (shape of
`sameApplicationGaugeTangent`, `R2SameApplicationTangentFamilyV1.lean`): `κ h • (X h * (L e + 1))`,
with `L` the link differences, so `L e + 1` is the link itself. The native coordinate path
`update links e (links e + t • dir)` (`affineLinkPath`) is `shift s (update 0 e dir) t`. -/
def nativeDir {n : ℕ} (X : Fin n → M15) (κ : Fin n → ℝ) (L : Cotree) (e : Fin 6) (h : Fin n) :
    Cotree :=
  Function.update (0 : Cotree) e (((κ h : ℝ) : ℂ) • (X h * (L e + 1)))

theorem native_path_is_shift {n : ℕ} (X : Fin n → M15) (κ : Fin n → ℝ) (s : SourcePoint)
    (e : Fin 6) (h : Fin n) (t : ℝ) :
    ({ s with links := (Function.update s.links e
        (s.links e + (t : ℂ) • (((κ h : ℝ) : ℂ) • (X h * (s.links e + 1))))) } : SourcePoint) =
      shift s (nativeDir X κ s.links e h) t := by
  simp only [shift, nativeDir, SourcePoint.mk.injEq, true_and, and_true]
  funext k
  by_cases hk : k = e
  · subst hk; simp
  · simp [Function.update_of_ne hk]

/-- **The native gauge coordinates reduce to the generators.** If `ρ X a ρᴴ = ∑ b, O a b • X b`
with real `O` and the normalisations `κ` are nonzero, the native directions at `s` map into the
native directions at the moved links with the real mixing `κ a * O a b / κ b` (the 9 December
`cc`), which is the hypothesis of `link_tensor_law'`. -/
theorem native_dir_normalises {n : ℕ} {ρ : M15} (hu : ρᴴ * ρ = 1) (X : Fin n → M15)
    (κ : Fin n → ℝ) (hκ : ∀ b, κ b ≠ 0) (O : Matrix (Fin n) (Fin n) ℝ)
    (hX : ∀ a, ρ * X a * ρᴴ = ∑ b, (O a b : ℂ) • X b) (L : Cotree) (e : Fin 6) (a : Fin n) :
    (fun k => ρ * nativeDir X κ L e a k * ρᴴ) =
      fun k => ∑ b, ((κ a * O a b / κ b : ℝ) : ℂ) •
        nativeDir X κ (fun k => ρ * L k * ρᴴ) e b k := by
  have hu' : ρ * ρᴴ = 1 := mul_eq_one_comm.mp hu
  funext k
  by_cases hk : k = e
  · subst hk
    simp only [nativeDir, Function.update_self]
    have hlink : ρ * (L k + 1) * ρᴴ = ρ * L k * ρᴴ + 1 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hu']
    rw [Matrix.mul_smul, Matrix.smul_mul,
      show ρ * (X a * (L k + 1)) * ρᴴ = (ρ * X a * ρᴴ) * (ρ * (L k + 1) * ρᴴ) by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc ρᴴ ρ, hu, Matrix.one_mul],
      hX a, hlink, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (hκ b)]
  · simp [nativeDir, Function.update_of_ne hk]

/-! ## Geometry coordinates and the assembled family -/

/-- A geometry tangent: the primitive evaluated at the derivatives `M'` of the PCW matrix and `c'`
of the coframe along a geometry coordinate, at the current links. The primitive is real-linear in
`(M, c)` jointly at fixed links, so the derivative of the source along a geometry path
`z ↦ (M(z), c(z))` is this tangent for `M' = dM`, `c' = dc` (differentiability of `chartCoframe` and
of the PCW matrix in `z` is native and not re-proved here). -/
def geomTangent (s : SourcePoint) (M' : Matrix (Fin 12) (Fin 12) ℂ) (c' : Fin 4 → Fin 4 → ℝ) :
    RealFull :=
  rlin (nativePrimitive M' s.root c' s.links)

/-- **Geometry tangents are transported to themselves** (identity mixing) under every unitary
move. -/
theorem geomTangent_transport {ρ : M15} (hu : ρᴴ * ρ = 1) (s : SourcePoint)
    (M' : Matrix (Fin 12) (Fin 12) ℂ) (c' : Fin 4 → Fin 4 → ℝ) :
    rlin (Grow ρ) * geomTangent s M' c' * (rlin (Gcol ρ))ᵀ = geomTangent (move ρ s) M' c' := by
  have h := primitive_cov hu { s with M := M', c := c' }
  simp only [geomTangent, move]
  rw [← rlin_cov, h]
  rfl

/-- The Step 8 Gram matrix over any finite index type. -/
def stepGramI {ι : Type*} (s : SourcePoint) (T : ι → RealFull) : Matrix ι ι ℝ :=
  fun i j => realGrassmannMetricInner (source fam s) (T i) (T j)

theorem metric_sum_leftI {ι : Type*} [Fintype ι] (R : RealFull) (a : ι → ℝ) (T : ι → RealFull)
    (K : RealFull) :
    realGrassmannMetricInner R (∑ j, a j • T j) K = ∑ j, a j * realGrassmannMetricInner R (T j) K := by
  unfold realGrassmannMetricInner
  rw [Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

theorem metric_sum_rightI {ι : Type*} [Fintype ι] (R : RealFull) (a : ι → ℝ) (H : RealFull)
    (T : ι → RealFull) :
    realGrassmannMetricInner R H (∑ j, a j • T j) = ∑ j, a j * realGrassmannMetricInner R H (T j) := by
  unfold realGrassmannMetricInner
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- **The assembled Step 8 tensor law** (pullback convention), for any finite family of tangents,
in particular the 82 = 10 geometry + 72 link coordinates with a block mixing (identity on geometry
by `geomTangent_transport`, `κ a O a b / κ b` on each edge by `native_dir_normalises`). -/
theorem assembled_tensor_law {ι : Type*} [Fintype ι] {ρ : M15} (hρ : Admitted fam ρ)
    (s : SourcePoint) (T T' : ι → RealFull) (O : Matrix ι ι ℝ)
    (hT : ∀ i, rlin (Grow ρ) * T i * (rlin (Gcol ρ))ᵀ = ∑ j, O i j • T' j) :
    stepGramI fam s T = O * stepGramI fam (move ρ s) T' * Oᵀ := by
  ext i k
  show realGrassmannMetricInner (source fam s) (T i) (T k) = _
  rw [← grassmann_invariant fam hρ s, hT i, hT k, metric_sum_leftI]
  simp only [metric_sum_rightI, Matrix.mul_apply, Matrix.transpose_apply, stepGramI,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end ToE.A2GrassmannBinding
