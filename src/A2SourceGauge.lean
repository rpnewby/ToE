import AmendedColourCharge

/-!
# P17-2 source binding: the Step 8 source-Gauge relation on the A2-amended source

P17-2 (P17 Step 8) requires a source-Gauge binding. The 9 December binding
(`Step8SourceGaugeBinding`, native WORK tree) was built on the admitted complex-linear evaluator
`correctedNativeEvaluator = evalH (spinLift eta exactQH)`, whose Higgs term is the one the 7 December
v9 checkpoint found not gauge covariant for `r ≠ 0`. Since 19 December the corrected physical source
is the realified A2-amended source `amendedRealSource fam (nativePrimitive M root c links) r`
(`A2RealSource`), covariant under colour × charge (`AmendedColourCharge`). This file rebinds the
Step 8 source-Gauge relation to that source.

**Objects.** A source point is the data of the admitted radial source: PCW matrix `M`, root,
coframe `c`, cotree of links and radius `r`. An *admitted move* is a unitary `ρ` on the fifteen
matter states that fixes the A2 Higgs term on the flattened carrier,
`Grow ρ * amendedHiggsFull fam * (Gcol ρ)ᵀ = amendedHiggsFull fam`; it acts on a source point by
`links k ↦ ρ * links k * ρᴴ` and changes nothing else.

**Results.**
* `Grow_mul`, `Grow_one`, `Grow_conjTranspose` and the same for `Gcol`: the lifted actions are
  multiplicative and respect adjoints.
* `admitted_one`, `admitted_star`, `admitted_mul`: admitted moves form a group.
* `rel_equivalence`: `s ~ s'` iff one admitted move carries `s` to `s'` is an equivalence relation;
  `cellRel_equivalence`: the same with one move for every cell of a cell-indexed configuration.
* `source_covariant`: for an admitted move, `source (move ρ s) = V * source s * Wᵀ` with
  `V = rlin (Grow ρ)`, `W = rlin (Gcol ρ)`, at every source point and every radius.
* `source_covariant_iff`: at `r ≠ 0` and for unitary `ρ`, this covariance holds iff `ρ` fixes the A2
  Higgs term; so the Higgs condition is exactly the symmetry condition (the A2 analogue of
  `Step8HiggsNecessity`).
* `rlin_Grow_orthogonal`, `rlin_Gcol_orthogonal`: `V` and `W` are orthogonal.
* `frob_invariant`: the Frobenius pairing `trace (Aᵀ * B)` on the real carrier is invariant under
  `A ↦ V * A * Wᵀ`.
* `secant_transport`: every difference of sources along a family moved by one admitted `ρ` is
  transported by `A ↦ V * A * Wᵀ`, exactly; so are all difference quotients.
* `tensor_law` (forward convention): if the tangents at the moved point are
  `T' i = ∑ j, O i j • (V * T j * Wᵀ)`, the Frobenius Gram matrices satisfy
  `gram T' = O * gram T * Oᵀ`; `tensor_pullback` is the reverse convention. Both are conditional
  identities for the Frobenius pairing `trace (Aᵀ * B)`; that this pairing is the Step 8 Grassmann
  metric (its coordinates and scale) is not shown.
* `colourCharge_admitted`: every `exp (L X)` with `X` in the real form of colour × charge is an
  admitted move (non-vacuity).

**Scope.** Premises: D1 for A2 (A2 is not admitted); the wedge reading of the fifteen states as the
physical representation. This binds the relation and the tensor law to the A2 source at the level
of source points and cell-indexed families of source points; it does not rebuild the native
Application, decoder or the 82 coordinate tangents on the A2 source, so the derivative form of the
tensor law and its real normalisation (the mixing `O` being real) are the hypotheses of
`tensor_law`, not proved here, and the Step 8 metric claim is reserved until the A2 Application,
decoder and 82 tangents are rebuilt and the Grassmann pairing is identified. Independent review
20 Dec (Codex, review.json sha256 d746417c): SURVIVES WITH CORRECTION; corrections applied. Derivatives are transported because every difference quotient is
(`secant_transport`); that limit step is not formalised. No status changes; P17-2 stays at 0 of 82.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kronecker

namespace ToE.A2SourceGauge

open ToE.NativeShape ToE.A2RealSource ToE.AmendedCovariance ToE.NativeLinkCovariance
open ToE.A2Assembly

abbrev M15 := Matrix (Fin 15) (Fin 15) ℂ

/-! ## The lifted actions -/

theorem rowAct_mul (ρ σ : M15) : rowAct (ρ * σ) = rowAct ρ * rowAct σ := by
  ext r c
  rcases r with _ | i <;> rcases c with _ | j <;>
    simp [rowAct, Matrix.mul_apply, Fintype.sum_option]

theorem rowAct_one : rowAct (1 : M15) = 1 := by
  ext r c
  rcases r with _ | i <;> rcases c with _ | j <;> simp [rowAct, Matrix.one_apply]

theorem rowAct_conjTranspose (ρ : M15) : rowAct ρᴴ = (rowAct ρ)ᴴ := by
  ext r c
  rcases r with _ | i <;> rcases c with _ | j <;>
    simp [rowAct, Matrix.conjTranspose_apply]

theorem kron_one_mul_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A B : Matrix κ κ ℂ) :
    kronecker (1 : Matrix ι ι ℂ) (A * B) = kronecker 1 A * kronecker 1 B := by
  simp only [kronecker]
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem kron_one_conjTranspose {ι κ : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix κ κ ℂ) :
    (kronecker (1 : Matrix ι ι ℂ) A)ᴴ = kronecker 1 Aᴴ := by
  ext ⟨a, x⟩ ⟨a', y⟩
  simp only [Matrix.conjTranspose_apply, kronecker, kroneckerMap_apply, Matrix.one_apply,
    star_mul', eq_comm (a := a)]
  split_ifs <;> simp

theorem Grow_mul (ρ σ : M15) : Grow (ρ * σ) = Grow ρ * Grow σ := by
  rw [Grow, Grow, Grow, Matrix.submatrix_mul_equiv, rowAct_mul, kron_one_mul_one]

theorem Grow_one : Grow (1 : M15) = 1 := by
  rw [Grow, rowAct_one]
  simp only [kronecker]
  rw [one_kronecker_one, Matrix.submatrix_one_equiv]

theorem Grow_conjTranspose (ρ : M15) : Grow ρᴴ = (Grow ρ)ᴴ := by
  rw [Grow, Grow, Matrix.conjTranspose_submatrix, kron_one_conjTranspose, rowAct_conjTranspose]

theorem Gcol_mul (ρ σ : M15) : Gcol (ρ * σ) = Gcol ρ * Gcol σ := by
  rw [Gcol, Gcol, Gcol, Matrix.submatrix_mul_equiv, kron_one_mul_one]

theorem Gcol_one : Gcol (1 : M15) = 1 := by
  rw [Gcol]
  simp only [kronecker]
  rw [one_kronecker_one, Matrix.submatrix_one_equiv]

theorem Gcol_conjTranspose (ρ : M15) : Gcol ρᴴ = (Gcol ρ)ᴴ := by
  rw [Gcol, Gcol, Matrix.conjTranspose_submatrix, kron_one_conjTranspose]

/-! ## Admitted moves -/

variable (fam : Fin 4 → Family)

/-- An admitted move: unitary on the fifteen states and fixing the A2 Higgs term. -/
def Admitted (ρ : M15) : Prop :=
  ρᴴ * ρ = 1 ∧ Grow ρ * amendedHiggsFull fam * (Gcol ρ)ᵀ = amendedHiggsFull fam

theorem admitted_one : Admitted fam 1 := by
  refine ⟨by simp, ?_⟩
  rw [Grow_one, Gcol_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem admitted_mul {ρ σ : M15} (hρ : Admitted fam ρ) (hσ : Admitted fam σ) :
    Admitted fam (ρ * σ) := by
  obtain ⟨hu, hH⟩ := hρ
  obtain ⟨hv, hK⟩ := hσ
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, show σᴴ * ρᴴ * (ρ * σ) = σᴴ * (ρᴴ * ρ) * σ by
      simp only [Matrix.mul_assoc], hu, Matrix.mul_one, hv]
  · rw [Grow_mul, Gcol_mul, Matrix.transpose_mul,
      show Grow ρ * Grow σ * amendedHiggsFull fam * ((Gcol σ)ᵀ * (Gcol ρ)ᵀ) =
        Grow ρ * (Grow σ * amendedHiggsFull fam * (Gcol σ)ᵀ) * (Gcol ρ)ᵀ by
          simp only [Matrix.mul_assoc], hK, hH]

theorem admitted_star {ρ : M15} (hρ : Admitted fam ρ) : Admitted fam ρᴴ := by
  obtain ⟨hu, hH⟩ := hρ
  have hu' : ρ * ρᴴ = 1 := mul_eq_one_comm.mp hu
  refine ⟨by rw [Matrix.conjTranspose_conjTranspose]; exact hu', ?_⟩
  have hG : (Grow ρ)ᴴ * Grow ρ = 1 := by
    rw [← Grow_conjTranspose, ← Grow_mul, hu, Grow_one]
  have hC : (Gcol ρ)ᵀ * ((Gcol ρ)ᴴ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Gcol_conjTranspose, ← Gcol_mul, hu, Gcol_one,
      Matrix.transpose_one]
  calc Grow ρᴴ * amendedHiggsFull fam * (Gcol ρᴴ)ᵀ
      = (Grow ρ)ᴴ * (Grow ρ * amendedHiggsFull fam * (Gcol ρ)ᵀ) * ((Gcol ρ)ᴴ)ᵀ := by
        rw [hH, Grow_conjTranspose, Gcol_conjTranspose]
    _ = ((Grow ρ)ᴴ * Grow ρ) * amendedHiggsFull fam * ((Gcol ρ)ᵀ * ((Gcol ρ)ᴴ)ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = amendedHiggsFull fam := by rw [hG, hC, Matrix.one_mul, Matrix.mul_one]

/-! ## Source points, the move and the relation -/

/-- A point of the admitted radial source. -/
structure SourcePoint where
  M : Matrix (Fin 12) (Fin 12) ℂ
  root : Fin 5
  c : Fin 4 → Fin 4 → ℝ
  links : Cotree
  r : ℝ

/-- The realified A2-amended source at a source point. -/
def source (s : SourcePoint) : RealFull :=
  amendedRealSource fam (nativePrimitive s.M s.root s.c s.links) s.r

/-- A global move of the links. -/
def move (ρ : M15) (s : SourcePoint) : SourcePoint :=
  { s with links := fun k => ρ * s.links k * ρᴴ }

theorem move_one (s : SourcePoint) : move 1 s = s := by
  cases s; simp [move]

theorem move_mul (ρ σ : M15) (s : SourcePoint) : move σ (move ρ s) = move (σ * ρ) s := by
  cases s
  simp only [move, SourcePoint.mk.injEq, true_and, and_true]
  funext k
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- `s ~ s'` iff one admitted move carries `s` to `s'`. -/
def Rel (s s' : SourcePoint) : Prop := ∃ ρ, Admitted fam ρ ∧ s' = move ρ s

theorem rel_equivalence : Equivalence (Rel fam) := by
  refine ⟨fun s => ⟨1, admitted_one fam, (move_one s).symm⟩, ?_, ?_⟩
  · rintro s s' ⟨ρ, hρ, rfl⟩
    refine ⟨ρᴴ, admitted_star fam hρ, ?_⟩
    rw [move_mul, hρ.1, move_one]
  · rintro s s' s'' ⟨ρ, hρ, rfl⟩ ⟨σ, hσ, rfl⟩
    exact ⟨σ * ρ, admitted_mul fam hσ hρ, move_mul ρ σ s⟩

/-- Cell-indexed configurations: one admitted move for every cell. -/
def CellRel {Cell : Type*} (x y : Cell → SourcePoint) : Prop :=
  ∃ ρ, Admitted fam ρ ∧ ∀ c, y c = move ρ (x c)

theorem cellRel_equivalence (Cell : Type*) : Equivalence (CellRel fam (Cell := Cell)) := by
  refine ⟨fun x => ⟨1, admitted_one fam, fun c => (move_one _).symm⟩, ?_, ?_⟩
  · rintro x y ⟨ρ, hρ, h⟩
    refine ⟨ρᴴ, admitted_star fam hρ, fun c => ?_⟩
    rw [h c, move_mul, hρ.1, move_one]
  · rintro x y z ⟨ρ, hρ, h⟩ ⟨σ, hσ, h'⟩
    exact ⟨σ * ρ, admitted_mul fam hσ hρ, fun c => by rw [h' c, h c, move_mul]⟩

/-! ## Covariance of the source -/

theorem Gcol_unitary {ρ : M15} (hu : ρᴴ * ρ = 1) : Gcol ρ * (Gcol ρ)ᴴ = 1 := by
  rw [← Gcol_conjTranspose, ← Gcol_mul, mul_eq_one_comm.mp hu, Gcol_one]

theorem primitive_cov {ρ : M15} (hu : ρᴴ * ρ = 1) (s : SourcePoint) :
    Grow ρ * nativePrimitive s.M s.root s.c s.links * (Gcol ρ)ᴴ =
      nativePrimitive (move ρ s).M (move ρ s).root (move ρ s).c (move ρ s).links := by
  rw [admitted_covariant s.M s.root s.c s.links hu, Matrix.mul_assoc, Gcol_unitary hu,
    Matrix.mul_one]
  rfl

/-- **Covariance of the A2 source under every admitted move**, at every source point. -/
theorem source_covariant {ρ : M15} (hρ : Admitted fam ρ) (s : SourcePoint) :
    source fam (move ρ s) = rlin (Grow ρ) * source fam s * (rlin (Gcol ρ))ᵀ :=
  (amended_cov fam (Grow ρ) (Gcol ρ) _ _ s.r (primitive_cov hρ.1 s) hρ.2).symm

/-- **The Higgs condition is exactly the symmetry condition** at `r ≠ 0`. -/
theorem source_covariant_iff {ρ : M15} (hu : ρᴴ * ρ = 1) (s : SourcePoint) (hr : s.r ≠ 0) :
    source fam (move ρ s) = rlin (Grow ρ) * source fam s * (rlin (Gcol ρ))ᵀ ↔ Admitted fam ρ := by
  rw [eq_comm]
  have h := amended_cov_iff fam (Grow ρ) (Gcol ρ) _ _ s.r hr (primitive_cov hu s)
  constructor
  · intro hc; exact ⟨hu, h.mp hc⟩
  · intro hρ; exact h.mpr hρ.2

/-! ## Orthogonality and the Frobenius pairing -/

theorem rlin_one {m : Type*} [Fintype m] [DecidableEq m] : rlin (1 : Matrix m m ℂ) = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [rlin, Matrix.one_apply] <;> split_ifs <;> simp

theorem rlin_Grow_orthogonal {ρ : M15} (hu : ρᴴ * ρ = 1) :
    (rlin (Grow ρ))ᵀ * rlin (Grow ρ) = 1 := by
  rw [← rlin_conjTranspose, ← rlin_mul, ← Grow_conjTranspose, ← Grow_mul, hu, Grow_one, rlin_one]

theorem rlin_Gcol_orthogonal {ρ : M15} (hu : ρᴴ * ρ = 1) :
    (rlin (Gcol ρ))ᵀ * rlin (Gcol ρ) = 1 := by
  rw [← rlin_conjTranspose, ← rlin_mul, ← Gcol_conjTranspose, ← Gcol_mul, hu, Gcol_one, rlin_one]

/-- The Frobenius pairing on the real carrier. -/
def frob (A B : RealFull) : ℝ := Matrix.trace (Aᵀ * B)

theorem frob_invariant {V : Matrix RealOutput RealOutput ℝ} {W : Matrix RealInput RealInput ℝ}
    (hV : Vᵀ * V = 1) (hW : Wᵀ * W = 1) (A B : RealFull) :
    frob (V * A * Wᵀ) (V * B * Wᵀ) = frob A B := by
  unfold frob
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    show W * (Aᵀ * Vᵀ) * (V * B * Wᵀ) = W * (Aᵀ * (Vᵀ * V) * B * Wᵀ) by
      simp only [Matrix.mul_assoc],
    hV, Matrix.mul_one, Matrix.trace_mul_comm,
    show Aᵀ * B * Wᵀ * W = Aᵀ * B * (Wᵀ * W) by simp only [Matrix.mul_assoc], hW, Matrix.mul_one]

/-- **Exact transport of differences** along a family moved by one admitted `ρ`. -/
theorem secant_transport {ρ : M15} (hρ : Admitted fam ρ) (s t : SourcePoint) (h : ℝ) :
    h⁻¹ • (source fam (move ρ t) - source fam (move ρ s)) =
      rlin (Grow ρ) * (h⁻¹ • (source fam t - source fam s)) * (rlin (Gcol ρ))ᵀ := by
  rw [source_covariant fam hρ, source_covariant fam hρ, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul]

/-! ## The tensor law -/

/-- Gram matrix of a finite family on the real carrier. -/
def gram {n : ℕ} (T : Fin n → RealFull) : Matrix (Fin n) (Fin n) ℝ := fun i j => frob (T i) (T j)

theorem frob_sum_left {n : ℕ} (a : Fin n → ℝ) (T : Fin n → RealFull) (B : RealFull) :
    frob (∑ j, a j • T j) B = ∑ j, a j * frob (T j) B := by
  unfold frob
  rw [Matrix.transpose_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem frob_sum_right {n : ℕ} (a : Fin n → ℝ) (A : RealFull) (T : Fin n → RealFull) :
    frob A (∑ j, a j • T j) = ∑ j, a j * frob A (T j) := by
  unfold frob
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- **Conditional Frobenius pullback identity.** If an admitted move transports the tangents `T`
at `s` to `∑ j, O i j • T' j` in the tangents `T'` at the moved point, the Frobenius Gram matrices
satisfy `gram T = O * gram T' * Oᵀ`. -/
theorem tensor_pullback {n : ℕ} {ρ : M15} (hρ : Admitted fam ρ) (T T' : Fin n → RealFull)
    (O : Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ i, rlin (Grow ρ) * T i * (rlin (Gcol ρ))ᵀ = ∑ j, O i j • T' j) :
    gram T = O * gram T' * Oᵀ := by
  ext i k
  have hV := rlin_Grow_orthogonal hρ.1
  have hW := rlin_Gcol_orthogonal hρ.1
  show frob (T i) (T k) = _
  rw [← frob_invariant hV hW (T i) (T k), hT i, hT k, frob_sum_left]
  simp only [frob_sum_right, Matrix.mul_apply, Matrix.transpose_apply, gram, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Conditional Frobenius tensor law, forward convention.** If the tangents at the moved point
are `T' i = ∑ j, O i j • (V * T j * Wᵀ)`, the Frobenius Gram matrices satisfy
`gram T' = O * gram T * Oᵀ`. -/
theorem tensor_law {n : ℕ} {ρ : M15} (hρ : Admitted fam ρ) (T T' : Fin n → RealFull)
    (O : Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ i, T' i = ∑ j, O i j • (rlin (Grow ρ) * T j * (rlin (Gcol ρ))ᵀ)) :
    gram T' = O * gram T * Oᵀ := by
  ext i k
  have hV := rlin_Grow_orthogonal hρ.1
  have hW := rlin_Gcol_orthogonal hρ.1
  show frob (T' i) (T' k) = _
  rw [hT i, hT k, frob_sum_left]
  simp only [frob_sum_right, frob_invariant hV hW, Matrix.mul_apply, Matrix.transpose_apply, gram,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## Non-vacuity: colour × charge -/

open ToE.HiggsStabiliser ToE.HiggsGroupLift in
/-- Every `exp (L X)` with `X` in the real form of colour × charge is an admitted move. -/
theorem colourCharge_admitted (X : Matrix (Fin 5) (Fin 5) ℂ) (hS : InStab X) (hX : Xᴴ = -X) :
    Admitted fam (NormedSpace.exp (L X)) :=
  ⟨(ToE.AmendedColourCharge.rho_unitary X hX).1,
    ToE.AmendedColourCharge.higgs_invariant fam X hS⟩

end ToE.A2SourceGauge
