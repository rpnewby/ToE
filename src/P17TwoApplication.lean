import P17TwoRelation

/-!
# P17-2: the colour × charge word bound to the native Application on decoded cells

`P17TwoRelation` proved the restated Step 8 law on *source points*, with one common mixing for
every cell of a `CellCCRel`-related pair. This file binds that law to the native Application
evaluated on *decoded cells*, which is the input GEO-3's cell aggregation consumes.

**The decoded cell.** The reviewed GEO-3 carrier (`P17CellwiseGeneratedMetricCarrier`,
28 November, `CellwiseMetricInput`, sha256 `f10b3d6e…`; adapter `5ea073fa…`) decodes each active source cell into a geometry chart
`geometry : Fin 10 → ℝ` (`activeChart`) and six represented root-star holonomies
(`representedStarLoop`, fifteen-dimensional exterior representation); its metric convention stores
the links as holonomy minus the identity (`cellwiseMetricCotree`). The root and the radial value
are supplied with the cell (the radial value is the external radial candidate of the R2 route).
Here `DecodedCell` records exactly these fields, and `decodeLinks H = fun e => H e - 1` is the
carrier's link convention.

**The native Application.** In the native build (`R2AllRootNativeRadialApplication`, build 03,
sha256 `2221a9df…`) the Application is
`nativePrimitive root z links = fullJ (Matrix.of sourceSmall) + Σ q μ, chartCoframe z root q μ • …`.
On the A2-amended source its realified form at a decoded cell is
`application d = amendedRealSource fam (nativePrimitive M₀ d.root (chart d.geometry d.root)
(decodeLinks d.hol)) d.r`, with `M₀ = Matrix.of sourceSmall` and `chart = chartCoframe`
(`R2Section8PCW.sourceSmall`, `R2LogCholeskyCoframeV2.chartCoframe`). Both are parameters here, so
every result holds for every value they take, the native ones included.

**Results.**
* `application_eq_source`: the Application on a decoded cell is the A2 source at the cell's
  source point (`toPoint`), definitionally.
* `decode_move`: for unitary `ρ`, conjugating the holonomies conjugates the decoded links:
  `ρ H ρᴴ - 1 = ρ (H - 1) ρᴴ`. So the decoder intertwines the holonomy action with `move`
  (`toPoint_move`); geometry, root and radius are untouched.
* `application_covariant`, `application_covariant_iff`: the Application on decoded cells is
  covariant under every admitted move, and at `r ≠ 0`, among unitary moves, exactly under the
  admitted ones.
* `DecodedCCRel`: one common colour × charge word acting on the holonomies of every cell; an
  equivalence relation (`decodedCCRel_equivalence`) that maps into `CellCCRel` (`toPoint_cellCCRel`).
* `word_law_uniform`: for fixed `fam` and fixed nonzero `κ`, the mixing of `word_law` is uniform in
  the source point and the geometry derivative data (it is built from `κ`, so not uniform in `κ`).
* `application_cell_law`: for decoded configurations related by one common word, one mixing `𝓜`
  gives `G(x c) = 𝓜 G(y c) 𝓜ᵀ` for the 82 Application tangents at every cell `c`, with each cell's
  own geometry derivative data `(M' c, c' c)`. With the native constant PCW matrix, `M' c = 0`
  (`application_cell_law_native`).

**Scope.** Premises as for `step8_82`: D1 for A2 (A2 not admitted), the wedge reading, the geometry
derivative data `c'` (the derivative of `chartCoframe` along the ten geometry coordinates) supplied
rather than proved. The holonomy action is the fifteen-dimensional word `word l` acting by
conjugation; that a global gauge transformation of the patch configuration produces exactly this
conjugation of the represented star loops (equivariance of `representedStarLoop` under the
exterior representation) is not re-proved here. Radial coordinate excluded as in the restated
contract. `DecodedCCRel` assumes the simultaneous conjugation of the represented holonomies: no
theorem here derives it from an action on the patch configuration, identifies that action with
`word l`, or constructs the carrier-to-`DecodedCell` map in Lean; the native specialisation rests on
matching definitions (hashes above), not on a cross-module equality with the external builds. Not
shown either: the differentiation of `chartCoframe`, the radial coordinate, identification with the
83-coordinate adapter metric, or cell aggregation. So the decoded-input binding is discharged
(conditionally) and the end-to-end configuration binding stays open. Independent review (Codex,
head 17b0cb1): SURVIVES WITH CORRECTION; wording corrections applied. No status changes; P17-2 stays
at 0 of 82.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix

namespace ToE.P17TwoApplication

open ToE.A2SourceGauge ToE.A2GrassmannBinding ToE.NativeColourCharge ToE.HiggsStabiliser
open ToE.P17TwoBinding ToE.P17TwoRelation ToE.NativeShape ToE.AmendedCovariance
open ToE.A2Assembly ToE.A2RealSource

/-- A decoded cell: the carrier's geometry chart and six represented star holonomies, with the
root and the external radial value. -/
structure DecodedCell where
  geometry : Fin 10 → ℝ
  hol : Fin 6 → M15
  root : Fin 5
  r : ℝ

/-- The carrier's link convention: represented holonomy minus the identity. -/
def decodeLinks (H : Fin 6 → M15) : Cotree := fun e => H e - 1

variable (fam : Fin 4 → Family) (M₀ : Matrix (Fin 12) (Fin 12) ℂ)
  (chart : (Fin 10 → ℝ) → Fin 5 → Fin 4 → Fin 4 → ℝ)

/-- The source point of a decoded cell. -/
def toPoint (d : DecodedCell) : SourcePoint where
  M := M₀
  root := d.root
  c := chart d.geometry d.root
  links := decodeLinks d.hol
  r := d.r

/-- The native Application, realified on the A2-amended source, at a decoded cell. -/
def application (d : DecodedCell) : RealFull :=
  amendedRealSource fam (nativePrimitive M₀ d.root (chart d.geometry d.root) (decodeLinks d.hol)) d.r

theorem application_eq_source (d : DecodedCell) :
    application fam M₀ chart d = source fam (toPoint M₀ chart d) := rfl

/-- The holonomy action of `ρ` on a decoded cell. -/
def moveCell (ρ : M15) (d : DecodedCell) : DecodedCell :=
  { d with hol := fun e => ρ * d.hol e * ρᴴ }

theorem unitary_right {ρ : M15} (hu : ρᴴ * ρ = 1) : ρ * ρᴴ = 1 := mul_eq_one_comm.mp hu

/-- **The decoder intertwines the holonomy action with the link action.** -/
theorem decode_move {ρ : M15} (hu : ρᴴ * ρ = 1) (H : Fin 6 → M15) :
    decodeLinks (fun e => ρ * H e * ρᴴ) = fun e => ρ * decodeLinks H e * ρᴴ := by
  funext e
  simp only [decodeLinks, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unitary_right hu]

theorem toPoint_move {ρ : M15} (hu : ρᴴ * ρ = 1) (d : DecodedCell) :
    toPoint M₀ chart (moveCell ρ d) = move ρ (toPoint M₀ chart d) := by
  simp only [toPoint, moveCell, move, decode_move hu]

/-- **Covariance of the Application on decoded cells** under every admitted move. -/
theorem application_covariant {ρ : M15} (hρ : Admitted fam ρ) (d : DecodedCell) :
    application fam M₀ chart (moveCell ρ d) =
      rlin (Grow ρ) * application fam M₀ chart d * (rlin (Gcol ρ))ᵀ := by
  rw [application_eq_source, application_eq_source, toPoint_move M₀ chart hρ.1]
  exact source_covariant fam hρ _

/-- At `r ≠ 0`, among unitary moves, the Application on decoded cells is covariant exactly under
the admitted ones. -/
theorem application_covariant_iff {ρ : M15} (hu : ρᴴ * ρ = 1) (d : DecodedCell) (hr : d.r ≠ 0) :
    application fam M₀ chart (moveCell ρ d) =
        rlin (Grow ρ) * application fam M₀ chart d * (rlin (Gcol ρ))ᵀ ↔ Admitted fam ρ := by
  rw [application_eq_source, application_eq_source, toPoint_move M₀ chart hu]
  exact source_covariant_iff fam hu _ hr

/-! ## The decoded colour × charge relation -/

theorem word_unitary (l : List (Matrix (Fin 5) (Fin 5) ℂ)) (hl : ∀ X ∈ l, CC X) :
    (word l)ᴴ * word l = 1 := by
  induction l with
  | nil => simp [word]
  | cons X l ih =>
    have hX := (ToE.AmendedColourCharge.rho_unitary X (hl X List.mem_cons_self).2).1
    have hw := ih fun Y hY => hl Y (List.mem_cons_of_mem X hY)
    simp only [word, Matrix.conjTranspose_mul]
    rw [show (NormedSpace.exp (L X))ᴴ * (word l)ᴴ * (word l * NormedSpace.exp (L X)) =
        (NormedSpace.exp (L X))ᴴ * ((word l)ᴴ * word l) * NormedSpace.exp (L X) by
      simp only [Matrix.mul_assoc], hw, Matrix.mul_one, hX]

/-- One common colour × charge word on the holonomies of every decoded cell. -/
def DecodedCCRel {Cell : Type*} (x y : Cell → DecodedCell) : Prop :=
  ∃ l : List (Matrix (Fin 5) (Fin 5) ℂ), (∀ X ∈ l, CC X) ∧ ∀ c, y c = moveCell (word l) (x c)

theorem moveCell_one (d : DecodedCell) : moveCell 1 d = d := by
  cases d; simp [moveCell]

theorem moveCell_mul (ρ σ : M15) (d : DecodedCell) :
    moveCell σ (moveCell ρ d) = moveCell (σ * ρ) d := by
  simp only [moveCell, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem decodedCCRel_equivalence (Cell : Type*) : Equivalence (DecodedCCRel (Cell := Cell)) where
  refl x := ⟨[], by simp, fun c => by simp [word, moveCell_one]⟩
  symm := by
    rintro x y ⟨l, hl, hy⟩
    obtain ⟨l', hl', h⟩ := word_inverse l hl
    exact ⟨l', hl', fun c => by rw [hy c, moveCell_mul, h, moveCell_one]⟩
  trans := by
    rintro x y z ⟨l₁, h₁, hy⟩ ⟨l₂, h₂, hz⟩
    refine ⟨l₁ ++ l₂, fun X hX => ?_, fun c => by rw [hz c, hy c, moveCell_mul, word_append]⟩
    rcases List.mem_append.1 hX with h | h
    · exact h₁ X h
    · exact h₂ X h

/-- Decoded relatedness maps into the source-point relation `CellCCRel`. -/
theorem toPoint_cellCCRel {Cell : Type*} {x y : Cell → DecodedCell} (h : DecodedCCRel x y) :
    CellCCRel (fun c => toPoint M₀ chart (x c)) (fun c => toPoint M₀ chart (y c)) := by
  obtain ⟨l, hl, hy⟩ := h
  exact ⟨l, hl, fun c => by dsimp only; rw [hy c, toPoint_move M₀ chart (word_unitary l hl)]⟩

/-! ## The mixing is uniform in the source point and the geometry data -/

theorem step_uniform' (κ : Fin 12 → ℝ) (hκ : ∀ b, κ b ≠ 0)
    (X : Matrix (Fin 5) (Fin 5) ℂ) (hS : InStab X) (hX : Xᴴ = -X) :
    ∃ O : Matrix (Fin 12) (Fin 12) ℝ, ∀ (M' : Fin 10 → Matrix (Fin 12) (Fin 12) ℂ)
      (c' : Fin 10 → Fin 4 → Fin 4 → ℝ) (s : SourcePoint),
      G82 fam κ M' c' s =
        mixing κ O * G82 fam κ M' c' (move (NormedSpace.exp (L X)) s) * (mixing κ O)ᵀ := by
  obtain ⟨O, hO⟩ := colour_charge_normalises X hS hX
  have hρ : Admitted fam (NormedSpace.exp (L X)) := colourCharge_admitted fam X hS hX
  refine ⟨O, fun M' c' s => assembled_tensor_law fam hρ s _ _ _ fun i => ?_⟩
  rcases i with k | ⟨e, a⟩
  · rw [show tangents κ M' c' s (.inl k) = geomTangent s (M' k) (c' k) from rfl,
      geomTangent_transport hρ.1, Fintype.sum_sum_type]
    simp only [mixing, tangents, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]
  · rw [show tangents κ M' c' s (.inr (e, a)) = linkTangent s (nativeDir G κ s.links e a) from rfl,
      linkTangent_transport hρ.1, native_dir_normalises hρ.1 G κ hκ O hO s.links e a,
      linkTangent_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [mixing, tangents, zero_smul, Finset.sum_const_zero, zero_add, ite_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_single e (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp only [ite_true]
    rfl

/-- **The mixing along a word is uniform** in the source point and the geometry derivative data,
for fixed `fam` and fixed nonzero `κ`. -/
theorem word_law_uniform (κ : Fin 12 → ℝ) (hκ : ∀ b, κ b ≠ 0)
    (l : List (Matrix (Fin 5) (Fin 5) ℂ)) (hl : ∀ X ∈ l, CC X) :
    ∃ 𝓜 : Matrix Coord Coord ℝ, ∀ (M' : Fin 10 → Matrix (Fin 12) (Fin 12) ℂ)
      (c' : Fin 10 → Fin 4 → Fin 4 → ℝ) (s : SourcePoint),
      G82 fam κ M' c' s = 𝓜 * G82 fam κ M' c' (move (word l) s) * 𝓜ᵀ := by
  induction l with
  | nil => exact ⟨1, fun M' c' s => by simp [word, move_one]⟩
  | cons X l ih =>
    obtain ⟨N, hN⟩ := ih fun Y hY => hl Y (List.mem_cons_of_mem X hY)
    obtain ⟨O, hO⟩ := step_uniform' fam κ hκ X (hl X List.mem_cons_self).1
      (hl X List.mem_cons_self).2
    refine ⟨mixing κ O * N, fun M' c' s => ?_⟩
    rw [hO M' c' s, hN M' c' (move (NormedSpace.exp (L X)) s), move_mul]
    simp only [word, transpose_mul, mul_assoc]

/-! ## The Application-level law on decoded cells -/

/-- **One common mixing for the 82 Application tangents at every decoded cell**, each cell with
its own geometry derivative data. -/
theorem application_cell_law (κ : Fin 12 → ℝ) (hκ : ∀ b, κ b ≠ 0) {Cell : Type*}
    (M' : Cell → Fin 10 → Matrix (Fin 12) (Fin 12) ℂ) (c' : Cell → Fin 10 → Fin 4 → Fin 4 → ℝ)
    {x y : Cell → DecodedCell} (h : DecodedCCRel x y) :
    ∃ 𝓜 : Matrix Coord Coord ℝ, ∀ c,
      G82 fam κ (M' c) (c' c) (toPoint M₀ chart (x c)) =
        𝓜 * G82 fam κ (M' c) (c' c) (toPoint M₀ chart (y c)) * 𝓜ᵀ := by
  obtain ⟨l, hl, hy⟩ := h
  obtain ⟨𝓜, h𝓜⟩ := word_law_uniform fam κ hκ l hl
  refine ⟨𝓜, fun c => ?_⟩
  rw [hy c, toPoint_move M₀ chart (word_unitary l hl)]
  exact h𝓜 (M' c) (c' c) _

/-- The native case: the PCW matrix is the constant `sourceSmall`, so its geometry derivative
vanishes, and only the coframe derivatives `c' c` enter. -/
theorem application_cell_law_native (κ : Fin 12 → ℝ) (hκ : ∀ b, κ b ≠ 0) {Cell : Type*}
    (c' : Cell → Fin 10 → Fin 4 → Fin 4 → ℝ) {x y : Cell → DecodedCell} (h : DecodedCCRel x y) :
    ∃ 𝓜 : Matrix Coord Coord ℝ, ∀ c,
      G82 fam κ (fun _ => 0) (c' c) (toPoint M₀ chart (x c)) =
        𝓜 * G82 fam κ (fun _ => 0) (c' c) (toPoint M₀ chart (y c)) * 𝓜ᵀ :=
  application_cell_law fam M₀ chart κ hκ (fun _ _ => 0) c' h

/-- Moves fix the geometry, root and radius of every decoded cell, so the coframe and its
derivative data are evaluated at the same chart point before and after the move. -/
theorem moveCell_geometry (ρ : M15) (d : DecodedCell) :
    (moveCell ρ d).geometry = d.geometry ∧ (moveCell ρ d).root = d.root ∧
      (moveCell ρ d).r = d.r := ⟨rfl, rfl, rfl⟩

end ToE.P17TwoApplication
