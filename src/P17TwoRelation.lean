import P17TwoBinding

/-!
# P17-2: the colour × charge move relation and the 82-tangent law for every related pair

The capstone review of `step8_82` (head 6de4ac0) found that it covers one move `exp (L X)`, while
the relation `Rel` of `A2SourceGauge` uses every admitted move, and a unitary fixing the A2 Higgs
term need not be such an exponential (for the zero family a diagonal phase flip is admitted and
does not normalise the native span). This file therefore specifies the normalising move relation
explicitly and proves the restated Step 8 law for every related pair.

**The relation.** A colour × charge word is a finite list of anti-Hermitian `X` in `InStab`; it acts
by `word l = exp (L X_k) ⋯ exp (L X_1)` (`X_1` first). `CCRel s t` holds when some word carries
`s` to `t`; `CellCCRel x y` when one common word carries every cell `x c` to `y c`.

**Results.**
* `CCRel_equivalence`, `CellCCRel_equivalence`: both are equivalence relations (the inverse word
  negates and reverses).
* `word_law`: for every word there is one real mixing `𝓜`, the same at every source point, with
  `G(s) = 𝓜 G(move (word l) s) 𝓜ᵀ` for the 82 tangents in the native real Grassmann metric.
* `ccRel_law`: every `CCRel`-related pair, in either order, satisfies the restated Step 8 law;
  `cellCCRel_law`: one common mixing serves every cell of a `CellCCRel`-related pair.

Premises as for `step8_82` (D1 for A2, the wedge reading, the geometry derivative data). The
binding of the common word to the native Application operator on decoded cells is not shown here.
Every word is an admitted move (`word_admitted`), so `CCRel ⊆ Rel`; the converse is false in general.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix

namespace ToE.P17TwoRelation

open ToE.A2SourceGauge ToE.A2GrassmannBinding ToE.NativeColourCharge ToE.HiggsStabiliser
open ToE.P17TwoBinding ToE.NativeShape ToE.AmendedCovariance ToE.A2Assembly ToE.A2RealSource

/-- A colour × charge generator: anti-Hermitian and in the colour-and-charge algebra. -/
def CC (X : Matrix (Fin 5) (Fin 5) ℂ) : Prop := InStab X ∧ Xᴴ = -X

theorem cc_neg {X : Matrix (Fin 5) (Fin 5) ℂ} (h : CC X) : CC (-X) := by
  refine ⟨⟨fun i j h1 h2 => ?_, ?_⟩, ?_⟩
  · simp [h.1.zero i j h1 h2]
  · change -(X 4 4) = -(-(X 0 0) + -(X 1 1) + -(X 2 2)); rw [h.1.trace]; ring
  · rw [conjTranspose_neg, h.2]

/-- The move of a word: `word (X :: l) = word l * exp (L X)`, so `X` acts first. -/
def word : List (Matrix (Fin 5) (Fin 5) ℂ) → Matrix (Fin 15) (Fin 15) ℂ
  | [] => 1
  | X :: l => word l * NormedSpace.exp (L X)

theorem word_append (l₁ l₂ : List (Matrix (Fin 5) (Fin 5) ℂ)) :
    word (l₁ ++ l₂) = word l₂ * word l₁ := by
  induction l₁ with
  | nil => simp [word]
  | cons X l ih => simp [word, ih, mul_assoc]

theorem exp_neg_mul (A : Matrix (Fin 15) (Fin 15) ℂ) :
    NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl A)), neg_add_cancel,
    NormedSpace.exp_zero]

/-- Every word has an inverse word. -/
theorem word_inverse (l : List (Matrix (Fin 5) (Fin 5) ℂ)) (hl : ∀ X ∈ l, CC X) :
    ∃ l' : List (Matrix (Fin 5) (Fin 5) ℂ), (∀ X ∈ l', CC X) ∧ word l' * word l = 1 := by
  induction l with
  | nil => exact ⟨[], by simp, by simp [word]⟩
  | cons X l ih =>
    obtain ⟨l'', h1, h2⟩ := ih (fun Y hY => hl Y (List.mem_cons_of_mem X hY))
    refine ⟨l'' ++ [-X], fun Y hY => ?_, ?_⟩
    · rcases List.mem_append.1 hY with h | h
      · exact h1 Y h
      · rw [List.mem_singleton.1 h]; exact cc_neg (hl X List.mem_cons_self)
    · rw [word_append]
      simp only [word, one_mul, L_neg]
      calc NormedSpace.exp (-L X) * word l'' * (word l * NormedSpace.exp (L X))
          = NormedSpace.exp (-L X) * (word l'' * word l) * NormedSpace.exp (L X) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h2, mul_one, exp_neg_mul]

theorem word_admitted (fam : Fin 4 → Family) (l : List (Matrix (Fin 5) (Fin 5) ℂ))
    (hl : ∀ X ∈ l, CC X) : Admitted fam (word l) := by
  induction l with
  | nil => exact admitted_one fam
  | cons X l ih =>
    exact admitted_mul fam (ih fun Y hY => hl Y (List.mem_cons_of_mem X hY))
      (colourCharge_admitted fam X (hl X List.mem_cons_self).1 (hl X List.mem_cons_self).2)

/-- The colour × charge move relation on source points. -/
def CCRel (s t : SourcePoint) : Prop :=
  ∃ l : List (Matrix (Fin 5) (Fin 5) ℂ), (∀ X ∈ l, CC X) ∧ t = move (word l) s

/-- One common colour × charge word across all cells. -/
def CellCCRel {Cell : Type*} (x y : Cell → SourcePoint) : Prop :=
  ∃ l : List (Matrix (Fin 5) (Fin 5) ℂ), (∀ X ∈ l, CC X) ∧ ∀ c, y c = move (word l) (x c)

theorem CCRel_equivalence : Equivalence CCRel where
  refl s := ⟨[], by simp, by simp [word, move_one]⟩
  symm := by
    rintro s t ⟨l, hl, rfl⟩
    obtain ⟨l', hl', h⟩ := word_inverse l hl
    exact ⟨l', hl', by rw [move_mul, h, move_one]⟩
  trans := by
    rintro s t u ⟨l₁, h₁, rfl⟩ ⟨l₂, h₂, rfl⟩
    refine ⟨l₁ ++ l₂, fun X hX => ?_, by rw [move_mul, word_append]⟩
    rcases List.mem_append.1 hX with h | h
    · exact h₁ X h
    · exact h₂ X h

theorem CellCCRel_equivalence (Cell : Type*) : Equivalence (CellCCRel (Cell := Cell)) where
  refl x := ⟨[], by simp, fun c => by simp [word, move_one]⟩
  symm := by
    rintro x y ⟨l, hl, hy⟩
    obtain ⟨l', hl', h⟩ := word_inverse l hl
    exact ⟨l', hl', fun c => by rw [hy c, move_mul, h, move_one]⟩
  trans := by
    rintro x y z ⟨l₁, h₁, hy⟩ ⟨l₂, h₂, hz⟩
    refine ⟨l₁ ++ l₂, fun X hX => ?_, fun c => by rw [hz c, hy c, move_mul, word_append]⟩
    rcases List.mem_append.1 hX with h | h
    · exact h₁ X h
    · exact h₂ X h

/-- The Step 8 Gram matrix of the 82 tangents at a source point. -/
abbrev G82 (fam : Fin 4 → Family) (κ : Fin 12 → ℝ) (M' : Fin 10 → Matrix (Fin 12) (Fin 12) ℂ)
    (c' : Fin 10 → Fin 4 → Fin 4 → ℝ) (s : SourcePoint) : Matrix Coord Coord ℝ :=
  stepGramI fam s (tangents κ M' c' s)

/-- One colour × charge step, with a mixing independent of the source point. -/
theorem step_uniform (fam : Fin 4 → Family) (κ : Fin 12 → ℝ) (hκ : ∀ b, κ b ≠ 0)
    (M' : Fin 10 → Matrix (Fin 12) (Fin 12) ℂ) (c' : Fin 10 → Fin 4 → Fin 4 → ℝ)
    (X : Matrix (Fin 5) (Fin 5) ℂ) (hS : InStab X) (hX : Xᴴ = -X) :
    ∃ O : Matrix (Fin 12) (Fin 12) ℝ, ∀ s : SourcePoint,
      G82 fam κ M' c' s =
        mixing κ O * G82 fam κ M' c' (move (NormedSpace.exp (L X)) s) * (mixing κ O)ᵀ := by
  obtain ⟨O, hO⟩ := colour_charge_normalises X hS hX
  have hρ : Admitted fam (NormedSpace.exp (L X)) := colourCharge_admitted fam X hS hX
  refine ⟨O, fun s => assembled_tensor_law fam hρ s _ _ _ fun i => ?_⟩
  rcases i with k | ⟨e, a⟩
  · rw [show tangents κ M' c' s (.inl k) = geomTangent s (M' k) (c' k) from rfl,
      geomTangent_transport hρ.1, Fintype.sum_sum_type]
    simp only [mixing, tangents, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero]
  · rw [show tangents κ M' c' s (.inr (e, a)) = linkTangent s (nativeDir G κ s.links e a) from rfl,
      linkTangent_transport hρ.1, native_dir_normalises hρ.1 G κ hκ O hO s.links e a,
      linkTangent_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [mixing, tangents, zero_smul, Finset.sum_const_zero, zero_add, ite_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single e (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp only [if_true]
    rfl

/-- **The 82-tangent law along every word**, with one mixing for every source point. -/
theorem word_law (fam : Fin 4 → Family) (κ : Fin 12 → ℝ) (hκ : ∀ b, κ b ≠ 0)
    (M' : Fin 10 → Matrix (Fin 12) (Fin 12) ℂ) (c' : Fin 10 → Fin 4 → Fin 4 → ℝ)
    (l : List (Matrix (Fin 5) (Fin 5) ℂ)) (hl : ∀ X ∈ l, CC X) :
    ∃ 𝓜 : Matrix Coord Coord ℝ, ∀ s : SourcePoint,
      G82 fam κ M' c' s = 𝓜 * G82 fam κ M' c' (move (word l) s) * 𝓜ᵀ := by
  induction l with
  | nil => exact ⟨1, fun s => by simp [word, move_one]⟩
  | cons X l ih =>
    obtain ⟨N, hN⟩ := ih fun Y hY => hl Y (List.mem_cons_of_mem X hY)
    obtain ⟨O, hO⟩ := step_uniform fam κ hκ M' c' X (hl X List.mem_cons_self).1
      (hl X List.mem_cons_self).2
    refine ⟨mixing κ O * N, fun s => ?_⟩
    rw [hO s, hN (move (NormedSpace.exp (L X)) s), move_mul]
    simp only [word, transpose_mul, mul_assoc]

/-- **Every `CCRel`-related pair satisfies the restated Step 8 law.** -/
theorem ccRel_law (fam : Fin 4 → Family) (κ : Fin 12 → ℝ) (hκ : ∀ b, κ b ≠ 0)
    (M' : Fin 10 → Matrix (Fin 12) (Fin 12) ℂ) (c' : Fin 10 → Fin 4 → Fin 4 → ℝ)
    {s t : SourcePoint} (h : CCRel s t) :
    ∃ 𝓜 : Matrix Coord Coord ℝ, G82 fam κ M' c' s = 𝓜 * G82 fam κ M' c' t * 𝓜ᵀ := by
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨𝓜, h𝓜⟩ := word_law fam κ hκ M' c' l hl
  exact ⟨𝓜, h𝓜 s⟩

/-- **One common mixing for every cell of a `CellCCRel`-related pair.** -/
theorem cellCCRel_law (fam : Fin 4 → Family) (κ : Fin 12 → ℝ) (hκ : ∀ b, κ b ≠ 0)
    (M' : Fin 10 → Matrix (Fin 12) (Fin 12) ℂ) (c' : Fin 10 → Fin 4 → Fin 4 → ℝ)
    {Cell : Type*} {x y : Cell → SourcePoint} (h : CellCCRel x y) :
    ∃ 𝓜 : Matrix Coord Coord ℝ, ∀ c,
      G82 fam κ M' c' (x c) = 𝓜 * G82 fam κ M' c' (y c) * 𝓜ᵀ := by
  obtain ⟨l, hl, hy⟩ := h
  obtain ⟨𝓜, h𝓜⟩ := word_law fam κ hκ M' c' l hl
  exact ⟨𝓜, fun c => by rw [hy c]; exact h𝓜 (x c)⟩

/-- Every colour × charge related pair is related by an admitted move. -/
theorem ccRel_sub_rel (fam : Fin 4 → Family) {s t : SourcePoint} (h : CCRel s t) : A2SourceGauge.Rel fam s t := by
  obtain ⟨l, hl, rfl⟩ := h
  exact ⟨word l, word_admitted fam l hl, rfl⟩

end ToE.P17TwoRelation
