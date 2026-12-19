import Mathlib
import A2Assembly

/-!
# A2 against the full chain-built corrected source (P17-1, bounded repair)

The chain-built corrected P17 Step 8 source is `GM.P17Step8CorrectedRealSource.correctedRealSource`
(`execution/DEEP/step8-native-chart-numer~771d/Step8CorrectedRealSource.lean`, sha256
`e75f0d58b978b1dff149e98a84054899fe93e999ad42421c831529f664fcfc1f`): the realified admitted
`nativePrimitive root z links` plus `r` times the realified antilinear Higgs term built from
`correctedMatterTable`, the D24 projection (symmetric part on the 45 × 45 matter block) of the
admitted typed table. The definitions below are copied verbatim from that file and from
`R2QHFullAssemblyError` (`rowEquiv`, `colEquiv`, `flatten`; build 57, sha256 `c15718f6…`), with two
generalisations, both checked against the native build by `rfl` in
`evidence/native-replay/A2RealSourceReplay.lean`: the families are a parameter (the admitted source
uses `exactFamilies`), and the complex-linear primitive is a parameter `P` (the admitted source uses
`nativePrimitive root z links`, with its own PCW section and gauge-link terms).

The amended source replaces only `correctedMatterTable` by the matter table of A2
(`ToE.A2Assembly.assembleA2`).

**Results (every family, every primitive `P`, every radius `r`).**
* `a2_singlet`: A2 keeps the admitted singlet row, as `correctedMatterTable` does.
* `a2_matter_symmetric`: the A2 matter block is symmetric under the admitted row and column
  identification, the property `correctedMatterTable_matter_symmetric` states for D24.
* `d24_fixes_a2`: the D24 projection (`projD24`, the map defining `correctedMatterTable`) leaves A2
  unchanged, while `corrected_eq_proj` records that `correctedMatterTable` is `projD24` of the admitted
  table.
* `a2_sub_corrected`: on every matter row,
  `A2 − corrected = ε · (O − Oᵀ)/2`, with `O` the admitted table, `Oᵀ` its entry under the row and
  column identification, and `ε = +1` on forward targets, `−1` on reverse targets. A2 restores exactly
  the skew part that D24 discards, with an orientation sign.
* `amended_sub_corrected`: the full real sources satisfy
  `amendedRealSource P r = correctedRealSource P r + r • realifyAntilinear (flatten Δ)`, with `Δ` the
  spin-antisymmetric lift of `A2 − corrected`.
* `amended_zero`: at `r = 0` the two sources are equal (same primitive).

Native replay (`evidence/native-replay/A2RealSourceReplay.lean`; independent review 19 Dec, Codex,
review.json sha256 4bbec38b, SURVIVES WITH CORRECTION; every one of 2025 matter positions times 36
family entries rechecked): by `rfl`, the generic definitions at `exactFamilies` and
`nativePrimitive root z links` are the chain-built `GM.P17Step8CorrectedRealSource` ones, so the
amended source uses the native primitive itself (its PCW section and gauge-link terms), which resolves
the operand mismatch found in the earlier numerical identification. The binding was first
replayed with the Step 8 file's import `P17OriginalDPQFamilyBinding` swapped for the modules supplying
its names, and then in the original import environment, rebuilt from unedited sources with the Step 8
file unchanged (`build_original_environment.py`, `A2RealSourceReplay-original-env.log`).

Scope. For a common primitive and family the two real sources differ exactly when `r ≠ 0` and the
admitted square matter block has a nonzero skew part (`amended_zero` gives the `r = 0` case). For
`exactFamilies` a nonzero skew part is not proved here (the numerical replay of 19 Dec, which found
D24 losing three of four family Grams, indicates it). D1 remains a declared premise. Covariance of the
full amended source under the physical subgroup with transformed links is not proved here. Projection
alone does not select A2; `A2Assembly.a2_unique` gives conditional uniqueness only. Not admitted to EKOS.
-/

namespace ToE.A2RealSource

open Matrix
open ToE.A2Assembly

noncomputable section

/-! ## Verbatim definitions (namespace adapted; families and primitive as parameters) -/

def rowEquiv : Row ≃ Fin 192 :=
 (Equiv.prodCongr (Equiv.refl (Fin 4)) (finProdFinEquiv : Fin 3 × Fin 16 ≃ Fin 48)).trans finProdFinEquiv
def colEquiv : Col ≃ Fin 180 :=
 (Equiv.prodCongr (Equiv.refl (Fin 4)) (finProdFinEquiv : Fin 3 × Fin 15 ≃ Fin 45)).trans finProdFinEquiv
def flatten (a : Matrix Row Col ℂ) : Matrix (Fin 192) (Fin 180) ℂ :=
 fun i j => a (rowEquiv.symm i) (colEquiv.symm j)

abbrev MatterRow := Fin 3 × Fin 16
abbrev MatterCol := Fin 3 × Fin 15
abbrev Full := Matrix (Fin 192) (Fin 180) ℂ
abbrev RealInput := Sum (Fin 180) (Fin 180)
abbrev RealOutput := Sum (Fin 192) (Fin 192)
abbrev RealFull := Matrix RealOutput RealInput ℝ

variable (fam : Fin 4 → Family)

/-- The admitted typed table on one spin block (role 12 inactive, as admitted). -/
def originalMatterTable : Matrix MatterRow MatterCol ℂ := fun r c =>
  assemble fam (0, r) (0, c)

/-- Identify the 45 matter rows `t = 1,...,15` with the 45 columns. -/
def matterRow (c : MatterCol) : MatterRow := (c.1, c.2.succ)

/-- The inverse coordinate on a non-singlet matter row. -/
def matterColOfRow (r : MatterRow) (h : r.2 ≠ 0) : MatterCol :=
  (r.1, ⟨r.2.val - 1, by omega⟩)

/-- Symmetric part of the original admitted table on the 45 by 45 matter
block; the padded singlet row is not in that square block and is unchanged. -/
def correctedMatterTable : Matrix MatterRow MatterCol ℂ := fun r c =>
  if h : r.2 = 0 then originalMatterTable fam r c
  else
    (originalMatterTable fam r c +
      originalMatterTable fam (matterRow c) (matterColOfRow r h)) / 2

/-- `S_a = diag(epsilon, epsilon)` in the four spin coordinates. -/
def spinAntisym : Matrix (Fin 4) (Fin 4) ℂ := fun i j =>
  if i = 0 ∧ j = 1 then 1 else
  if i = 1 ∧ j = 0 then -1 else
  if i = 2 ∧ j = 3 then 1 else
  if i = 3 ∧ j = 2 then -1 else 0

/-- Corrected Fermi-compliant antilinear Higgs coefficient on the admitted
typed carrier. -/
def correctedHiggsTyped : Matrix Row Col ℂ := fun r c =>
  spinAntisym r.1 c.1 * correctedMatterTable fam r.2 c.2

/-- Corrected Higgs coefficient on the admitted flattened 192 by 180 carrier. -/
def correctedHiggsFull : Full := flatten (correctedHiggsTyped fam)

/-- Real matrix of a complex-linear rectangular operator. -/
def realifyLinear (A : Full) : RealFull
  | .inl i, .inl j => (A i j).re
  | .inl i, .inr j => -(A i j).im
  | .inr i, .inl j => (A i j).im
  | .inr i, .inr j => (A i j).re

/-- Real matrix of the antilinear operator `psi ↦ B (conj psi)`. -/
def realifyAntilinear (B : Full) : RealFull
  | .inl i, .inl j => (B i j).re
  | .inl i, .inr j => (B i j).im
  | .inr i, .inl j => (B i j).im
  | .inr i, .inr j => -(B i j).re

/-- Corrected real-linear source: the complex-linear primitive `P` plus the Fermi-compliant
antilinear Higgs term (the admitted source takes `P = nativePrimitive root z links`). -/
def correctedRealSource (P : Full) (r : ℝ) : RealFull :=
  realifyLinear P + r • realifyAntilinear (correctedHiggsFull fam)

/-! ## The A2 amendment on the same carrier -/

/-- The A2 table on one spin block. -/
def a2MatterTable : Matrix MatterRow MatterCol ℂ := fun r c => assembleA2 fam (0, r) (0, c)

def amendedHiggsTyped : Matrix Row Col ℂ := fun r c =>
  spinAntisym r.1 c.1 * a2MatterTable fam r.2 c.2

def amendedHiggsFull : Full := flatten (amendedHiggsTyped fam)

/-- **The A2-amended real source**: the same primitive, with A2 in place of D24. -/
def amendedRealSource (P : Full) (r : ℝ) : RealFull :=
  realifyLinear P + r • realifyAntilinear (amendedHiggsFull fam)

/-- The D24 projection, the map that defines `correctedMatterTable`. -/
def projD24 (M : Matrix MatterRow MatterCol ℂ) : Matrix MatterRow MatterCol ℂ := fun r c =>
  if h : r.2 = 0 then M r c else (M r c + M (matterRow c) (matterColOfRow r h)) / 2

theorem corrected_eq_proj : correctedMatterTable fam = projD24 (originalMatterTable fam) := rfl

/-! ## Results -/

theorem colOfRow_succ (f : Fin 3) (a : Fin 15) (h : (a.succ : Fin 16) ≠ 0) :
    matterColOfRow ((f, a.succ) : MatterRow) h = (f, a) := by
  ext <;> simp [matterColOfRow]

/-- A2 keeps the admitted singlet row. -/
theorem a2_singlet (f : Fin 3) (c : MatterCol) :
    a2MatterTable fam (f, 0) c = originalMatterTable fam (f, 0) c :=
  a2_forward fam (0, f, 0) (0, c) (show forward 0 = true by decide)

/-- The A2 matter block is symmetric under the admitted row and column identification. -/
theorem a2_matter_symmetric (r c : MatterCol) :
    a2MatterTable fam (matterRow r) c = a2MatterTable fam (matterRow c) r := by
  have h := congrFun (congrFun (a2_d24_fixed fam 0) c) r
  simp only [Matrix.transpose_apply, matterBlock] at h
  show assembleA2 fam (0, r.1, r.2.succ) (0, c.1, c.2) = assembleA2 fam (0, c.1, c.2.succ) (0, r.1, r.2)
  exact h

/-- **D24 leaves A2 unchanged.** -/
theorem d24_fixes_a2 : projD24 (a2MatterTable fam) = a2MatterTable fam := by
  ext ⟨f, t⟩ ⟨g, b⟩
  by_cases h0 : t = 0
  · subst h0; simp [projD24]
  · obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 h0
    simp only [projD24, h0, ↓reduceDIte, colOfRow_succ]
    have := a2_matter_symmetric fam (f, a) (g, b)
    change (a2MatterTable fam (f, a.succ) (g, b) + a2MatterTable fam (g, b.succ) (f, a)) / 2 = _
    change a2MatterTable fam (f, a.succ) (g, b) = a2MatterTable fam (g, b.succ) (f, a) at this
    rw [← this]; ring

/-- **A2 restores the oriented skew part that D24 discards.** -/
theorem a2_sub_corrected (f g : Fin 3) (a b : Fin 15) :
    a2MatterTable fam (f, a.succ) (g, b) - correctedMatterTable fam (f, a.succ) (g, b) =
      (if forward a.succ then 1 else -1) *
        (originalMatterTable fam (f, a.succ) (g, b) - originalMatterTable fam (g, b.succ) (f, a)) / 2 := by
  have h0 : (a.succ : Fin 16) ≠ 0 := Fin.succ_ne_zero a
  simp only [correctedMatterTable, h0, ↓reduceDIte, colOfRow_succ, matterRow]
  simp only [a2MatterTable, originalMatterTable, assembleA2, assemble, ↓reduceIte]
  have h12 : ((11 : Fin 15).succ : Fin 16) = 12 := rfl
  by_cases ha : a = 11
  · subst ha
    by_cases hb : b = 11
    · subst hb; simp only [h12, ↓reduceIte]; ring
    · have hb' : (b.succ : Fin 16) ≠ 12 := fun h => hb (Fin.succ_injective _ (by rw [h]; rfl))
      have h2 : ¬ ((11 : Fin 15) = source b.succ) := fun h => ((pair_iff b 11 hb).1 h.symm).1 rfl
      simp only [h12, hb', h2, ↓reduceIte]; ring
  have ha' : (a.succ : Fin 16) ≠ 12 := fun h => ha (Fin.succ_injective _ (by rw [h]; rfl))
  by_cases hab : b = source a.succ
  · have hb : b ≠ 11 := ((pair_iff a b ha).1 hab.symm).1
    have hba : source b.succ = a := ((pair_iff a b ha).1 hab.symm).2
    have hb' : (b.succ : Fin 16) ≠ 12 := fun h => hb (Fin.succ_injective _ (by rw [h]; rfl))
    subst hab
    have hsec := sector_pair a ha
    have hc : (a = source (source a.succ).succ) ↔ True := iff_true_intro hba.symm
    simp only [ha', hb', ite_false, ite_true, hc, hsec, reverse_succ]
    cases hF : forward a.succ <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring
  · by_cases hb : b = 11
    · subst hb
      have hab' : ¬ ((11 : Fin 15) = source a.succ) := fun h => hab h
      simp only [h12, ha', hab', ↓reduceIte]; ring
    · have hb' : (b.succ : Fin 16) ≠ 12 := fun h => hb (Fin.succ_injective _ (by rw [h]; rfl))
      have hba : ¬ (a = source b.succ) := fun h => hab ((pair_iff b a hb).1 h.symm).2.symm
      simp only [ha', hb', hab, hba, ↓reduceIte]; ring

theorem realifyAntilinear_add (A B : Full) :
    realifyAntilinear (A + B) = realifyAntilinear A + realifyAntilinear B := by
  ext (i | i) (j | j) <;> simp only [realifyAntilinear, Matrix.add_apply, Complex.add_re, Complex.add_im, neg_add]

theorem flatten_add (a b : Matrix Row Col ℂ) : flatten (a + b) = flatten a + flatten b := rfl

/-- **The A2 source is the chain-built corrected source plus an explicit Higgs-term difference.** -/
theorem amended_sub_corrected (P : Full) (r : ℝ) :
    amendedRealSource fam P r =
      correctedRealSource fam P r +
        r • realifyAntilinear (flatten (fun x y => spinAntisym x.1 y.1 *
          (a2MatterTable fam x.2 y.2 - correctedMatterTable fam x.2 y.2))) := by
  have hsplit : amendedHiggsFull fam = correctedHiggsFull fam +
      flatten (fun x y => spinAntisym x.1 y.1 *
        (a2MatterTable fam x.2 y.2 - correctedMatterTable fam x.2 y.2)) := by
    funext i j
    show amendedHiggsTyped fam (rowEquiv.symm i) (colEquiv.symm j) =
      correctedHiggsTyped fam (rowEquiv.symm i) (colEquiv.symm j) +
        spinAntisym (rowEquiv.symm i).1 (colEquiv.symm j).1 *
          (a2MatterTable fam (rowEquiv.symm i).2 (colEquiv.symm j).2 -
            correctedMatterTable fam (rowEquiv.symm i).2 (colEquiv.symm j).2)
    simp only [amendedHiggsTyped, correctedHiggsTyped]; ring
  rw [amendedRealSource, correctedRealSource, hsplit, realifyAntilinear_add, smul_add, add_assoc]

/-- At `r = 0` the two sources are equal. -/
theorem amended_zero (P : Full) : amendedRealSource fam P 0 = correctedRealSource fam P 0 := by
  simp [amendedRealSource, correctedRealSource]

end

end ToE.A2RealSource
