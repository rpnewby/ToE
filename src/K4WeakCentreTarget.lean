import HiggsStabiliser

/-!
# W no-go, target side: every A2 pattern is odd under the weak centre

On the fifteen wedge states (`A2Assembly.states`, two- and four-element subsets of `{0,…,4}`)
the element `g = diag(1,1,1,-1,-1)` acts diagonally with sign `(-1)^{|S ∩ {3,4}|}`, the product of
its diagonal entries over the state (`wsign_eq_prod`). On the sixteen rows (singlet row `0` plus
the fifteen states) it acts with `+1` on the singlet.

`pattern_odd`: every signed pairing pattern `pat s fw` of `HiggsStabiliser` (the A2 table is a
family-weighted sum of these, `block_decomp`) satisfies `G16 * pat * G15 = -pat`.
`block_odd`: hence every family block of the A2 table is odd.
`block_invariant_zero`: a g-invariant family block of the A2 table is zero.

Premises as in `HiggsStabiliser`: the wedge reading of `states` is the physical representation.
Draft for review; not admitted.
-/

namespace ToE.WNoGo

open ToE.A2Assembly ToE.HiggsStabiliser Matrix

/-- Diagonal entry of `g = diag(1,1,1,-1,-1)`. -/
def gw (a : Fin 5) : ℤ := if a = 3 ∨ a = 4 then -1 else 1

/-- Weak parity of the fifteen states, tabulated. -/
def wsign : Fin 15 → ℤ := ![1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1]

/-- The table is the exterior action of `g`: the product of its entries over the state. -/
theorem wsign_eq_prod : ∀ k : Fin 15, wsign k = ∏ a ∈ states k, gw a := by decide

def G15 : Matrix (Fin 15) (Fin 15) ℤ := diagonal wsign

/-- Row action: `+1` on the singlet row, `wsign` on the fifteen state rows. -/
def rsign (t : Fin 16) : ℤ := if h : t ≠ 0 then wsign (t.pred h) else 1

def G16 : Matrix (Fin 16) (Fin 16) ℤ := diagonal rsign

/-- **Every A2 pattern is odd under the weak centre.** Checked by the kernel over ℤ. -/
theorem pattern_odd : ∀ (s : Fin 4) (fw : Bool), G16 * pat s fw * G15 = -pat s fw := by
  decide

theorem cz_mul {l m n : Type*} [Fintype m] (A : Matrix l m ℤ) (B : Matrix m n ℤ) :
    cz (A * B) = cz A * cz B := by
  rw [cz_eq, cz_eq, cz_eq]; exact Matrix.map_mul

theorem cz_neg {m n : Type*} (A : Matrix m n ℤ) : cz (-A) = -cz A := by
  ext i j; simp [cz]

theorem pattern_odd_c (s : Fin 4) (fw : Bool) :
    cz G16 * cz (pat s fw) * cz G15 = -cz (pat s fw) := by
  rw [← cz_mul, ← cz_mul, pattern_odd, cz_neg]

/-- **Every family block of the A2 table is odd.** -/
theorem block_odd (fam : Fin 4 → Family) (f g : Fin 3) :
    cz G16 * block fam f g * cz G15 = -block fam f g := by
  rw [block_decomp]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, pattern_odd_c, smul_neg]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun x _ => by abel)

/-- **No nonzero g-invariant A2 block.** -/
theorem block_invariant_zero (fam : Fin 4 → Family) (f g : Fin 3)
    (h : cz G16 * block fam f g * cz G15 = block fam f g) : block fam f g = 0 := by
  rw [block_odd] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.neg_apply] at hij
  have : (2 : ℂ) * block fam f g i j = 0 := by linear_combination -hij
  simpa using this

end ToE.WNoGo
