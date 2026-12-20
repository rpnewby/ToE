import AdjointStability
import AmendedColourCharge
import Step8StructureConstants

/-!
# P17-2: colour × charge in the span of the native gauge generators

The twelve native gauge generators `G h = SM I (gen h)` are the sparse Gaussian-integer lists of the
native `Step8SparseTable.gens` (copied verbatim, with `Step8TableBridge`, `Step8TableInstance` and
`Step8StructureConstants`, from the native WORK tree; sha256 511ca206, d178add8, 5edfc3eb, c6e77b2e).
`Step8StructureConstants.bracket_sound` gives their brackets with the integer table `Cf`.

**Results.**
* `dE_01` … `dE_d2`: each of the nine integer generators of `HiggsStabiliser.L_decomp` is an exact
  complex combination of the native generators, `N • cz D = ∑ h, (x h + y h * I) • G h`, checked by
  the kernel on integer real and imaginary parts (coefficients from
  `WORK/p17-2-source-binding-20261220/colour_charge_coefficients.py`).
* `L_in_span`: for `X` in the anti-Hermitian colour × charge algebra (`InStab X`, `Xᴴ = -X`),
  `L X = ∑ h, (yv X h : ℂ) • G h` with real coefficients `yv X`.
* `colour_charge_normalises`: for such `X` and `ρ = exp (L X)`, every native generator satisfies
  `ρ * G a * ρᴴ = ∑ b, (O a b : ℂ) • G b` with a real matrix `O`: the real-normalisation hypothesis
  of `A2GrassmannBinding.native_dir_normalises` (9 December gap (i)) holds for colour × charge.

Classification: exact. Premises: none beyond the copied native definitions.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

open Matrix

namespace ToE.NativeColourCharge

open ToE.HiggsStabiliser Step8TableBridge Step8SparseTable Step8TableInstance Step8StructureConstants

/-- The native gauge generators as complex matrices. -/
def G (h : Fin 12) : Matrix (Fin 15) (Fin 15) ℂ := SM Complex.I (gen h.val)

/-- Integer real and imaginary parts. -/
def Gre (h : Fin 12) : Matrix (Fin 15) (Fin 15) ℤ := fun i j => vre (gen h.val) i j
def Gim (h : Fin 12) : Matrix (Fin 15) (Fin 15) ℤ := fun i j => vim (gen h.val) i j

theorem G_apply (h : Fin 12) (i j : Fin 15) :
    G h i j = (Gre h i j : ℂ) + (Gim h i j : ℂ) * Complex.I := by
  simp only [G, SM, sum_entry_apply, toR, Gre, Gim]

/-- Lifting an integer certificate to a complex identity. -/
theorem lift (D : Matrix (Fin 15) (Fin 15) ℤ) (N : ℤ) (x y : Fin 12 → ℤ)
    (hre : N • D = ∑ h, (x h • Gre h - y h • Gim h))
    (him : ∑ h, (x h • Gim h + y h • Gre h) = 0) :
    (N : ℂ) • cz D = ∑ h, ((x h : ℂ) + (y h : ℂ) * Complex.I) • G h := by
  ext i j
  have e1 := congrFun (congrFun hre i) j
  have e2 := congrFun (congrFun him i) j
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.add_apply,
    smul_eq_mul, Matrix.zero_apply] at e1 e2
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, cz, Matrix.map_apply, G_apply]
  have key : ∑ h, ((x h : ℂ) + (y h : ℂ) * Complex.I) *
      ((Gre h i j : ℂ) + (Gim h i j : ℂ) * Complex.I) =
      ((∑ h, (x h * Gre h i j - y h * Gim h i j) : ℤ) : ℂ) +
        ((∑ h, (x h * Gim h i j + y h * Gre h i j) : ℤ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    linear_combination (↑(y h) * ↑(Gim h i j) : ℂ) * Complex.I_sq
  rw [key, ← e1, e2]
  push_cast
  ring

/-! ## The nine certificates (kernel `decide` on integer matrices) -/

def v (l : List ℤ) : Fin 12 → ℤ := fun h => l.getD h.val 0

theorem cert01 : (2 : ℤ) • dE 0 1 = ∑ h, (v [0,1] h • Gre h - v [-1,0] h • Gim h) ∧
    ∑ h, (v [0,1] h • Gim h + v [-1,0] h • Gre h) = 0 := by decide +kernel
theorem cert10 : (2 : ℤ) • dE 1 0 = ∑ h, (v [0,-1] h • Gre h - v [-1,0] h • Gim h) ∧
    ∑ h, (v [0,-1] h • Gim h + v [-1,0] h • Gre h) = 0 := by decide +kernel
theorem cert02 : (2 : ℤ) • dE 0 2 = ∑ h, (v [0,0,0,1] h • Gre h - v [0,0,-1,0] h • Gim h) ∧
    ∑ h, (v [0,0,0,1] h • Gim h + v [0,0,-1,0] h • Gre h) = 0 := by decide +kernel
theorem cert20 : (2 : ℤ) • dE 2 0 = ∑ h, (v [0,0,0,-1] h • Gre h - v [0,0,-1,0] h • Gim h) ∧
    ∑ h, (v [0,0,0,-1] h • Gim h + v [0,0,-1,0] h • Gre h) = 0 := by decide +kernel
theorem cert12 : (2 : ℤ) • dE 1 2 = ∑ h, (v [0,0,0,0,0,1] h • Gre h - v [0,0,0,0,-1,0] h • Gim h) ∧
    ∑ h, (v [0,0,0,0,0,1] h • Gim h + v [0,0,0,0,-1,0] h • Gre h) = 0 := by decide +kernel
theorem cert21 : (2 : ℤ) • dE 2 1 = ∑ h, (v [0,0,0,0,0,-1] h • Gre h - v [0,0,0,0,-1,0] h • Gim h) ∧
    ∑ h, (v [0,0,0,0,0,-1] h • Gim h + v [0,0,0,0,-1,0] h • Gre h) = 0 := by decide +kernel
theorem certd0 : (6 : ℤ) • (dE 0 0 - dE 4 4) =
      ∑ h, (v [] h • Gre h - v [0,0,0,0,0,0,-3,-1,0,0,-3,-1] h • Gim h) ∧
    ∑ h, (v [] h • Gim h + v [0,0,0,0,0,0,-3,-1,0,0,-3,-1] h • Gre h) = 0 := by decide +kernel
theorem certd1 : (6 : ℤ) • (dE 1 1 - dE 4 4) =
      ∑ h, (v [] h • Gre h - v [0,0,0,0,0,0,3,-1,0,0,-3,-1] h • Gim h) ∧
    ∑ h, (v [] h • Gim h + v [0,0,0,0,0,0,3,-1,0,0,-3,-1] h • Gre h) = 0 := by decide +kernel
theorem certd2 : (6 : ℤ) • (dE 2 2 - dE 4 4) =
      ∑ h, (v [] h • Gre h - v [0,0,0,0,0,0,0,2,0,0,-3,-1] h • Gim h) ∧
    ∑ h, (v [] h • Gim h + v [0,0,0,0,0,0,0,2,0,0,-3,-1] h • Gre h) = 0 := by decide +kernel

/-! ## Complex forms of the nine identities -/

theorem cz_of_cert {D : Matrix (Fin 15) (Fin 15) ℤ} {N : ℤ} (hN : N ≠ 0) {x y : Fin 12 → ℤ}
    (h : N • D = ∑ h, (x h • Gre h - y h • Gim h) ∧ ∑ h, (x h • Gim h + y h • Gre h) = 0) :
    cz D = ∑ h, (((x h : ℂ) + (y h : ℂ) * Complex.I) / N) • G h := by
  have e := lift D N x y h.1 h.2
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have : cz D = (N : ℂ)⁻¹ • ((N : ℂ) • cz D) := by rw [smul_smul, inv_mul_cancel₀ hN', one_smul]
  rw [this, e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [smul_smul, div_eq_inv_mul]

/-- The real coefficients of `L X` in the native generators. -/
def yv (X : Matrix (Fin 5) (Fin 5) ℂ) : Fin 12 → ℝ := fun h =>
  [(X 0 1).im, (X 0 1).re, (X 0 2).im, (X 0 2).re, (X 1 2).im, (X 1 2).re,
    ((X 0 0).im - (X 1 1).im) / 2, ((X 0 0).im + (X 1 1).im - 2 * (X 2 2).im) / 6, 0, 0,
    ((X 0 0).im + (X 1 1).im + (X 2 2).im) / 2, ((X 0 0).im + (X 1 1).im + (X 2 2).im) / 6].getD h.val 0

/-- **Colour × charge lies in the real span of the native generators.** -/
theorem L_in_span (X : Matrix (Fin 5) (Fin 5) ℂ) (hS : InStab X) (hX : Xᴴ = -X) :
    L X = ∑ h, ((yv X h : ℝ) : ℂ) • G h := by
  have ah : ∀ i j, star (X j i) = - X i j := fun i j => by
    have := congrFun (congrFun hX i) j; simpa [Matrix.conjTranspose_apply] using this
  have r10 : X 1 0 = -(starRingEnd ℂ) (X 0 1) := by
    have h := ah 1 0; simp only [Complex.star_def] at h; rw [h]; ring
  have r20 : X 2 0 = -(starRingEnd ℂ) (X 0 2) := by
    have h := ah 2 0; simp only [Complex.star_def] at h; rw [h]; ring
  have r21 : X 2 1 = -(starRingEnd ℂ) (X 1 2) := by
    have h := ah 2 1; simp only [Complex.star_def] at h; rw [h]; ring
  have d : ∀ k, (X k k).re = 0 := fun k => by
    have := congrArg Complex.re (ah k k); simp at this; linarith
  rw [L_decomp X hS, cz_of_cert (by norm_num) cert01, cz_of_cert (by norm_num) cert02,
    cz_of_cert (by norm_num) cert10, cz_of_cert (by norm_num) cert12,
    cz_of_cert (by norm_num) cert20, cz_of_cert (by norm_num) cert21,
    cz_of_cert (by norm_num) certd0, cz_of_cert (by norm_num) certd1,
    cz_of_cert (by norm_num) certd2]
  simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1
  rw [r10, r20, r21]
  have d0 := d 0; have d1 := d 1; have d2 := d 2
  fin_cases h <;>
    simp [v, yv] <;>
    apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, d0, d1, d2] <;>
    ring

/-- `L` commutes with negation. -/
theorem L_neg (X : Matrix (Fin 5) (Fin 5) ℂ) : L (-X) = - L X := by
  simp [L, Finset.sum_neg_distrib, neg_smul]

/-- **Real normalisation for colour × charge.** For `X` in the anti-Hermitian colour × charge
algebra and `ρ = exp (L X)`, conjugation by `ρ` keeps the real span of the native generators
stable, with a real matrix. -/
theorem colour_charge_normalises (X : Matrix (Fin 5) (Fin 5) ℂ) (hS : InStab X) (hX : Xᴴ = -X) :
    ∃ O : Matrix (Fin 12) (Fin 12) ℝ, ∀ a,
      NormedSpace.exp (L X) * G a * (NormedSpace.exp (L X))ᴴ = ∑ b, ((O a b : ℝ) : ℂ) • G b := by
  have hC : ∀ a b, G a * G b - G b * G a =
      ∑ c, (((Cf a.val b.val c.val : ℤ) : ℝ) : ℂ) • G c := by
    intro a b
    have := bracket_sound Complex.I Complex.I_mul_I a b
    simp only [G]
    rw [this]
    refine Finset.sum_congr rfl fun c _ => ?_
    push_cast; rfl
  have hstar : (NormedSpace.exp (L X))ᴴ = NormedSpace.exp (-(L X)) := by
    rw [← Matrix.exp_conjTranspose, ToE.AmendedColourCharge.L_conjTranspose, hX, L_neg]
  choose O hO using fun a => ToE.AdjointStability.span_adjoint_stable G
    (fun a b c => ((Cf a.val b.val c.val : ℤ) : ℝ)) hC (yv X) a
  refine ⟨fun a b => O a b, fun a => ?_⟩
  rw [hstar, L_in_span X hS hX]
  exact hO a

end ToE.NativeColourCharge
