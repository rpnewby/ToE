import Step8CorrectedRealSource
import A2RealSource

/-!
# Native replay: the admitted families have a nonzero skew part (19 December 2026)

Runs in the original import environment (`build_original_environment.py`). Uses only admitted
native facts: `R2QHFullAssemblyError.family_entry_error` (each exact principal-root entry is within
`11/10^15` of the stored frozen entry) and the stored up root `R2QHUpData.stored`.

* `up_entry_asymmetry`: the exact up principal root has `F 0 1 ≠ F 1 0`. Its stored entries have
  imaginary parts `−1278820348798809/2^54` and `639410174399405/2^53`, so the stored asymmetry is
  about `0.142`, far above twice the entry error.
* `admitted_skew_nonzero`: on the up matter pair (target 1, column state 8) and (target 9, column
  state 0), the admitted table minus its transpose is nonzero.
* `admitted_a2_ne_corrected`: so A2 differs from the chain-built corrected table there.
* `admitted_sources_differ`: and for every primitive and every `r ≠ 0` the A2-amended source differs
  from the chain-built corrected source.
-/

namespace ToE.A2SkewReplay

open ToE.R2QHFullAssemblyError

/-- The stored up-root entry `(0, 1)`, read off `R2QHUpData.stored` by `rfl`. -/
theorem frozen_up_01 : frozenFamilies 1 0 1 =
    ((((-1494499703827747 : ℝ) / 4503599627370496) + ((0 : ℝ) / 1) * Real.sqrt 3 : ℝ) : ℂ) +
      ((((-1278820348798809 : ℝ) / 18014398509481984) + ((0 : ℝ) / 1) * Real.sqrt 3 : ℝ) : ℂ) *
        Complex.I := rfl

/-- The stored up-root entry `(1, 0)`, read off `R2QHUpData.stored` by `rfl`. -/
theorem frozen_up_10 : frozenFamilies 1 1 0 =
    ((((-1494499703827747 : ℝ) / 4503599627370496) + ((0 : ℝ) / 1) * Real.sqrt 3 : ℝ) : ℂ) +
      ((((639410174399405 : ℝ) / 9007199254740992) + ((0 : ℝ) / 1) * Real.sqrt 3 : ℝ) : ℂ) *
        Complex.I := rfl

theorem frozen_up_im_01 : (frozenFamilies 1 0 1).im = -1278820348798809 / 18014398509481984 := by
  rw [frozen_up_01]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im]
  norm_num

theorem frozen_up_im_10 : (frozenFamilies 1 1 0).im = 639410174399405 / 9007199254740992 := by
  rw [frozen_up_10]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im]
  norm_num

/-- **The exact up principal root is not symmetric.** -/
theorem up_entry_asymmetry : exactFamilies 1 0 1 ≠ exactFamilies 1 1 0 := by
  intro h
  have e1 := family_entry_error 1 0 1
  have e2 := family_entry_error 1 1 0
  have d1 : deltaFamilies 1 0 1 = exactFamilies 1 0 1 - frozenFamilies 1 0 1 := rfl
  have d2 : deltaFamilies 1 1 0 = exactFamilies 1 1 0 - frozenFamilies 1 1 0 := rfl
  have key : frozenFamilies 1 0 1 - frozenFamilies 1 1 0 =
      deltaFamilies 1 1 0 - deltaFamilies 1 0 1 := by rw [d1, d2, h]; ring
  have him : (frozenFamilies 1 0 1 - frozenFamilies 1 1 0).im =
      (deltaFamilies 1 1 0 - deltaFamilies 1 0 1).im := by rw [key]
  rw [Complex.sub_im, Complex.sub_im, frozen_up_im_01, frozen_up_im_10] at him
  have b1 := Complex.abs_im_le_norm (deltaFamilies 1 1 0)
  have b2 := Complex.abs_im_le_norm (deltaFamilies 1 0 1)
  have a1 := abs_le.1 (b1.trans e2)
  have a2 := abs_le.1 (b2.trans e1)
  norm_num at him a1 a2
  linarith [a1.1, a1.2, a2.1, a2.2]

/-- **The admitted table has a nonzero skew part** on the up pair (1, 8) ↔ (9, 0). -/
theorem admitted_skew_nonzero :
    GM.P17Step8CorrectedRealSource.originalMatterTable (0, 1) (1, 8) -
        GM.P17Step8CorrectedRealSource.originalMatterTable (1, 9) (0, 0) ≠ 0 := by
  rw [GM.P17Step8CorrectedRealSource.originalMatterTable_eq,
    GM.P17Step8CorrectedRealSource.originalMatterTable_eq]
  simp only [ToE.R2QHTypedAssembly.source, ToE.R2QHTypedAssembly.sector,
    ToE.R2QHTypedAssembly.sign]
  norm_num
  intro h
  exact up_entry_asymmetry (by linear_combination -h)

theorem admitted_a2_ne_corrected :
    ToE.A2RealSource.a2MatterTable exactFamilies (0, (0 : Fin 15).succ) (1, 8) ≠
      GM.P17Step8CorrectedRealSource.correctedMatterTable (0, (0 : Fin 15).succ) (1, 8) := by
  intro h
  have hs := ToE.A2RealSource.a2_sub_corrected exactFamilies 0 1 0 8
  rw [show ToE.A2RealSource.correctedMatterTable exactFamilies =
      GM.P17Step8CorrectedRealSource.correctedMatterTable from rfl, h, sub_self,
    show ToE.A2RealSource.originalMatterTable exactFamilies =
      GM.P17Step8CorrectedRealSource.originalMatterTable from rfl] at hs
  have hne := admitted_skew_nonzero
  have hf : (if ToE.A2Assembly.forward (0 : Fin 15).succ then (1 : ℂ) else -1) ≠ 0 := by
    split_ifs <;> norm_num
  apply hne
  have := hs.symm
  rw [mul_div_assoc] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 hf
  · simpa using h1

/-- **For every primitive and every `r ≠ 0` the two sources differ.** -/
theorem admitted_sources_differ (P : ToE.A2RealSource.Full) {r : ℝ} (hr : r ≠ 0) :
    ToE.A2RealSource.amendedRealSource exactFamilies P r ≠
      ToE.A2RealSource.correctedRealSource exactFamilies P r := by
  intro h
  rw [ToE.A2RealSource.amended_sub_corrected] at h
  have hM := add_eq_left.1 h
  set D : ℂ := ToE.A2RealSource.a2MatterTable exactFamilies (0, (0 : Fin 15).succ) (1, 8) -
    ToE.A2RealSource.correctedMatterTable exactFamilies (0, (0 : Fin 15).succ) (1, 8) with hD
  have hentry : ToE.A2RealSource.flatten (fun x y => ToE.A2RealSource.spinAntisym x.1 y.1 *
      (ToE.A2RealSource.a2MatterTable exactFamilies x.2 y.2 -
        ToE.A2RealSource.correctedMatterTable exactFamilies x.2 y.2))
      (ToE.A2RealSource.rowEquiv (0, 0, (0 : Fin 15).succ))
      (ToE.A2RealSource.colEquiv (1, 1, 8)) = D := by
    simp only [ToE.A2RealSource.flatten, Equiv.symm_apply_apply, hD]
    simp [ToE.A2RealSource.spinAntisym]
  have hre := congrFun (congrFun hM (.inl (ToE.A2RealSource.rowEquiv (0, 0, (0 : Fin 15).succ))))
    (.inl (ToE.A2RealSource.colEquiv (1, 1, 8)))
  have him := congrFun (congrFun hM (.inl (ToE.A2RealSource.rowEquiv (0, 0, (0 : Fin 15).succ))))
    (.inr (ToE.A2RealSource.colEquiv (1, 1, 8)))
  simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    ToE.A2RealSource.realifyAntilinear, hentry] at hre him
  have h1 : D.re = 0 := (mul_eq_zero.1 hre).resolve_left hr
  have h2 : D.im = 0 := (mul_eq_zero.1 him).resolve_left hr
  have hD0 : D = 0 := Complex.ext h1 h2
  apply admitted_a2_ne_corrected
  have := sub_eq_zero.1 (hD ▸ hD0)
  exact this

end ToE.A2SkewReplay

#print axioms ToE.A2SkewReplay.up_entry_asymmetry
#print axioms ToE.A2SkewReplay.admitted_skew_nonzero
#print axioms ToE.A2SkewReplay.admitted_a2_ne_corrected
#print axioms ToE.A2SkewReplay.admitted_sources_differ
