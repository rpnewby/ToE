import Mathlib
import Remaining

/-!
# Every quartic polynomial on the native scalar comes from a 4-linear form

`Remaining.quartic_schur` classifies the native-invariant quartics, but it takes the quartic in
the form `φ ↦ B(φ, φ, φ, φ)` for a real 4-linear form `B`. This file removes that assumption.

* `coord`: the ten real coordinates of the native scalar `NScalar = ℂ² × ℂ³ ≅ ℝ¹⁰` (real and
  imaginary parts of the two doublet entries and the three dynamical entries). Each is a real
  linear functional, and together they determine the scalar (`coord_injective`).
* `polyEval p φ`: the value at `φ` of a real polynomial `p` in ten variables, read in these
  coordinates.
* `monoForm w`: for a word `w` of four coordinate indices, the 4-linear form that multiplies the
  `w j`-th coordinate of the `j`-th argument over `j`. Its diagonal is the monomial
  `x_{w 0} x_{w 1} x_{w 2} x_{w 3}`.
* `exists_multilinear_of_homogeneous`: **every homogeneous polynomial of degree four in the ten
  coordinates is the diagonal `φ ↦ B(φ, φ, φ, φ)` of a real 4-linear form `B`.** The form is
  built monomial by monomial (each monomial of degree four is written as a word of four indices)
  and extended linearly over the support of the polynomial.
* `quartic_schur_poly`: **every homogeneous quartic polynomial on the native scalar that is
  invariant under `S(U(2) × U(1)³)` equals `Σ L_kl n_k n_l` in the four native norms, with `L`
  symmetric.** It follows from the previous result and `Remaining.quartic_schur`.
  `quartic_schur_poly_full` is the same statement under the whole native group.
-/

namespace ToE.QuarticPolar

open ToE.NativeScalar MvPolynomial

/-- The ten real coordinates of the native scalar. -/
noncomputable def coord : Fin 10 → NScalar →ₗ[ℝ] ℝ :=
  ![Complex.reLm ∘ₗ LinearMap.proj 0 ∘ₗ LinearMap.fst ℝ _ _,
    Complex.imLm ∘ₗ LinearMap.proj 0 ∘ₗ LinearMap.fst ℝ _ _,
    Complex.reLm ∘ₗ LinearMap.proj 1 ∘ₗ LinearMap.fst ℝ _ _,
    Complex.imLm ∘ₗ LinearMap.proj 1 ∘ₗ LinearMap.fst ℝ _ _,
    Complex.reLm ∘ₗ LinearMap.proj 0 ∘ₗ LinearMap.snd ℝ _ _,
    Complex.imLm ∘ₗ LinearMap.proj 0 ∘ₗ LinearMap.snd ℝ _ _,
    Complex.reLm ∘ₗ LinearMap.proj 1 ∘ₗ LinearMap.snd ℝ _ _,
    Complex.imLm ∘ₗ LinearMap.proj 1 ∘ₗ LinearMap.snd ℝ _ _,
    Complex.reLm ∘ₗ LinearMap.proj 2 ∘ₗ LinearMap.snd ℝ _ _,
    Complex.imLm ∘ₗ LinearMap.proj 2 ∘ₗ LinearMap.snd ℝ _ _]

/-- The ten coordinates determine the scalar. -/
theorem coord_injective : Function.Injective fun φ : NScalar => fun i => coord i φ := by
  intro φ ψ h
  have e : ∀ i, coord i φ = coord i ψ := fun i => congrFun h i
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  have e5 := e 5; have e6 := e 6; have e7 := e 7; have e8 := e 8; have e9 := e 9
  simp [coord] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · fin_cases k <;> exact Complex.ext (by simpa) (by simpa)
  · fin_cases k <;> exact Complex.ext (by simpa) (by simpa)

/-- A real polynomial in ten variables, evaluated in the coordinates of the scalar. -/
noncomputable def polyEval (p : MvPolynomial (Fin 10) ℝ) (φ : NScalar) : ℝ :=
  eval (fun i => coord i φ) p

/-- The 4-linear form of a word of four coordinate indices: the product over `j` of the
`w j`-th coordinate of the `j`-th argument. -/
noncomputable def monoForm (w : Fin 4 → Fin 10) : MultilinearMap ℝ (fun _ : Fin 4 => NScalar) ℝ :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin 4) ℝ).compLinearMap fun j => coord (w j)

theorem monoForm_apply (w : Fin 4 → Fin 10) (v : Fin 4 → NScalar) :
    monoForm w v = ∏ j, coord (w j) (v j) := by
  simp [monoForm]

/-- The word of a monomial exponent: its multiset of indices, listed. -/
noncomputable def word (d : Fin 10 →₀ ℕ) : Fin 4 → Fin 10 :=
  fun j => d.toMultiset.toList.getD j 0

theorem prod_getD_four (g : Fin 10 → ℝ) (l : List (Fin 10)) (hl : l.length = 4) :
    ∏ j : Fin 4, g (l.getD j 0) = (l.map g).prod := by
  obtain ⟨a, b, c, e, rfl⟩ := List.length_eq_four.1 hl
  simp [Fin.prod_univ_four, mul_assoc]

/-- On the diagonal, the form of the word of `d` is the monomial `x^d`, when `d` has degree 4. -/
theorem monoForm_word (d : Fin 10 →₀ ℕ) (hd : d.degree = 4) (φ : NScalar) :
    monoForm (word d) (fun _ => φ) = d.prod fun i e => coord i φ ^ e := by
  classical
  have hcard : d.toMultiset.toList.length = 4 := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset, ← hd]; rfl
  rw [monoForm_apply]
  simp only [word]
  rw [prod_getD_four (fun i => coord i φ) _ hcard, ← Multiset.prod_coe, ← Multiset.map_coe,
    Multiset.coe_toList, Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
  simp only [Finsupp.count_toMultiset]
  rfl

/-- **Polarisation, coordinate form.** Every homogeneous polynomial of degree four in the ten
real coordinates of the native scalar is the diagonal of a real 4-linear form. -/
theorem exists_multilinear_of_homogeneous (p : MvPolynomial (Fin 10) ℝ) (hp : p.IsHomogeneous 4) :
    ∃ B : MultilinearMap ℝ (fun _ : Fin 4 => NScalar) ℝ, ∀ φ, polyEval p φ = B (fun _ => φ) := by
  refine ⟨∑ d ∈ p.support, p.coeff d • monoForm (word d), fun φ => ?_⟩
  conv_lhs => rw [polyEval, p.as_sum]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d.degree = 4 := by
    have := hp (mem_support_iff.1 hd)
    rw [Finsupp.degree_eq_weight_one]; exact this
  rw [eval_monomial, smul_apply, monoForm_word d hdeg, smul_eq_mul]

/-- **The quartic Schur step for polynomials.** A homogeneous quartic polynomial on the native
scalar, read in its ten real coordinates, that is invariant under `S(U(2) × U(1)³)` equals
`Σ L_kl n_k n_l` in the four native norms, with `L` symmetric. -/
theorem quartic_schur_poly (p : MvPolynomial (Fin 10) ℝ) (hp : p.IsHomogeneous 4)
    (hinv : InvNat1 (polyEval p)) :
    ∃ L : Fin 4 → Fin 4 → ℝ, Sym L ∧ ∀ φ, polyEval p φ = quad L (norms φ) := by
  obtain ⟨B, hB⟩ := exists_multilinear_of_homogeneous p hp
  have hfun : polyEval p = fun φ => B (fun _ => φ) := funext hB
  rw [hfun] at hinv ⊢
  exact ToE.Remaining.quartic_schur B hinv

/-- The same under the whole native group `U(2) × U(1)³`. -/
theorem quartic_schur_poly_full (p : MvPolynomial (Fin 10) ℝ) (hp : p.IsHomogeneous 4)
    (hinv : InvNat (polyEval p)) :
    ∃ L : Fin 4 → Fin 4 → ℝ, Sym L ∧ ∀ φ, polyEval p φ = quad L (norms φ) :=
  quartic_schur_poly p hp fun g _ => hinv g

end ToE.QuarticPolar
