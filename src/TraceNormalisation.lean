import NewLaws
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.GroupTheory.Perm.Basic

/-!
# Law L14: one invariant coupling metric (premise P3)

**L14.** The gauge kinetic terms are weighted by a single bilinear form on the unified gauge
algebra, invariant under conjugation by the unified group. The unified group of the earlier laws
is SU(5) on the five modes. For every permutation σ the signed matrix sign(σ)·P(σ) is orthogonal
with determinant 1, so lies in SO(5) ⊂ SU(5), and conjugating by it is conjugating by P(σ)
(`signed_perm_in_SO5`). So the form is invariant under conjugation by every permutation matrix.
This file uses only that consequence, on rational diagonal (Cartan) matrices.

What is proved here (Lean):

* `signed_perm_in_SO5`: sign(σ)·P(σ) has determinant 1, is orthogonal, and conjugates as P(σ).
* `conj_perm_diagonal`: conjugating `diagonal x` by the permutation matrix of σ permutes the
  entries of x.
* `perm_invariant_cartan`: a bilinear form on 5 × 5 matrices invariant under conjugation by
  permutation matrices is, on traceless diagonal matrices, a fixed multiple κ of `Σ xᵢ yᵢ`. This is
  the step that turns L14 into the equal-trace normalisation of P3. Positive kinetic terms need
  κ > 0.
* `trB_invariant`, `trB_cartan`: non-vacuity. The trace form tr(XY) satisfies the hypothesis,
  with κ = 1.
* `hypercharge_from_higgs`, `hyper_annihilates_higgs`: in a world satisfying the laws, T₃ + μ m
  annihilates the Higgs vacuum component exactly when μ = 1/(2b), so Y = m/(2b) is fixed by the
  Higgs charge h = b of L8.
* `trace_ratio`: for every world satisfying the laws, Σ T₃² / Σ Y² = 3/5 on the five modes.
* `even_sector_square`, `even_ratio_eq`: on the even occupation sector (the 16) the trace of the
  square of a traceless charge is four times its trace on the modes, so the ratio is the same on
  the modes and on the 16.
* `weak_angle_L14`: for every world satisfying the laws, c² = 3/5 gives c²/(1 + c²) = 3/8.
* `split_form_invariant`, `split_form_angle`: novelty. The form κ·(support) + (dynamical) is
  invariant under the permutations preserving the support/dynamical split (the Weyl group of
  S(U3 × U2) on the Cartan); it is the Cartan restriction of the Ad-invariant form κ tr₂ + tr₃
  (cited). With κ = 2 it gives sin²θ = 3/7. The split group's invariant forms have independent
  constants per factor, so they leave sin²θ wholly free; 3/7 is one instance. Anomaly freedom does
  not fix the scale either, being homogeneous (`anomaly_scale`).
* `law14_consistent`: the trace form satisfies L14's invariance with κ = 1, `smWorld` satisfies
  the laws, and it gives 3/8.

Cited, not formalised: SO(5) ⊂ SU(5); Q = T₃ + Y with unit coefficient on T₃ as the definition of
θ; g′/g = c with c² = B(T₃, T₃)/B(Y, Y) from one kinetic metric, hence sin²θ = c²/(1 + c²); the
placement of the SU(2) T₃ on the support modes 0 and 2 with standard normalisation; the
Ad-invariant extension of the split form; and the real case, where the same argument applies with ℝ
in place of ℚ.

Falsifier: sin²θ ≠ 3/8 where the couplings unify. Testing it needs the running between the
unification scale and measured scales, which depends on the content left open by P8, so L14 is at
present only as testable as L11. If the couplings never meet, L14 is untested rather than
refuted. And 3/8 is shared by every simple unified group containing this SU(5) embedding (SO(10),
E6), so a confirmation would not single out SU(5).
-/

namespace ToE.TraceNormalisation

open Matrix Finset ToE.NewLaws

/-! ## Permutation invariance forces the trace form -/

/-- The permutation matrix of σ, as a rational matrix. -/
abbrev P (σ : Equiv.Perm (Fin 5)) : Matrix (Fin 5) (Fin 5) ℚ := σ.permMatrix ℚ

theorem conj_perm_diagonal (σ : Equiv.Perm (Fin 5)) (x : Fin 5 → ℚ) :
    P σ * diagonal x * (P σ)ᵀ = diagonal (fun i => x (σ i)) := by
  ext i j
  simp only [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, mul_apply,
    PEquiv.toMatrix_apply, diagonal_apply, transpose_apply]
  simp [Finset.sum_ite_eq', eq_comm]
  by_cases h : i = j
  · subst h; simp
  · have : σ i ≠ σ j := fun e => h (σ.injective e)
    simp [h, this]

/-- The signed permutation matrix sign(σ)·P(σ) has determinant 1 and is orthogonal, so it lies
in SO(5) ⊂ SU(5); conjugation by it equals conjugation by P(σ). -/
theorem signed_perm_in_SO5 (σ : Equiv.Perm (Fin 5)) :
    let Q := ((Equiv.Perm.sign σ : ℤ) : ℚ) • P σ
    Q.det = 1 ∧ Q * Qᵀ = 1 ∧ ∀ X, Q * X * Qᵀ = P σ * X * (P σ)ᵀ := by
  intro Q
  have hs : ((Equiv.Perm.sign σ : ℤ) : ℚ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hPP : P σ * (P σ)ᵀ = 1 := by
    have h := conj_perm_diagonal σ (fun _ => 1)
    simpa [diagonal_one] using h
  refine ⟨?_, ?_, fun X => ?_⟩
  · simp only [Q, det_smul, Fintype.card_fin, P, Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · simp [h]; norm_num
  · simp only [Q, transpose_smul, smul_mul_smul_comm, hPP, ← pow_two, hs, one_smul]
  · simp only [Q, transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two, hs,
      one_smul, Matrix.mul_assoc]

/-- A permutation sending 0 to i and 1 to j, for i ≠ j. -/
theorem exists_perm (i j : Fin 5) (hij : i ≠ j) : ∃ σ : Equiv.Perm (Fin 5), σ 0 = i ∧ σ 1 = j := by
  refine ⟨Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i j), ?_, ?_⟩
  · have hk : Equiv.swap 0 i j ≠ 0 := by
      intro e
      have := congrArg (Equiv.swap 0 i) e
      rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      exact hij this.symm
    simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hk.symm, Equiv.swap_apply_left]
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

/-- The coefficient matrix of a form on diagonal matrices is constant on and off the diagonal
when the form is permutation invariant. -/
theorem perm_invariant_entries (M : Fin 5 → Fin 5 → ℚ)
    (hM : ∀ σ : Equiv.Perm (Fin 5), ∀ i j, M (σ i) (σ j) = M i j) (i j : Fin 5) :
    M i j = if i = j then M 0 0 else M 0 1 := by
  split_ifs with h
  · subst h
    have := hM (Equiv.swap 0 i) 0 0
    simpa using this
  · obtain ⟨σ, h0, h1⟩ := exists_perm i j h
    have := hM σ 0 1
    rwa [h0, h1] at this

/-- On traceless vectors a permutation-invariant bilinear form is a multiple of `Σ xᵢ yᵢ`. -/
theorem perm_invariant_traceless (M : Fin 5 → Fin 5 → ℚ)
    (hM : ∀ σ : Equiv.Perm (Fin 5), ∀ i j, M (σ i) (σ j) = M i j)
    (x y : Fin 5 → ℚ) (hx : ∑ i, x i = 0) :
    ∑ i, ∑ j, x i * M i j * y j = (M 0 0 - M 0 1) * ∑ i, x i * y i := by
  have hE := perm_invariant_entries M hM
  generalize M 0 0 = d at hE ⊢
  generalize M 0 1 = o at hE ⊢
  simp only [Fin.sum_univ_five] at hx ⊢
  simp only [hE]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  linear_combination (o * (y 0 + y 1 + y 2 + y 3 + y 4)) * hx

/-- **L14 to P3.** A bilinear form on 5 × 5 matrices invariant under conjugation by permutation
matrices equals, on traceless diagonal matrices, a fixed multiple of the trace form. -/
theorem perm_invariant_cartan (B : LinearMap.BilinForm ℚ (Matrix (Fin 5) (Fin 5) ℚ))
    (hB : ∀ σ : Equiv.Perm (Fin 5), ∀ X Y,
      B (P σ * X * (P σ)ᵀ) (P σ * Y * (P σ)ᵀ) = B X Y) :
    ∃ κ : ℚ, ∀ x y : Fin 5 → ℚ, ∑ i, x i = 0 →
      B (diagonal x) (diagonal y) = κ * ∑ i, x i * y i := by
  set M : Fin 5 → Fin 5 → ℚ := fun i j => B (diagonal (Pi.single i 1)) (diagonal (Pi.single j 1))
  have hdiag : ∀ x : Fin 5 → ℚ, diagonal x = ∑ i, x i • diagonal (Pi.single i 1) := by
    intro x; ext a b
    simp [diagonal_apply, Matrix.sum_apply, Pi.single_apply]
  have hexp : ∀ x y : Fin 5 → ℚ, B (diagonal x) (diagonal y) = ∑ i, ∑ j, x i * M i j * y j := by
    intro x y
    rw [hdiag x, hdiag y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, M,
      Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hM : ∀ σ : Equiv.Perm (Fin 5), ∀ i j, M (σ i) (σ j) = M i j := by
    intro σ i j
    have h := hB σ (diagonal (Pi.single (σ i) 1)) (diagonal (Pi.single (σ j) 1))
    rw [conj_perm_diagonal, conj_perm_diagonal] at h
    have e : ∀ k : Fin 5, (fun l => (Pi.single (σ k) (1 : ℚ) : Fin 5 → ℚ) (σ l)) =
        Pi.single k 1 := by
      intro k; funext l
      simp only [Pi.single_apply, σ.injective.eq_iff]
    rw [e, e] at h
    exact h.symm
  exact ⟨M 0 0 - M 0 1, fun x y hx => by rw [hexp]; exact perm_invariant_traceless M hM x y hx⟩

/-- The trace form tr(XY) as a bilinear form on 5 × 5 matrices. -/
def trB : LinearMap.BilinForm ℚ (Matrix (Fin 5) (Fin 5) ℚ) :=
  LinearMap.mk₂ ℚ (fun X Y => trace (X * Y))
    (fun X X' Y => by rw [Matrix.add_mul, trace_add])
    (fun c X Y => by rw [Matrix.smul_mul, trace_smul, smul_eq_mul])
    (fun X Y Y' => by rw [Matrix.mul_add, trace_add])
    (fun c X Y => by rw [Matrix.mul_smul, trace_smul, smul_eq_mul])

/-- Non-vacuity: the trace form satisfies the hypothesis of `perm_invariant_cartan`. -/
theorem trB_invariant (σ : Equiv.Perm (Fin 5)) (X Y : Matrix (Fin 5) (Fin 5) ℚ) :
    trB (P σ * X * (P σ)ᵀ) (P σ * Y * (P σ)ᵀ) = trB X Y := by
  have hPP : P σ * (P σ)ᵀ = 1 := by
    have h := conj_perm_diagonal σ (fun _ => 1)
    simpa [diagonal_one] using h
  have hPtP : (P σ)ᵀ * P σ = 1 := mul_eq_one_comm.mp hPP
  simp only [trB, LinearMap.mk₂_apply]
  have e : P σ * X * (P σ)ᵀ * (P σ * Y * (P σ)ᵀ) = P σ * (X * Y * (P σ)ᵀ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P σ)ᵀ (P σ), hPtP, Matrix.one_mul]
  rw [e, trace_mul_comm, Matrix.mul_assoc, hPtP, Matrix.mul_one]

/-- For the trace form the constant κ of `perm_invariant_cartan` is 1, so positive. -/
theorem trB_cartan (x y : Fin 5 → ℚ) : trB (diagonal x) (diagonal y) = ∑ i, x i * y i := by
  simp [trB, trace]

/-! ## The physical hypercharge is fixed by the Higgs -/

/-- T₃ on the modes: the support modes 0 and 2 form the doublet. -/
def t3 : Fin 5 → ℚ := ![1/2, 0, -1/2, 0, 0]

/-- The physical hypercharge of a world: mode charge over 2b. -/
def hyper (W : World) : Fin 5 → ℚ := fun i => ToE.NewLaws.modeCharge W i / (2 * W.b)

/-- In a world satisfying the laws the Higgs carries mode charge h = b (L8, `laws_imply`); its
lower doublet component, the support mode 2, has T₃ = −½. The combination T₃ + μ m (charge
Q = T₃ + Y, unit coefficient on T₃ by the cited definition of θ) annihilates that component exactly
when μ = 1/(2b), which is `hyper`. Taking the upper component instead flips the sign of T₃ there,
leaving every square unchanged. -/
theorem hypercharge_from_higgs (W : World) (hL : ToE.NewLaws.Laws W) (μ : ℚ) :
    t3 2 + μ * W.h = 0 ↔ μ = 1 / (2 * W.b) := by
  obtain ⟨hab, hh, -⟩ := ToE.NewLaws.laws_imply W hL
  have hb : (W.b : ℚ) ≠ 0 := by rcases hab with ⟨-, hb⟩ | ⟨-, hb⟩ <;> simp [hb]
  rw [hh]
  simp only [t3]
  constructor
  · intro h; field_simp; norm_num at h; linarith
  · rintro rfl; field_simp; norm_num

theorem hyper_annihilates_higgs (W : World) (hL : ToE.NewLaws.Laws W) :
    t3 2 + hyper W 2 = 0 := by
  have := (hypercharge_from_higgs W hL (1 / (2 * W.b))).2 rfl
  obtain ⟨-, hh, -⟩ := ToE.NewLaws.laws_imply W hL
  simp only [hyper, ToE.NewLaws.modeCharge]
  rw [hh] at this
  simpa [div_eq_mul_inv, mul_comm] using this

theorem trace_ratio (W : World) (hL : ToE.NewLaws.Laws W) :
    (∑ i, t3 i ^ 2) / (∑ i, hyper W i ^ 2) = 3 / 5 := by
  obtain ⟨hab, -⟩ := ToE.NewLaws.laws_imply W hL
  simp only [Fin.sum_univ_five, hyper, ToE.NewLaws.modeCharge, t3]
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb] <;> norm_num

/-! ## The ratio does not depend on the representation -/

theorem even_sector_square (y : Fin 5 → ℚ) :
    ∑ S ∈ ToE.FockMatter.evenSubsets, (∑ i ∈ S, y i) ^ 2 =
      4 * (y 0^2 + y 1^2 + y 2^2 + y 3^2 + y 4^2) + 4 * (y 0 + y 1 + y 2 + y 3 + y 4)^2 := by
  rw [ToE.FockMatter.even_explicit]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Finset.sum_empty]
  simp only [Finset.sum_singleton]
  have e : (∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 5)), y i) = y 0 + y 1 + y 2 + y 3 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  rw [e]; ring

/-- For traceless charges the even-sector trace of the square is four times the mode trace. -/
theorem even_traceless (y : Fin 5 → ℚ) (h : ∑ i, y i = 0) :
    ∑ S ∈ ToE.FockMatter.evenSubsets, (∑ i ∈ S, y i) ^ 2 = 4 * ∑ i, y i ^ 2 := by
  rw [even_sector_square]
  simp only [Fin.sum_univ_five] at h ⊢
  rw [h]; ring

theorem even_ratio_eq (W : World) (hL : ToE.NewLaws.Laws W) :
    (∑ S ∈ ToE.FockMatter.evenSubsets, (∑ i ∈ S, t3 i) ^ 2) /
      (∑ S ∈ ToE.FockMatter.evenSubsets, (∑ i ∈ S, hyper W i) ^ 2) = 3 / 5 := by
  have ht : ∑ i, t3 i = 0 := by simp [Fin.sum_univ_five, t3]; norm_num
  have hy : ∑ i, hyper W i = 0 := by
    obtain ⟨hab, -⟩ := ToE.NewLaws.laws_imply W hL
    simp only [Fin.sum_univ_five, hyper, ToE.NewLaws.modeCharge]
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb] <;> norm_num
  rw [even_traceless _ ht, even_traceless _ hy, mul_div_mul_left _ _ (by norm_num : (4:ℚ) ≠ 0)]
  exact trace_ratio W hL

/-! ## The weak angle -/

/-- For every world satisfying the laws, c² = Σ T₃² / Σ Y² gives c²/(1 + c²) = 3/8. The relation
sin²θ = c²/(1 + c²), from one kinetic metric (g′ = c g at unification), is cited. -/
theorem weak_angle_L14 (W : World) (hL : ToE.NewLaws.Laws W) :
    let c2 := (∑ i, t3 i ^ 2) / (∑ i, hyper W i ^ 2)
    c2 / (1 + c2) = 3 / 8 := by
  intro c2
  have : c2 = 3 / 5 := trace_ratio W hL
  rw [this]; norm_num

/-! ## Novelty: the split group and anomaly freedom do not fix the normalisation -/

/-- Weight κ on the support modes, 1 on the dynamical modes. -/
def splitForm (κ : ℚ) (x y : Fin 5 → ℚ) : ℚ :=
  κ * (x 0 * y 0 + x 2 * y 2) + (x 1 * y 1 + x 3 * y 3 + x 4 * y 4)

/-- `splitForm` is invariant under every permutation preserving the support set {0, 2}. -/
theorem split_form_invariant (κ : ℚ) (σ : Equiv.Perm (Fin 5))
    (hσ : ∀ i, σ i = 0 ∨ σ i = 2 ↔ i = 0 ∨ i = 2) (x y : Fin 5 → ℚ) :
    splitForm κ (fun i => x (σ i)) (fun i => y (σ i)) = splitForm κ x y := by
  have key : ∀ f : Fin 5 → ℚ,
      f (σ 0) + f (σ 2) = f 0 + f 2 ∧ f (σ 1) + f (σ 3) + f (σ 4) = f 1 + f 3 + f 4 := by
    intro f
    have hsum : ∑ i, f (σ i) = ∑ i, f i := Equiv.sum_comp σ f
    simp only [Fin.sum_univ_five] at hsum
    have h0 := (hσ 0).2 (Or.inl rfl)
    have h2 := (hσ 2).2 (Or.inr rfl)
    have h02 : f (σ 0) + f (σ 2) = f 0 + f 2 := by
      rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2
      · exact absurd (σ.injective (h0.trans h2.symm)) (by decide)
      · rw [h0, h2]
      · rw [h0, h2]; ring
      · exact absurd (σ.injective (h0.trans h2.symm)) (by decide)
    exact ⟨h02, by linarith⟩
  have hx := key (fun i => x i * y i)
  simp only [splitForm]
  rw [hx.1, hx.2]

/-- The split-invariant form with κ = 2 gives sin²θ = 3/7, not 3/8. -/
theorem split_form_angle :
    let ty : Fin 5 → ℚ := ![1/2, -1/3, 1/2, -1/3, -1/3]
    let c2 := splitForm 2 t3 t3 / splitForm 2 ty ty
    c2 / (1 + c2) = 3 / 7 := by
  simp [splitForm, t3]; norm_num

/-- Anomaly freedom is homogeneous of degree three in the charge scale, so it cannot fix the
normalisation. -/
theorem anomaly_scale (y : Fin 5 → ℚ) (s : ℚ) :
    ∑ S ∈ ToE.FockMatter.evenSubsets, (∑ i ∈ S, s * y i) ^ 3 =
      s ^ 3 * ∑ S ∈ ToE.FockMatter.evenSubsets, (∑ i ∈ S, y i) ^ 3 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum]; ring

/-! ## Consistency -/

/-- The trace form satisfies L14's invariance with κ = 1, and the laws' model gives 3/8. -/
theorem law14_consistent :
    (∀ σ X Y, trB (P σ * X * (P σ)ᵀ) (P σ * Y * (P σ)ᵀ) = trB X Y) ∧
    (∀ x y : Fin 5 → ℚ, trB (diagonal x) (diagonal y) = 1 * ∑ i, x i * y i) ∧
    ToE.NewLaws.Laws ToE.NewLaws.smWorld ∧
    (let c2 := (∑ i, t3 i ^ 2) / (∑ i, hyper ToE.NewLaws.smWorld i ^ 2); c2 / (1 + c2) = 3 / 8) :=
  ⟨trB_invariant, fun x y => by rw [one_mul, trB_cartan], ToE.NewLaws.laws_consistent,
    weak_angle_L14 _ ToE.NewLaws.laws_consistent⟩

end ToE.TraceNormalisation
