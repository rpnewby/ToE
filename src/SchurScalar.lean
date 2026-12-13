import Mathlib
import NativeScalar
import CarrierContingency

/-!
# The Schur step for the native scalar, and five bosonic modes

`CarrierContingency` left two results unformalised. This file proves both.

## 1. The Schur step

`NativeScalar.invNat_iff_norms` says that a function of the scalar is invariant under the native
group exactly when it is *some* function of the four norms `n_s = ‖φ_supp‖²`, `n_R`, `n_C`,
`n_F`. It does not say that an invariant *quadratic form* is a *linear* combination of them.
That is the gap closed here.

The scalar space `NScalar = ℂ² × ℂ³` is read as a real vector space (dimension 10), and a
quadratic form is any Mathlib `QuadraticForm ℝ NScalar`. This is the most general real quadratic
form, including terms such as `Re(φ_E φ_R)` that are not Hermitian.

* `split_SD`, `split_D`: the group contains elements that flip the sign of the doublet, or of one
  dynamical mode, all with determinant one. A quadratic form unchanged by such a flip has no cross
  term between the flipped and unflipped parts (`split_of_flip`, via the polar form).
* `Q_support`, `Q_dyn`: on each part, transitivity (`NativeScalar.nat_transitive`) and
  homogeneity `Q(t x) = t² Q(x)` give `Q = n · Q(unit vector)`.
* `schur_step`: **every real quadratic form invariant under `S(U(2) × U(1)³)` equals
  `Σ c_k n_k`, with `c = coeffs Q` its values on the four unit vectors.** `schur_iff`,
  `schur_iff_full`: the same with or without the determinant condition, as an iff.
  `schur_classification`: every `c ∈ ℝ⁴` gives an invariant quadratic form (`normComb c`), and
  `c` is unique (`coeffs_unique`).
* `nonneg_coeffs`, `native_quadratic_forbids_all`: **a native-invariant quadratic form with the
  burden's sign (`Q ≥ 0`) has all four masses `≥ 0`. With any quartic it does not condense, and
  any doublet vacuum is a flat point (`m_s = L_ss = 0`).** This extends
  `CarrierContingency.native_quadratic_forbids` from relabelling-invariant mass terms to every
  native quadratic. No relabelling invariance is assumed.
* Negative result kept, `invariance_fixes_no_sign`: invariance alone fixes no sign. The form
  `−‖φ‖²` is native-invariant with all masses `−1`, and with the quartic of
  `CarrierContingency.modelC` it condenses. The sign hypothesis cannot be dropped, and no sign is
  adopted here.

Still not formalised: the matching step for the quartic, that a native-invariant homogeneous
quartic in the ten real coordinates is a quadratic form in the four norms. This is the
evenness caveat of `NativeScalar`. The repository's quartic is still taken in the
norm parametrisation `V4`.

## 2. Bosonic modes on the five-copy carrier

* `no_ccr_scaled`: the trace argument with any nonzero constant. On a nonzero finite-dimensional
  space over a field of characteristic zero, no `b, c` satisfy `[b, c] = λ·1`, `λ ≠ 0`.
* `no_ccr_modes`, `no_five_modes_finite`: on such a space there is no family of modes `b_k, c_k`
  with `[b_k, c_k] = 1` for all `k`, for five modes or for any nonempty set of modes. One mode is
  already impossible.
* `no_ccr_carrierPow`, `no_five_modes_carrier5`: in particular there is none on the tensor power
  `(ℂ^32)^{⊗n}` of the carrier for any `n`, including the five-copy product `Carrier5`.
  `no_ccr_carrier_copies`: there is none on a product of `n ≥ 1` copies either.
* Negative result kept, `ccr_on_zero_space`: on the zero space, `1 = 0`, so `[b, c] = 1` holds
  trivially. The obstruction needs a nonzero space.
* `ccr_five_modes`: on `ℂ[X₀, …, X₄]`, `b_k = ∂_k` and `c_k = X_k` satisfy the full five-mode
  relations `[b_k, c_l] = δ_kl`, `[b_k, b_l] = 0`, `[c_k, c_l] = 0`.
  `five_mode_boson_contingent`: the five-mode boson sector is refuted on the five-copy carrier
  and on every tensor power of it, and it is consistent as an added infinite-dimensional space.

Everything above is proved in Lean. Nothing here identifies the added space with a physical
field.
-/

namespace ToE.SchurScalar

open Matrix Complex ToE.NativeScalar ToE.CarrierContingency

/-! ## 1. The Schur step -/

/-- The unit vector in the first support direction. -/
def eS : NScalar := (![1, 0], 0)

/-- The unit vector in dynamical direction `k` (0, 1, 2 = R, C, F). -/
def eD (k : Fin 3) : NScalar := (0, Pi.single k 1)

theorem neg_one_mem : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; simp

/-- `−1` on the support doublet, `1` on the dynamical modes. -/
def flipS : NatElt := ⟨-1, fun _ => 1, neg_one_mem, fun _ => by simp [IsPhase]⟩

theorem flipS_special : flipS.Special := by
  simp [NatElt.Special, flipS, det_neg]

/-- The sign that flips dynamical mode `k` only. -/
def sgn (k j : Fin 3) : ℂ := if j = k then -1 else 1

/-- Flip dynamical mode `k`, with `diag(1, −1)` on the doublet to restore determinant one. -/
def flipD (k : Fin 3) : NatElt :=
  ⟨diagonal ![1, -1], sgn k, diag_mem (-1) (by simp [IsPhase]),
    fun j => by unfold sgn; split_ifs <;> simp [IsPhase]⟩

theorem flipD_special (k : Fin 3) : (flipD k).Special := by
  fin_cases k <;> simp [NatElt.Special, flipD, sgn, det_diagonal, Fin.prod_univ_two]

/-- A quadratic form that takes the same value on `x + y` and `−x + y` is additive on them: the
cross term (the polar form) vanishes. -/
theorem split_of_flip (Q : QuadraticForm ℝ NScalar) (x y : NScalar)
    (h : Q (x + y) = Q (-x + y)) : Q (x + y) = Q x + Q y := by
  have h2 := QuadraticMap.polar_neg_right (Q := Q) x y
  simp only [QuadraticMap.polar] at h2
  have e : -x + y = -(x + -y) := by abel
  rw [e, QuadraticMap.map_neg] at h
  rw [QuadraticMap.map_neg] at h2
  linarith

/-- Support and dynamical parts do not mix. -/
theorem split_SD (Q : QuadraticForm ℝ NScalar) (hQ : InvNat1 Q) (φ : NScalar) :
    Q φ = Q (φ.1, 0) + Q (0, φ.2) := by
  have e : φ = (φ.1, 0) + (0, φ.2) := by ext <;> simp
  have h := hQ flipS flipS_special φ
  refine (congrArg Q e).trans (split_of_flip Q _ _ ?_)
  rw [← e, ← h]
  congr 1
  ext i
  · fin_cases i <;> simp [NatElt.act, flipS]
  · simp [NatElt.act, flipS]

/-- Dynamical mode `k` does not mix with the rest. -/
theorem split_D (Q : QuadraticForm ℝ NScalar) (hQ : InvNat1 Q) (k : Fin 3) (r : Fin 3 → ℂ) :
    Q (0, r) = Q (0, Pi.single k (r k)) + Q (0, Function.update r k 0) := by
  have e : ((0 : Fin 2 → ℂ), r) = (0, Pi.single k (r k)) + (0, Function.update r k 0) := by
    ext j
    · simp
    · by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
  have h := hQ (flipD k) (flipD_special k) (0, r)
  rw [e]
  apply split_of_flip
  rw [← e, ← h]
  congr 1
  ext j
  · simp [NatElt.act, flipD]
  · by_cases hj : j = k
    · subst hj; simp [NatElt.act, flipD, sgn]
    · simp [NatElt.act, flipD, sgn, hj]

/-- An invariant function takes equal values on scalars with equal norms. -/
theorem eq_of_norms {V : NScalar → ℝ} (hV : InvNat1 V) {φ ψ : NScalar}
    (h : norms φ = norms ψ) : V φ = V ψ := by
  obtain ⟨g, hg, rfl⟩ := nat_transitive φ ψ h
  exact (hV g hg φ).symm

theorem dn_nonneg (s : Fin 2 → ℂ) : 0 ≤ dn s := add_nonneg (normSq_nonneg _) (normSq_nonneg _)

theorem Q_support (Q : QuadraticForm ℝ NScalar) (hQ : InvNat1 Q) (s : Fin 2 → ℂ) :
    Q (s, 0) = dn s * Q eS := by
  set t := Real.sqrt (dn s) with ht
  have htt : t * t = dn s := Real.mul_self_sqrt (dn_nonneg s)
  have hn : norms (s, 0) = norms (t • eS) := by
    funext i
    fin_cases i <;> simp [norms, eS, dn, htt]
  rw [eq_of_norms hQ hn, QuadraticMap.map_smul, smul_eq_mul, htt]

theorem Q_dyn (Q : QuadraticForm ℝ NScalar) (hQ : InvNat1 Q) (k : Fin 3) (z : ℂ) :
    Q (0, Pi.single k z) = normSq z * Q (eD k) := by
  set t := Real.sqrt (normSq z) with ht
  have htt : t * t = normSq z := Real.mul_self_sqrt (normSq_nonneg z)
  have hn : norms (0, Pi.single k z) = norms (t • eD k) := by
    funext i
    fin_cases k <;> fin_cases i <;> simp [norms, eD, dn, htt]
  rw [eq_of_norms hQ hn, QuadraticMap.map_smul, smul_eq_mul, htt]

/-- The four coefficients of an invariant quadratic form: its values on the four unit vectors. -/
noncomputable def coeffs (Q : QuadraticForm ℝ NScalar) : Fin 4 → ℝ :=
  ![Q eS, Q (eD 0), Q (eD 1), Q (eD 2)]

/-- **The Schur step.** A real quadratic form on the scalar space `ℂ² × ℂ³ ≅ ℝ¹⁰` that is
invariant under the determinant-one native group `S(U(2) × U(1)³)` is the linear combination of
the four norms with coefficients its values on the four unit vectors. -/
theorem schur_step (Q : QuadraticForm ℝ NScalar) (hQ : InvNat1 Q) (φ : NScalar) :
    Q φ = ∑ k, coeffs Q k * norms φ k := by
  rw [split_SD Q hQ φ, Q_support Q hQ, split_D Q hQ 0 φ.2,
    split_D Q hQ 1 (Function.update φ.2 0 0),
    split_D Q hQ 2 (Function.update (Function.update φ.2 0 0) 1 0)]
  have hz : Function.update (Function.update (Function.update φ.2 0 0) 1 0) 2 0 = 0 := by
    funext j; fin_cases j <;> simp
  rw [hz, Q_dyn Q hQ, Q_dyn Q hQ, Q_dyn Q hQ]
  simp [coeffs, norms, Fin.sum_univ_four, Prod.mk_zero_zero]
  ring

/-- With or without the determinant condition: a quadratic form is invariant under
`S(U(2) × U(1)³)` iff it is a linear combination of the four norms. -/
theorem schur_iff (Q : QuadraticForm ℝ NScalar) :
    InvNat1 Q ↔ ∃ c : Fin 4 → ℝ, ∀ φ, Q φ = ∑ k, c k * norms φ k :=
  ⟨fun hQ => ⟨coeffs Q, schur_step Q hQ⟩,
    fun ⟨c, hc⟩ => (invNat1_iff_norms _).2 ⟨fun n => ∑ k, c k * n k, hc⟩⟩

/-- The same for the whole native group `U(2) × U(1)³`. -/
theorem schur_iff_full (Q : QuadraticForm ℝ NScalar) :
    InvNat Q ↔ ∃ c : Fin 4 → ℝ, ∀ φ, Q φ = ∑ k, c k * norms φ k :=
  ⟨fun hQ => (schur_iff Q).1 fun g _ => hQ g,
    fun ⟨c, hc⟩ => (invNat_iff_norms _).2 ⟨fun n => ∑ k, c k * n k, hc⟩⟩

theorem norms_eS : norms eS = Pi.single 0 1 := by
  funext i; fin_cases i <;> simp [norms, eS, dn]

theorem norms_eD (k : Fin 3) : norms (eD k) = Pi.single k.succ 1 := by
  funext i; fin_cases k <;> fin_cases i <;> simp [norms, eD, dn]

theorem sum_single (c : Fin 4 → ℝ) (j : Fin 4) : ∑ k, c k * (Pi.single j 1 : Fin 4 → ℝ) k = c j := by
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]; simp

/-- The coefficients are unique. -/
theorem coeffs_unique (c c' : Fin 4 → ℝ)
    (h : ∀ φ : NScalar, ∑ k, c k * norms φ k = ∑ k, c' k * norms φ k) : c = c' := by
  funext j
  fin_cases j
  · simpa [norms_eS, sum_single] using h eS
  · simpa [norms_eD, sum_single] using h (eD 0)
  · simpa [norms_eD, sum_single] using h (eD 1)
  · simpa [norms_eD, sum_single] using h (eD 2)

/-! ### Every linear combination of the norms is a quadratic form -/

/-- `|l φ|²` for an `ℝ`-linear coordinate `l`, as a quadratic form. -/
noncomputable def cq (l : NScalar →ₗ[ℝ] ℂ) : QuadraticForm ℝ NScalar :=
  (QuadraticMap.sq (R := ℝ)).comp (reLm ∘ₗ l) + (QuadraticMap.sq (R := ℝ)).comp (imLm ∘ₗ l)

theorem cq_apply (l : NScalar →ₗ[ℝ] ℂ) (φ : NScalar) : cq l φ = normSq (l φ) := by
  simp [cq, normSq_apply]

/-- Support coordinate `i`. -/
noncomputable def lS (i : Fin 2) : NScalar →ₗ[ℝ] ℂ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i ∘ₗ LinearMap.fst ℝ _ _

/-- Dynamical coordinate `k`. -/
noncomputable def lD (k : Fin 3) : NScalar →ₗ[ℝ] ℂ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) k ∘ₗ LinearMap.snd ℝ _ _

/-- The quadratic form `Σ c_k n_k`. -/
noncomputable def normComb (c : Fin 4 → ℝ) : QuadraticForm ℝ NScalar :=
  c 0 • (cq (lS 0) + cq (lS 1)) + c 1 • cq (lD 0) + c 2 • cq (lD 1) + c 3 • cq (lD 2)

theorem normComb_apply (c : Fin 4 → ℝ) (φ : NScalar) :
    normComb c φ = ∑ k, c k * norms φ k := by
  simp [normComb, cq_apply, lS, lD, norms, dn, Fin.sum_univ_four]
  ring

/-- **The Schur step, complete form.** The native-invariant real quadratic forms on the scalar
are exactly the forms `Σ c_k n_k`, one for each `c ∈ ℝ⁴`, with `c` unique. -/
theorem schur_classification :
    (∀ Q : QuadraticForm ℝ NScalar, InvNat1 Q → Q = normComb (coeffs Q)) ∧
    (∀ c, InvNat (normComb c)) ∧
    (∀ c c', normComb c = normComb c' → c = c') := by
  refine ⟨fun Q hQ => QuadraticMap.ext fun φ => by rw [schur_step Q hQ, normComb_apply],
    fun c => (schur_iff_full _).2 ⟨c, normComb_apply c⟩, fun c c' h => ?_⟩
  exact coeffs_unique c c' fun φ => by rw [← normComb_apply, ← normComb_apply, h]

/-! ### The sign -/

/-- **A native-invariant quadratic with the burden's sign has nonnegative masses.** -/
theorem nonneg_coeffs (Q : QuadraticForm ℝ NScalar) (hnn : ∀ φ, 0 ≤ Q φ) :
    ∀ k, 0 ≤ coeffs Q k := by
  intro k; fin_cases k <;> exact hnn _

/-- **`native_quadratic_forbids` for every native quadratic.** Every real quadratic form on the
scalar invariant under `S(U(2) × U(1)³)` and nonnegative (the burden's sign) is `Σ m_k n_k` with
all `m_k ≥ 0`; with any quartic it does not condense, and any doublet vacuum `(u, 0, 0, 0)`,
`u > 0`, is a flat point with `m_s = L_ss = 0`. No relabelling invariance is assumed. -/
theorem native_quadratic_forbids_all (Q : QuadraticForm ℝ NScalar) (hQ : InvNat1 Q)
    (hnn : ∀ φ, 0 ≤ Q φ) :
    (∀ φ, Q φ = ∑ k, coeffs Q k * norms φ k) ∧ (∀ k, 0 ≤ coeffs Q k) ∧
      (∀ L, ¬ Condenses (coeffs Q) L) ∧
      ∀ L : Fin 4 → Fin 4 → ℝ, Sym L → ∀ u : ℝ, 0 < u →
        (∀ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → V4 (coeffs Q) L (vac u) ≤ V4 (coeffs Q) L n) →
          coeffs Q 0 = 0 ∧ L 0 0 = 0 :=
  ⟨schur_step Q hQ, nonneg_coeffs Q hnn,
    fun L => nonneg_masses_no_condensation (nonneg_coeffs Q hnn) L,
    fun _ hS _ hu hmin => nonneg_support_mass_no_doublet hS (nonneg_coeffs Q hnn 0) hu hmin⟩

/-- **Negative result kept: invariance alone fixes no sign.** The native-invariant quadratic form
`−‖φ‖²` has all four masses `−1`, and with the native-invariant quartic `LC` of
`CarrierContingency.modelC` it condenses. So the sign hypothesis of
`native_quadratic_forbids_all` cannot be dropped. -/
theorem invariance_fixes_no_sign :
    InvNat (normComb mC) ∧ coeffs (normComb mC) = mC ∧ (∀ k, mC k < 0) ∧ Condenses mC LC := by
  have hc : coeffs (normComb mC) = mC := by
    have := (schur_classification.1 (normComb mC) fun g _ => (schur_classification.2.1 mC) g)
    exact (schur_classification.2.2 _ _ this).symm
  exact ⟨schur_classification.2.1 mC, hc, fun k => by rw [mC_apply]; norm_num, modelC.1⟩

/-! ## 2. Bosonic modes: the five-copy tensor product and every finite-dimensional space -/

section Boson

open ToE.ParitySector

/-- **The general trace argument, with any nonzero constant.** On a nonzero finite-dimensional
space over a field of characteristic zero, no two operators satisfy `[b, c] = λ · 1`, `λ ≠ 0`. -/
theorem no_ccr_scaled {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (b c : Module.End K V) {l : K} (hl : l ≠ 0) :
    b * c - c * b ≠ l • 1 := by
  intro h
  have := congrArg (LinearMap.trace K V) h
  rw [map_sub, LinearMap.trace_mul_comm, sub_self, map_smul, LinearMap.trace_one,
    smul_eq_mul] at this
  have hpos : 0 < Module.finrank K V := Module.finrank_pos
  exact mul_ne_zero hl (Nat.cast_ne_zero.2 hpos.ne') this.symm

/-- **No family of bosonic modes on a finite-dimensional space.** For any nonempty index set of
modes (five, or any other number), there are no `b_k, c_k` with `[b_k, c_k] = 1` for every `k`:
already one mode is impossible. -/
theorem no_ccr_modes {ι K V : Type*} [Nonempty ι] [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Nontrivial V] (b c : ι → Module.End K V) :
    ¬ ∀ k, b k * c k - c k * b k = 1 := fun h =>
  no_ccr_finite (b (Classical.arbitrary ι)) (c (Classical.arbitrary ι)) (h _)

/-- The `n`-fold tensor power of the 32-dimensional carrier, `(ℂ^32)^{⊗n}`. -/
abbrev CarrierPow (n : ℕ) := PiTensorProduct ℂ (fun _ : Fin n => Fock ℂ)

/-- The five-copy tensor product of the carrier, one copy per component of the 5. -/
abbrev Carrier5 := CarrierPow 5

instance (n : ℕ) : Nontrivial (CarrierPow n) := by
  let b := Basis.piTensorProduct (fun _ : Fin n => Pi.basisFun ℂ State)
  exact nontrivial_of_ne (b fun _ => ∅) 0 (b.ne_zero _)

/-- **No bosonic mode on any tensor power of the carrier.** -/
theorem no_ccr_carrierPow (n : ℕ) (b c : Module.End ℂ (CarrierPow n)) : b * c - c * b ≠ 1 :=
  no_ccr_finite b c

/-- **The five-mode statement on the five-copy carrier.** There are no `b_k, c_k`, `k = 1..5`,
with `[b_k, c_k] = 1` on `(ℂ^32)^{⊗5}`. -/
theorem no_five_modes_carrier5 (b c : Fin 5 → Module.End ℂ Carrier5) :
    ¬ ∀ k, b k * c k - c k * b k = 1 :=
  no_ccr_modes b c

/-- **Nor on any product of `n ≥ 1` copies of the carrier.** -/
theorem no_ccr_carrier_copies (n : ℕ) [NeZero n] (b c : Module.End ℂ (Fin n → Fock ℂ)) :
    b * c - c * b ≠ 1 :=
  no_ccr_finite b c

/-- **The five-mode statement on any finite-dimensional complex space** (including every tensor
power, product or subspace of copies of the carrier). -/
theorem no_five_modes_finite {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (b c : Fin 5 → Module.End ℂ V) : ¬ ∀ k, b k * c k - c k * b k = 1 :=
  no_ccr_modes b c

/-- **Negative result kept: nontriviality is needed.** On the zero space (zero copies of the
carrier in a product) `1 = 0`, so `[b, c] = 1` holds trivially. The finite-dimensional
obstruction is about nonzero spaces only. -/
theorem ccr_on_zero_space (b c : Module.End ℂ (Fin 0 → Fock ℂ)) : b * c - c * b = 1 :=
  LinearMap.ext fun _ => Subsingleton.elim _ _

/-- Five bosonic modes on `ℂ[X₀, …, X₄]`: annihilation `∂_k`. -/
noncomputable def ann (k : Fin 5) : Module.End ℂ (MvPolynomial (Fin 5) ℂ) :=
  (MvPolynomial.pderiv k : Derivation ℂ (MvPolynomial (Fin 5) ℂ) (MvPolynomial (Fin 5) ℂ))

/-- Creation: multiplication by `X_k`. -/
noncomputable def cre (k : Fin 5) : Module.End ℂ (MvPolynomial (Fin 5) ℂ) :=
  LinearMap.mulLeft ℂ (MvPolynomial.X k)

theorem ann_apply (k : Fin 5) (p : MvPolynomial (Fin 5) ℂ) :
    ann k p = MvPolynomial.pderiv k p := rfl

/-- `[∂_k, X_l] = δ_kl`. -/
theorem ann_cre (k l : Fin 5) :
    ann k * cre l - cre l * ann k = if k = l then 1 else 0 := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, ann_apply, cre, LinearMap.mulLeft_apply,
    Derivation.leibniz, smul_eq_mul]
  by_cases h : k = l
  · subst h; simp
  · simp [h, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]

/-- The partial derivative as a derivation. -/
noncomputable def pd (k : Fin 5) : Derivation ℂ (MvPolynomial (Fin 5) ℂ) (MvPolynomial (Fin 5) ℂ) :=
  MvPolynomial.pderiv k

/-- `[∂_k, ∂_l] = 0`. -/
theorem ann_ann (k l : Fin 5) : ann k * ann l - ann l * ann k = 0 := by
  have hD : ⁅pd k, pd l⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    simp only [pd, MvPolynomial.pderiv_X, Pi.single_apply, Derivation.zero_apply]
    split_ifs <;> simp
  refine LinearMap.ext fun p => ?_
  have := congrArg (fun D : Derivation ℂ (MvPolynomial (Fin 5) ℂ) _ => D p) hD
  simpa [Derivation.commutator_apply, ann_apply, pd] using this

/-- `[X_k, X_l] = 0`. -/
theorem cre_cre (k l : Fin 5) : cre k * cre l - cre l * cre k = 0 := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, cre, LinearMap.mulLeft_apply,
    LinearMap.zero_apply]
  ring

/-- **Five bosonic modes are consistent as an addition.** On polynomials in five variables,
`b_k = ∂_k` and `c_k = X_k` satisfy the full five-mode canonical commutation relations
`[b_k, c_l] = δ_kl`, `[b_k, b_l] = 0`, `[c_k, c_l] = 0`. -/
theorem ccr_five_modes :
    (∀ k l, ann k * cre l - cre l * ann k = if k = l then 1 else 0) ∧
    (∀ k l, ann k * ann l - ann l * ann k = 0) ∧
    (∀ k l, cre k * cre l - cre l * cre k = 0) :=
  ⟨ann_cre, ann_ann, cre_cre⟩

/-- **The five-mode boson sector: refuted on every nonzero finite-dimensional space, including
the five-copy carrier; consistent on an added infinite-dimensional space.** -/
theorem five_mode_boson_contingent :
    (∀ b c : Fin 5 → Module.End ℂ Carrier5, ¬ ∀ k, b k * c k - c k * b k = 1) ∧
    (∀ n (b c : Module.End ℂ (CarrierPow n)), b * c - c * b ≠ 1) ∧
    (∃ b c : Fin 5 → Module.End ℂ (MvPolynomial (Fin 5) ℂ),
      ∀ k l, b k * c l - c l * b k = if k = l then 1 else 0) :=
  ⟨no_five_modes_carrier5, no_ccr_carrierPow, ⟨ann, cre, ann_cre⟩⟩

end Boson

end ToE.SchurScalar
