import Mathlib
import ParitySector
import DeterminantOne

/-!
# Symmetry of the undifferentiated five-mode carrier, and the stabiliser of the 3 + 2 split

The question: before the 3 + 2 typing is imposed, what is the automorphism group of the minimal
carrier V = ℂ⁵, is SU(5) forced, and is the physical gauge group the stabiliser of the split?
Everything is at matrix level, `Matrix (Fin 5) (Fin 5) ℂ`, with modes 0–2 the 3-block and 3–4
the 2-block once the split is imposed. Representation (which transformations preserve which
structure) is kept separate from dynamics (which generator is present).

## 1. The undifferentiated carrier: U(5), and SU(5) only with the top form

* `ip` is the amplitude inner product ⟨x, y⟩ = Σ conj(xᵢ) yᵢ; `ip x x` is the burden ‖x‖².
* `preserves_ip_iff`: a matrix preserves the inner product iff it lies in `unitaryGroup` U(5).
* `preserves_burden_iff`: preserving the burden alone (‖Ux‖² = ‖x‖² for all x) already forces
  U(5) (complex polarisation, `quad_eq_zero`: a matrix whose quadratic form vanishes is zero).
* One-particle generators: `conj_skew`, `conj_hermitian`: x ↦ U x U* maps skew-Hermitian
  generators (the τ_σ = A − A* of `SpineJoin`) to skew-Hermitian ones and Hermitian to
  Hermitian; `conj_bracket`: it preserves commutators (a Lie-algebra automorphism) for unitary
  U; `conj_trace`: it preserves the trace.
* CAR / Fock structure. `rotA`, `rotAd`: the mode change b_s = Σ_q conj(U_qs) a_q,
  b_r† = Σ_p U_pr a_p† in any ℂ-algebra. `dGamma_rot`: the second-quantised lift of the
  conjugated generator equals the lift of the original in rotated modes,
  dΓ_a(U τ U*) = dΓ_b(τ) (second-quantised covariance, `BilinearLift.dGamma`).
  `car_rot_mixed`: {b_s, b_r†} = (U*U)_sr · 1; `car_rot_aa`, `car_rot_adad`;
  `rot_CAR_iff`: the rotated modes satisfy the CAR exactly when U ∈ U(5). So the
  number-preserving linear mode changes compatible with the Fock structure are exactly U(5).
* Degree and parity on the 32-dimensional model of `ParitySector`: `shiftsBy_sum`,
  `shiftsBy_smul`, `shiftsBy_mul`; `rot_creation_shift` / `rot_annihilation_shift`: rotated
  creators raise degree by 1 and annihilators lower it by 1 (for every sign convention);
  `rot_dGamma_degree`: dΓ in rotated modes preserves degree, and `rot_dGamma_parity`: it
  commutes with the parity P = (−1)^deg. So the second-quantised action preserves the grading
  and both parity sectors.
* `phase_unitary_not_special`: i·1 is unitary, preserves all of the above, and has det = i ≠ 1:
  the inner product, the burden, the CAR and the parity grading do NOT force SU(5).
* Top form. `top_ιMulti`: for every U, U ∧ ⋯ ∧ U (five factors) acts on Λ⁵V by multiplication by
  det U, ιMulti(Uv₁,…,Uv₅) = det U • ιMulti(v₁,…,v₅); `top_map`: the induced map
  `exteriorPower.map 5 (toLin' U)` equals det U • id; `ιMulti_basis_ne_zero`: e₀∧⋯∧e₄ ≠ 0;
  `top_trivial_iff`: U acts trivially on Λ⁵V iff det U = 1.
* `special_iff_burden_and_top` (main result 1): U ∈ SU(5) iff U preserves the burden and acts
  trivially on the top form Λ⁵V. `phase_anomalous`: the phase excluded by the top-form
  condition is the overall U(1), whose cubic anomaly on Λ²F ⊕ F* is 75
  (`DeterminantOne.overall_phase_anomalous`).

## 2. Stabiliser of the split

* `comm_diagonal_iff`: U commutes with diag(d) iff U_ij = 0 whenever dᵢ ≠ dⱼ.
* `BlockDiag U`: the off-block entries U_ij, U_ji with i < 3 ≤ j vanish. `P` = diag(1,1,1,0,0),
  `comm_P_iff`: U P = P U iff `BlockDiag U`.
* `blockEmb A B` = reindex of fromBlocks A 0 0 B along Fin 3 ⊕ Fin 2 ≃ Fin 5;
  `blockDiag_iff_exists`: block diagonal iff of that form; `blockEmb_unitary_iff`,
  `blockEmb_det` (det = det A · det B).
* `stabiliser_unitary` (main result 2a): U ∈ U(5) with U P = P U iff U = blockEmb A B with
  A ∈ U(3), B ∈ U(2). `stabiliser_special` (2b): within SU(5) the stabiliser is
  S(U(3) × U(2)) = {blockEmb A B : A ∈ U(3), B ∈ U(2), det A · det B = 1}.
* `W_special`, `split_not_SU5_invariant`: a rotation in the (2,3) plane lies in SU(5) but does
  not preserve the split; the split is extra structure, not an invariant of the carrier.

## 3. The hypercharge generator

* `Y` = diag(−1/3,−1/3,−1/3,1/2,1/2) (`ParitySector.yq`); `comm_Y_iff`: U commutes with Y iff
  `BlockDiag U`; `centraliser_Y_eq_stabiliser_P`: the centraliser of Y equals the stabiliser
  of the split (matrix level); `centraliser_Y_special` (main result 3): the centraliser of Y
  in SU(5) is S(U(3) × U(2)).

## 4. Dynamics: which generators have this stabiliser

* `comm_conj_iff`: for V unitary, U commutes with H = V D V* iff V* U V commutes with D (the
  centraliser of a conjugated generator is the conjugated centraliser).
* `generic_centraliser_diagonal`, `generic_centraliser_abelian`: a diagonal generator with five
  distinct eigenvalues has diagonal (hence abelian, U(1)⁵ on unitaries) centraliser.
* `comm_twoValued_iff`, `degenerate_centraliser`: a generator V diag(a,a,a,b,b) V* with a ≠ b
  has centraliser exactly V (block diagonal) V*, i.e. a conjugate of U(3) × U(2).
* `traceless_degenerate_is_Y`: a traceless generator with 3 + 2 degenerate spectrum (a, a, a,
  b, b) is (2b)·Y: the only traceless degenerate 3 + 2 generator is a multiple of hypercharge
  (consistent with `ParitySector.Y_unique`).

## Verdicts and what stays open

* SU(5) is not the automorphism group of the undifferentiated carrier with its inner product
  and CAR/Fock structure: that group is U(5) (`preserves_burden_iff`, `rot_CAR_iff`). SU(5) is
  exactly the subgroup that in addition fixes the top form Λ⁵V (`special_iff_burden_and_top`).
  Nothing in the inner product, burden, CAR or parity grading forces det = 1
  (`phase_unitary_not_special`). The physical reason offered for fixing the top form is the
  anomaly: the overall phase is anomalous on Λ²F ⊕ F* (`DeterminantOne`), which assumes the
  matter content (premise C2); that is a matter premise, not a property of the bare carrier.
  Particle–hole (Bogoliubov) automorphisms of the CAR that do not preserve the number grading
  are outside this analysis; one of them swaps the two parity sectors
  (`ParitySector.complement_swaps`).
* The gauge group is the stabiliser of the split: in SU(5) the stabiliser of P, equivalently
  the centraliser of Y, is S(U(3) × U(2)) (`stabiliser_special`, `centraliser_Y_special`);
  `SplitSymmetry` identifies this with (SU(3) × SU(2) × U(1))/Z₆.
* The split as dynamics: a generator (or field value) with a degenerate 3 + 2 spectrum has
  stabiliser a conjugate of U(3) × U(2); a generic generator leaves only an abelian torus.
  So "SU(5) broken to S(U(3) × U(2))" is the same statement as "a generator with 3 + 2
  degenerate spectrum is present". What is NOT proved here is that dynamics produces that
  degeneracy: no result in this file (or, as far as checked, the cited ones) shows that
  registration and re-entry generate a generator with exactly two eigenvalues of
  multiplicities 3 and 2. The 3 + 2 pattern enters from the role typing (`FramePremise`,
  `typing_from_attainment`: support {O, A} of size 2, dynamical {R, C, F} of size 3, under the
  attainment premise) and is selected among two-block splits by the cubic anomaly
  (`SplitForcing`); the identification of those role classes with eigenspaces of a dynamical
  generator remains a premise. This is a statement about the representation (which structure
  is preserved), not a derivation of a Higgs mechanism or of symmetry breaking dynamics.
-/

open Matrix

namespace ToE.CarrierSymmetry

/-! ## 1. The undifferentiated carrier -/

/-- The amplitude inner product ⟨x, y⟩ = Σ conj(xᵢ) yᵢ; `ip x x` is the burden ‖x‖². -/
def ip (x y : Fin 5 → ℂ) : ℂ := star x ⬝ᵥ y

theorem ip_mulVec (U : Matrix (Fin 5) (Fin 5) ℂ) (x y : Fin 5 → ℂ) :
    ip (U *ᵥ x) (U *ᵥ y) = ip x ((Uᴴ * U) *ᵥ y) := by
  unfold ip
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

theorem ip_single (N : Matrix (Fin 5) (Fin 5) ℂ) (i j : Fin 5) (c d : ℂ) :
    ip (Pi.single i c) (N *ᵥ Pi.single j d) = star c * N i j * d := by
  simp [ip, single_dotProduct, mulVec_single]
  ring

theorem ip_add_left (x y z : Fin 5 → ℂ) : ip (x + y) z = ip x z + ip y z := by
  simp [ip, star_add, add_dotProduct]

theorem ip_add_right (x y z : Fin 5 → ℂ) : ip x (y + z) = ip x y + ip x z := by
  simp [ip, dotProduct_add]

theorem quad_eq_zero (N : Matrix (Fin 5) (Fin 5) ℂ) (h : ∀ x, ip x (N *ᵥ x) = 0) : N = 0 := by
  have hd : ∀ i, N i i = 0 := fun i => by
    have := h (Pi.single i 1); rw [ip_single] at this; simpa using this
  ext i j
  by_cases hij : i = j
  · subst hij; simpa using hd i
  have e1 := h (Pi.single i 1 + Pi.single j 1)
  have e2 := h (Pi.single i 1 + Pi.single j Complex.I)
  simp only [mulVec_add, ip_add_left, ip_add_right] at e1 e2
  rw [ip_single, ip_single, ip_single, ip_single, hd, hd] at e1 e2
  have hI : star Complex.I = -Complex.I := by simp
  rw [hI] at e2
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [Matrix.zero_apply]
  simp only [star_one] at e1 e2
  linear_combination (1/2 : ℂ) * e1 - (Complex.I / 2) * e2 + ((N i j - N j i) / 2) * hII

theorem preserves_ip_iff (U : Matrix (Fin 5) (Fin 5) ℂ) :
    (∀ x y, ip (U *ᵥ x) (U *ᵥ y) = ip x y) ↔ U ∈ unitaryGroup (Fin 5) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  constructor
  · intro h
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    rw [ip_mulVec, ip_single, ← one_mulVec (Pi.single j (1 : ℂ)), ip_single] at this
    simpa using this
  · intro h x y
    rw [ip_mulVec, h, one_mulVec]

theorem preserves_burden_iff (U : Matrix (Fin 5) (Fin 5) ℂ) :
    (∀ x, ip (U *ᵥ x) (U *ᵥ x) = ip x x) ↔ U ∈ unitaryGroup (Fin 5) ℂ := by
  constructor
  · intro h
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← sub_eq_zero]
    apply quad_eq_zero
    intro x
    rw [sub_mulVec, one_mulVec]
    simp only [ip, dotProduct_sub]
    have := h x
    rw [ip_mulVec] at this
    simp only [ip] at this
    rw [this, sub_self]
  · intro h x
    exact (preserves_ip_iff U).2 h x x

theorem conj_skew {U τ : Matrix (Fin 5) (Fin 5) ℂ} (hτ : τᴴ = -τ) :
    (U * τ * Uᴴ)ᴴ = -(U * τ * Uᴴ) := by
  simp [conjTranspose_mul, hτ, Matrix.mul_assoc]

theorem conj_hermitian {U τ : Matrix (Fin 5) (Fin 5) ℂ} (hτ : τᴴ = τ) :
    (U * τ * Uᴴ)ᴴ = U * τ * Uᴴ := by
  simp [conjTranspose_mul, hτ, Matrix.mul_assoc]

theorem conj_bracket {U : Matrix (Fin 5) (Fin 5) ℂ} (hU : U ∈ unitaryGroup (Fin 5) ℂ)
    (σ τ : Matrix (Fin 5) (Fin 5) ℂ) :
    U * (σ * τ - τ * σ) * Uᴴ =
      (U * σ * Uᴴ) * (U * τ * Uᴴ) - (U * τ * Uᴴ) * (U * σ * Uᴴ) := by
  have h : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff'.1 hU)
  have e : ∀ A B : Matrix (Fin 5) (Fin 5) ℂ, (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
    intro A B
    calc (U * A * Uᴴ) * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (A * B) * Uᴴ := by rw [h, Matrix.mul_one, Matrix.mul_assoc U A B]
  rw [e, e, Matrix.mul_sub, Matrix.sub_mul]

theorem conj_trace (U τ : Matrix (Fin 5) (Fin 5) ℂ) (hU : U ∈ unitaryGroup (Fin 5) ℂ) :
    (U * τ * Uᴴ).trace = τ.trace := by
  have h : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff'.1 hU)
  rw [trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

theorem phase_unitary_not_special :
    (Complex.I • (1 : Matrix (Fin 5) (Fin 5) ℂ)) ∈ unitaryGroup (Fin 5) ℂ ∧
      (Complex.I • (1 : Matrix (Fin 5) (Fin 5) ℂ)).det ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    simp [conjTranspose_smul, smul_smul]
  · rw [det_smul, det_one]
    simp [pow_succ, Complex.ext_iff]


/-! ### CAR and second-quantised covariance -/

section Modes

variable {A : Type*} [Ring A] [Algebra ℂ A]

def rotA (U : Matrix (Fin 5) (Fin 5) ℂ) (a : Fin 5 → A) (s : Fin 5) : A :=
  ∑ q, star (U q s) • a q

def rotAd (U : Matrix (Fin 5) (Fin 5) ℂ) (ad : Fin 5 → A) (r : Fin 5) : A :=
  ∑ p, U p r • ad p

def CAR (a ad : Fin 5 → A) : Prop :=
  (∀ p q, a p * ad q + ad q * a p = if p = q then 1 else 0) ∧
    (∀ p q, a p * a q + a q * a p = 0) ∧ (∀ p q, ad p * ad q + ad q * ad p = 0)

theorem dGamma_rot (U τ : Matrix (Fin 5) (Fin 5) ℂ) (a ad : Fin 5 → A) :
    BilinearLift.dGamma (rotA U a) (rotAd U ad) τ = BilinearLift.dGamma a ad (U * τ * Uᴴ) := by
  unfold BilinearLift.dGamma rotA rotAd
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum,
    Finset.smul_sum, Finset.sum_smul, smul_mul_smul_comm, smul_smul]
  conv_lhs => enter [2, r, 2, s]; rw [Finset.sum_comm]
  conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, p, 2, r]; rw [Finset.sum_comm]
  conv_lhs => enter [2, p]; rw [Finset.sum_comm]
  conv_lhs => enter [2, p, 2, q]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 1; ring

theorem car_rot_mixed (U : Matrix (Fin 5) (Fin 5) ℂ) (a ad : Fin 5 → A) (h : CAR a ad)
    (s r : Fin 5) :
    rotA U a s * rotAd U ad r + rotAd U ad r * rotA U a s = (Uᴴ * U) s r • (1 : A) := by
  simp only [rotA, rotAd, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  conv_lhs => enter [2]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  have key : ∀ p q, (star (U q s) * U p r) • (a q * ad p) + (U p r * star (U q s)) • (ad p * a q)
      = (star (U q s) * U p r) • (if q = p then (1 : A) else 0) := by
    intro p q
    rw [mul_comm (U p r), ← smul_add, h.1]
  simp only [key, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.mul_apply, conjTranspose_apply, Finset.sum_smul]

theorem car_rot_aa (U : Matrix (Fin 5) (Fin 5) ℂ) (a ad : Fin 5 → A) (h : CAR a ad)
    (s r : Fin 5) : rotA U a s * rotA U a r + rotA U a r * rotA U a s = 0 := by
  simp only [rotA, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  conv_lhs => enter [2]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  rw [mul_comm (star (U p r)), ← smul_add, h.2.1, smul_zero]

theorem car_rot_adad (U : Matrix (Fin 5) (Fin 5) ℂ) (a ad : Fin 5 → A) (h : CAR a ad)
    (s r : Fin 5) : rotAd U ad s * rotAd U ad r + rotAd U ad r * rotAd U ad s = 0 := by
  simp only [rotAd, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  conv_lhs => enter [2]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  rw [mul_comm (U p r), ← smul_add, h.2.2, smul_zero]

theorem rot_CAR_iff [Nontrivial A] (U : Matrix (Fin 5) (Fin 5) ℂ) (a ad : Fin 5 → A)
    (h : CAR a ad) : CAR (rotA U a) (rotAd U ad) ↔ U ∈ unitaryGroup (Fin 5) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  have hinj : ∀ c d : ℂ, c • (1 : A) = d • (1 : A) → c = d := by
    intro c d hcd
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one] at hcd
    exact (algebraMap ℂ A).injective hcd
  constructor
  · intro hc
    ext s r
    apply hinj
    rw [← car_rot_mixed U a ad h, hc.1, Matrix.one_apply]
    split_ifs <;> simp
  · intro hU
    refine ⟨fun s r => ?_, car_rot_aa U a ad h, car_rot_adad U a ad h⟩
    rw [car_rot_mixed U a ad h, hU, Matrix.one_apply]
    split_ifs <;> simp

end Modes

/-! ### Degree and parity on the 32-dimensional model -/

section Degree

open ToE.ParitySector

theorem shiftsBy_sum {ι : Type*} (s : Finset ι) (T : ι → Module.End ℂ (Fock ℂ)) (d : ℤ)
    (h : ∀ k ∈ s, ShiftsBy (T k) d) : ShiftsBy (∑ k ∈ s, T k) d := by
  intro S S' hne
  rw [LinearMap.sum_apply, Finset.sum_apply] at hne
  obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact h k hk S S' hk'

theorem shiftsBy_smul (c : ℂ) (T : Module.End ℂ (Fock ℂ)) (d : ℤ) (h : ShiftsBy T d) :
    ShiftsBy (c • T) d := by
  intro S S' hne
  exact h S S' (right_ne_zero_of_mul (by simpa using hne))

theorem shiftsBy_mul (T₁ T₂ : Module.End ℂ (Fock ℂ)) (d₁ d₂ : ℤ) (h₁ : ShiftsBy T₁ d₁)
    (h₂ : ShiftsBy T₂ d₂) : ShiftsBy (T₁ * T₂) (d₂ + d₁) := by
  intro S S' hne
  rw [Module.End.mul_apply, LinearMap.pi_apply_eq_sum_univ T₁ (T₂ (e S))] at hne
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hne
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have a := h₂ S k (left_ne_zero_of_mul hk)
  have b := h₁ k S' (right_ne_zero_of_mul hk)
  omega

theorem rot_creation_shift (U : Matrix (Fin 5) (Fin 5) ℂ) (σ : State → ℂ) (r : Fin 5) :
    ShiftsBy (rotAd U (fun p => creation σ p) r) 1 :=
  shiftsBy_sum _ _ _ fun p _ => shiftsBy_smul _ _ _ (creation_shift σ p)


theorem rot_annihilation_shift (U : Matrix (Fin 5) (Fin 5) ℂ) (σ : State → ℂ) (s : Fin 5) :
    ShiftsBy (rotA U (fun p => annihilation σ p) s) (-1) :=
  shiftsBy_sum _ _ _ fun p _ => shiftsBy_smul _ _ _ (annihilation_shift σ p)

/-- The second-quantised generator in rotated modes preserves the degree. -/
theorem rot_dGamma_degree (U τ : Matrix (Fin 5) (Fin 5) ℂ) (σc σa : State → ℂ) :
    ShiftsBy (BilinearLift.dGamma (rotA U (fun p => annihilation σa p))
      (rotAd U (fun p => creation σc p)) τ) 0 := by
  unfold BilinearLift.dGamma
  refine shiftsBy_sum _ _ _ fun p _ => shiftsBy_sum _ _ _ fun q _ => shiftsBy_smul _ _ _ ?_
  have := shiftsBy_mul _ _ _ _ (rot_creation_shift U σc p) (rot_annihilation_shift U σa q)
  simpa using this

/-- The second-quantised generator in rotated modes commutes with the parity (−1)^deg. -/
theorem rot_dGamma_parity (U τ : Matrix (Fin 5) (Fin 5) ℂ) (σc σa : State → ℂ) :
    parity * BilinearLift.dGamma (rotA U (fun p => annihilation σa p))
      (rotAd U (fun p => creation σc p)) τ =
    BilinearLift.dGamma (rotA U (fun p => annihilation σa p))
      (rotAd U (fun p => creation σc p)) τ * parity :=
  parity_comm_of_degree _ (rot_dGamma_degree U τ σc σa)

end Degree

/-! ### The top form Λ⁵V -/

section TopForm

open exteriorPower

theorem top_ιMulti (U : Matrix (Fin 5) (Fin 5) ℂ) (v : Fin 5 → (Fin 5 → ℂ)) :
    ιMulti ℂ 5 (fun i => U *ᵥ v i) = U.det • ιMulti ℂ 5 v := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  set b := Pi.basisFun ℂ (Fin 5)
  set f := φ.compAlternatingMap (ιMulti ℂ 5 : (Fin 5 → ℂ) [⋀^Fin 5]→ₗ[ℂ] _)
  have hf : ∀ w, φ (ιMulti ℂ 5 w) = f b * b.det w := fun w => by
    have := congrArg (fun g => g w) (f.eq_smul_basis_det b)
    simpa [f] using this
  have hU : (fun i => U *ᵥ v i) = (Matrix.toLin' U) ∘ v := by ext i; simp
  rw [map_sub, map_smul, hf, hf, hU, Module.Basis.det_comp, LinearMap.det_toLin', smul_eq_mul]
  ring

theorem ιMulti_basis_ne_zero :
    ιMulti ℂ 5 (Pi.basisFun ℂ (Fin 5) : Fin 5 → Fin 5 → ℂ) ≠ 0 := by
  intro h0
  have hall : ∀ w : Fin 5 → Fin 5 → ℂ, ιMulti ℂ 5 w = 0 := by
    intro w
    rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro φ
    have := congrArg (fun g => g w)
      ((φ.compAlternatingMap (ιMulti ℂ 5 : (Fin 5 → ℂ) [⋀^Fin 5]→ₗ[ℂ] _)).eq_smul_basis_det
        (Pi.basisFun ℂ (Fin 5)))
    simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, smul_eq_mul] at this
    rw [this, h0, map_zero, zero_mul]
  have hbot : Submodule.span ℂ (Set.range (ιMulti ℂ 5 : (Fin 5 → ℂ) [⋀^Fin 5]→ₗ[ℂ] _)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro x ⟨w, rfl⟩
    exact hall w
  rw [ιMulti_span] at hbot
  have hs : Subsingleton (⋀[ℂ]^5 (Fin 5 → ℂ)) := ⟨fun x y => by
    have hx : x ∈ (⊥ : Submodule ℂ (⋀[ℂ]^5 (Fin 5 → ℂ))) := hbot ▸ Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule ℂ (⋀[ℂ]^5 (Fin 5 → ℂ))) := hbot ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hx hy
    rw [hx, hy]⟩
  have h1 : Module.finrank ℂ (⋀[ℂ]^5 (Fin 5 → ℂ)) = 1 := by simp
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

theorem top_map (U : Matrix (Fin 5) (Fin 5) ℂ) :
    exteriorPower.map 5 (Matrix.toLin' U) = U.det • LinearMap.id := by
  apply LinearMap.ext_on_range (ιMulti_span (R := ℂ) (n := 5) (M := Fin 5 → ℂ))
  intro v
  rw [exteriorPower.map_apply_ιMulti, LinearMap.smul_apply, LinearMap.id_apply, ← top_ιMulti]
  rfl

theorem top_trivial_iff (U : Matrix (Fin 5) (Fin 5) ℂ) :
    exteriorPower.map 5 (Matrix.toLin' U) = LinearMap.id ↔ U.det = 1 := by
  constructor
  · intro h
    have := congrArg (fun g => g (ιMulti ℂ 5 (Pi.basisFun ℂ (Fin 5) : Fin 5 → Fin 5 → ℂ)))
      ((top_map U).symm.trans h)
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at this
    exact smul_left_injective ℂ ιMulti_basis_ne_zero (by simpa using this)
  · intro h
    rw [top_map, h, one_smul]

end TopForm


/-- **Main result 1.** SU(5) is exactly the set of linear maps of the carrier that preserve the
burden ‖x‖² and act trivially on the top exterior power Λ⁵V. -/
theorem special_iff_burden_and_top (U : Matrix (Fin 5) (Fin 5) ℂ) :
    U ∈ specialUnitaryGroup (Fin 5) ℂ ↔
      (∀ x, ip (U *ᵥ x) (U *ᵥ x) = ip x x) ∧
        exteriorPower.map 5 (Matrix.toLin' U) = LinearMap.id := by
  rw [mem_specialUnitaryGroup_iff, preserves_burden_iff, top_trivial_iff]

/-- The overall phase, which the top-form condition removes from U(5), is the U(1) with cubic
anomaly 75 on Λ²F ⊕ F* (`DeterminantOne`). -/
theorem phase_anomalous :
    (Complex.I • (1 : Matrix (Fin 5) (Fin 5) ℂ)) ∈ unitaryGroup (Fin 5) ℂ ∧
      exteriorPower.map 5 (Matrix.toLin' (Complex.I • (1 : Matrix (Fin 5) (Fin 5) ℂ))) ≠
        LinearMap.id ∧
      DeterminantOne.cubicU1 1 1 1 1 1 = 75 := by
  refine ⟨phase_unitary_not_special.1, ?_, DeterminantOne.overall_phase_anomalous⟩
  rw [Ne, top_trivial_iff]
  exact phase_unitary_not_special.2

/-! ## 2. Stabiliser of the split and 3. the hypercharge generator -/

theorem comm_diagonal_iff (d : Fin 5 → ℂ) (U : Matrix (Fin 5) (Fin 5) ℂ) :
    U * diagonal d = diagonal d * U ↔ ∀ i j, d i ≠ d j → U i j = 0 := by
  constructor
  · intro h i j hij
    have := congrFun (congrFun h i) j
    rw [mul_diagonal, diagonal_mul] at this
    have : (d i - d j) * U i j = 0 := by linear_combination -this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hij)
  · intro h
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : d i = d j
    · rw [hij, mul_comm]
    · rw [h i j hij]; ring

def BlockDiag (U : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  ∀ i j : Fin 5, i.val < 3 → 3 ≤ j.val → U i j = 0 ∧ U j i = 0

theorem comm_twoValued_iff (a b : ℂ) (hab : a ≠ b) (U : Matrix (Fin 5) (Fin 5) ℂ) :
    U * diagonal (fun i => if i.val < 3 then a else b) =
      diagonal (fun i => if i.val < 3 then a else b) * U ↔ BlockDiag U := by
  rw [comm_diagonal_iff]
  constructor
  · intro h i j hi hj
    have hj' : ¬ j.val < 3 := by omega
    exact ⟨h i j (by simp [hi, hj', hab]), h j i (by simp [hi, hj', hab.symm])⟩
  · intro h i j hne
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
    · simp [hi, hj] at hne
    · exact (h i j hi (by omega)).1
    · exact (h j i hj (by omega)).2
    · simp [hi, hj] at hne

noncomputable def P : Matrix (Fin 5) (Fin 5) ℂ := diagonal (fun i => if i.val < 3 then 1 else 0)

theorem comm_P_iff (U : Matrix (Fin 5) (Fin 5) ℂ) : U * P = P * U ↔ BlockDiag U :=
  comm_twoValued_iff 1 0 one_ne_zero U

noncomputable def Y : Matrix (Fin 5) (Fin 5) ℂ := diagonal (fun i => ((ParitySector.yq i : ℚ) : ℂ))

theorem Y_twoValued : Y = diagonal (fun i => if i.val < 3 then (-1/3 : ℂ) else 1/2) := by
  unfold Y
  congr 1
  funext i
  fin_cases i <;> simp [ParitySector.yq]

theorem comm_Y_iff (U : Matrix (Fin 5) (Fin 5) ℂ) : U * Y = Y * U ↔ BlockDiag U := by
  rw [Y_twoValued]
  exact comm_twoValued_iff _ _ (by norm_num) U

theorem centraliser_Y_eq_stabiliser_P (U : Matrix (Fin 5) (Fin 5) ℂ) :
    U * Y = Y * U ↔ U * P = P * U := by
  rw [comm_Y_iff, comm_P_iff]

abbrev e35 : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv

theorem e35_inl (i : Fin 3) : (e35 (Sum.inl i)).val = i.val := rfl

theorem e35_inr (j : Fin 2) : (e35 (Sum.inr j)).val = 3 + j.val := rfl

noncomputable def blockEmb (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  reindex e35 e35 (fromBlocks A 0 0 B)

theorem blockDiag_iff_exists (U : Matrix (Fin 5) (Fin 5) ℂ) :
    BlockDiag U ↔ ∃ A B, U = blockEmb A B := by
  constructor
  · intro h
    set M := reindex e35.symm e35.symm U with hMdef
    refine ⟨M.toBlocks₁₁, M.toBlocks₂₂, ?_⟩
    have h12 : M.toBlocks₁₂ = 0 := by
      ext i j
      simp only [toBlocks₁₂, of_apply, hMdef, reindex_apply, submatrix_apply, Equiv.symm_symm,
        Matrix.zero_apply]
      exact (h (e35 (Sum.inl i)) (e35 (Sum.inr j)) (by rw [e35_inl]; exact i.isLt) (by rw [e35_inr]; omega)).1
    have h21 : M.toBlocks₂₁ = 0 := by
      ext i j
      simp only [toBlocks₂₁, of_apply, hMdef, reindex_apply, submatrix_apply, Equiv.symm_symm,
        Matrix.zero_apply]
      exact (h (e35 (Sum.inl j)) (e35 (Sum.inr i)) (by rw [e35_inl]; exact j.isLt) (by rw [e35_inr]; omega)).2
    have hM : M = fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
      rw [← h12, ← h21, fromBlocks_toBlocks]
    rw [blockEmb, ← hM, hMdef]
    ext i j
    simp
  · rintro ⟨A, B, rfl⟩ i j hi hj
    have hi' : e35.symm i = Sum.inl ⟨i.val, hi⟩ := by
      rw [Equiv.symm_apply_eq]; ext; rw [e35_inl]
    have hj' : e35.symm j = Sum.inr ⟨j.val - 3, by omega⟩ := by
      rw [Equiv.symm_apply_eq]; ext; rw [e35_inr]; simp only; omega
    simp [blockEmb, reindex_apply, hi', hj']

theorem blockEmb_conjTranspose (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (blockEmb A B)ᴴ = blockEmb Aᴴ Bᴴ := by
  simp [blockEmb, fromBlocks_conjTranspose]

theorem blockEmb_mul (A A' : Matrix (Fin 3) (Fin 3) ℂ) (B B' : Matrix (Fin 2) (Fin 2) ℂ) :
    blockEmb A B * blockEmb A' B' = blockEmb (A * A') (B * B') := by
  simp [blockEmb, fromBlocks_multiply]

theorem blockEmb_one : blockEmb 1 1 = 1 := by
  simp [blockEmb, fromBlocks_one]

theorem blockEmb_inj {A A' : Matrix (Fin 3) (Fin 3) ℂ} {B B' : Matrix (Fin 2) (Fin 2) ℂ} :
    blockEmb A B = blockEmb A' B' ↔ A = A' ∧ B = B' := by
  rw [blockEmb, blockEmb, (reindex e35 e35).injective.eq_iff, fromBlocks_inj]
  simp

theorem blockEmb_det (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (blockEmb A B).det = A.det * B.det := by
  simp [blockEmb, det_fromBlocks_zero₂₁]

theorem blockEmb_unitary_iff (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    blockEmb A B ∈ unitaryGroup (Fin 5) ℂ ↔
      A ∈ unitaryGroup (Fin 3) ℂ ∧ B ∈ unitaryGroup (Fin 2) ℂ := by
  simp only [mem_unitaryGroup_iff', star_eq_conjTranspose]
  rw [blockEmb_conjTranspose, blockEmb_mul, ← blockEmb_one, blockEmb_inj]


/-- **Main result 2a.** A unitary preserves the decomposition ℂ³ ⊕ ℂ² (commutes with the
projector P) iff it is block diagonal with blocks in U(3) and U(2). -/
theorem stabiliser_unitary (U : Matrix (Fin 5) (Fin 5) ℂ) :
    (U ∈ unitaryGroup (Fin 5) ℂ ∧ U * P = P * U) ↔
      ∃ A ∈ unitaryGroup (Fin 3) ℂ, ∃ B ∈ unitaryGroup (Fin 2) ℂ, U = blockEmb A B := by
  rw [comm_P_iff, blockDiag_iff_exists]
  constructor
  · rintro ⟨hU, A, B, rfl⟩
    obtain ⟨hA, hB⟩ := (blockEmb_unitary_iff A B).1 hU
    exact ⟨A, hA, B, hB, rfl⟩
  · rintro ⟨A, hA, B, hB, rfl⟩
    exact ⟨(blockEmb_unitary_iff A B).2 ⟨hA, hB⟩, A, B, rfl⟩

/-- **Main result 2b.** The stabiliser of the split in SU(5) is
S(U(3) × U(2)) = {(A, B) : A ∈ U(3), B ∈ U(2), det A · det B = 1}. -/
theorem stabiliser_special (U : Matrix (Fin 5) (Fin 5) ℂ) :
    (U ∈ specialUnitaryGroup (Fin 5) ℂ ∧ U * P = P * U) ↔
      ∃ A ∈ unitaryGroup (Fin 3) ℂ, ∃ B ∈ unitaryGroup (Fin 2) ℂ,
        A.det * B.det = 1 ∧ U = blockEmb A B := by
  rw [mem_specialUnitaryGroup_iff]
  constructor
  · rintro ⟨⟨hU, hdet⟩, hP⟩
    obtain ⟨A, hA, B, hB, rfl⟩ := (stabiliser_unitary U).1 ⟨hU, hP⟩
    exact ⟨A, hA, B, hB, by rw [← blockEmb_det]; exact hdet, rfl⟩
  · rintro ⟨A, hA, B, hB, hdet, rfl⟩
    obtain ⟨hU, hP⟩ := (stabiliser_unitary (blockEmb A B)).2 ⟨A, hA, B, hB, rfl⟩
    exact ⟨⟨hU, by rw [blockEmb_det]; exact hdet⟩, hP⟩

/-- **Main result 3.** The centraliser of Y in SU(5) is S(U(3) × U(2)), the stabiliser of the
split. -/
theorem centraliser_Y_special (U : Matrix (Fin 5) (Fin 5) ℂ) :
    (U ∈ specialUnitaryGroup (Fin 5) ℂ ∧ U * Y = Y * U) ↔
      ∃ A ∈ unitaryGroup (Fin 3) ℂ, ∃ B ∈ unitaryGroup (Fin 2) ℂ,
        A.det * B.det = 1 ∧ U = blockEmb A B := by
  rw [centraliser_Y_eq_stabiliser_P]
  exact stabiliser_special U

noncomputable def W : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, -1, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1]

theorem W_special : W ∈ specialUnitaryGroup (Fin 5) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff', star_eq_conjTranspose]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_five]
  · simp [W, Matrix.det_succ_row_zero, Fin.sum_univ_succ]

theorem comm_conj_iff {V : Matrix (Fin 5) (Fin 5) ℂ} (hV : V ∈ unitaryGroup (Fin 5) ℂ)
    (U D : Matrix (Fin 5) (Fin 5) ℂ) :
    U * (V * D * Vᴴ) = (V * D * Vᴴ) * U ↔ (Vᴴ * U * V) * D = D * (Vᴴ * U * V) := by
  have h1 : ∀ X, Vᴴ * (V * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hV, Matrix.one_mul]
  have h2 : ∀ X, V * (Vᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hV, Matrix.one_mul]
  have h1' : Vᴴ * V = 1 := by simpa using h1 1
  have h2' : V * Vᴴ = 1 := by simpa using h2 1
  constructor
  · intro h
    calc Vᴴ * U * V * D = Vᴴ * (U * (V * D * Vᴴ)) * V := by
          simp only [Matrix.mul_assoc, h1', Matrix.mul_one]
      _ = Vᴴ * ((V * D * Vᴴ) * U) * V := by rw [h]
      _ = D * (Vᴴ * U * V) := by simp only [Matrix.mul_assoc, h1]
  · intro h
    calc U * (V * D * Vᴴ) = V * ((Vᴴ * U * V) * D) * Vᴴ := by
          simp only [Matrix.mul_assoc, h2]
      _ = V * (D * (Vᴴ * U * V)) * Vᴴ := by rw [h]
      _ = (V * D * Vᴴ) * U := by simp only [Matrix.mul_assoc, h2', Matrix.mul_one]

theorem generic_centraliser_diagonal (d : Fin 5 → ℂ) (hd : Function.Injective d)
    (U : Matrix (Fin 5) (Fin 5) ℂ) :
    U * diagonal d = diagonal d * U ↔ U = diagonal (fun i => U i i) := by
  constructor
  · intro h
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [diagonal_apply_ne _ hij]
      have := congrFun (congrFun h i) j
      rw [mul_diagonal, diagonal_mul] at this
      have h' : (d i - d j) * U i j = 0 := by linear_combination -this
      exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 (fun e => hij (hd e)))
  · intro h
    rw [h, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; ring


/-- The split is not an invariant of the carrier: an element of SU(5) moves it. -/
theorem split_not_SU5_invariant :
    W ∈ specialUnitaryGroup (Fin 5) ℂ ∧ W * P ≠ P * W := by
  refine ⟨W_special, fun h => ?_⟩
  have := ((comm_P_iff W).1 h 2 3 (by decide) (by decide)).1
  simp [W] at this

/-! ## 4. Dynamics: the stabiliser of a generator -/

/-- A generic generator (five distinct eigenvalues) has abelian centraliser. -/
theorem generic_centraliser_abelian (d : Fin 5 → ℂ) (hd : Function.Injective d)
    (U U' : Matrix (Fin 5) (Fin 5) ℂ) (hU : U * diagonal d = diagonal d * U)
    (hU' : U' * diagonal d = diagonal d * U') : U * U' = U' * U := by
  rw [(generic_centraliser_diagonal d hd U).1 hU, (generic_centraliser_diagonal d hd U').1 hU',
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext i; ring

/-- A generator V diag(a,a,a,b,b) V* with a ≠ b (V unitary) has centraliser exactly the
V-conjugates of the block-diagonal matrices. -/
theorem degenerate_centraliser {V : Matrix (Fin 5) (Fin 5) ℂ} (hV : V ∈ unitaryGroup (Fin 5) ℂ)
    (a b : ℂ) (hab : a ≠ b) (U : Matrix (Fin 5) (Fin 5) ℂ) :
    U * (V * diagonal (fun i => if i.val < 3 then a else b) * Vᴴ) =
        (V * diagonal (fun i => if i.val < 3 then a else b) * Vᴴ) * U ↔
      ∃ A B, U = V * blockEmb A B * Vᴴ := by
  have h2 : ∀ X, V * (Vᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hV, Matrix.one_mul]
  have h2' : V * Vᴴ = 1 := by simpa using h2 1
  rw [comm_conj_iff hV, comm_twoValued_iff a b hab, blockDiag_iff_exists]
  constructor
  · rintro ⟨A, B, hAB⟩
    refine ⟨A, B, ?_⟩
    rw [← hAB]
    simp only [Matrix.mul_assoc, h2, h2', Matrix.mul_one]
  · rintro ⟨A, B, rfl⟩
    refine ⟨A, B, ?_⟩
    have h1 : ∀ X, Vᴴ * (V * X) = X := fun X => by
      rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hV,
        Matrix.one_mul]
    have h1' : Vᴴ * V = 1 := by simpa using h1 1
    simp only [Matrix.mul_assoc, h1, h1', Matrix.mul_one]

/-- A traceless generator with 3 + 2 degenerate spectrum (a, a, a, b, b) is (2b)·Y. -/
theorem traceless_degenerate_is_Y (a b : ℂ) (h : 3 * a + 2 * b = 0) :
    diagonal (fun i : Fin 5 => if i.val < 3 then a else b) = (2 * b) • Y := by
  rw [Y_twoValued, ← diagonal_smul]
  congr 1
  funext i
  by_cases hi : i.val < 3
  · simp only [hi, ite_true, Pi.smul_apply, smul_eq_mul]; linear_combination (1/3 : ℂ) * h
  · simp only [hi, ite_false, Pi.smul_apply, smul_eq_mul]; ring

end ToE.CarrierSymmetry
