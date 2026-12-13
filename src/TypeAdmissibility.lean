import Mathlib
import DetExp

/-!
# Type preservation as conservation of the type observable

`DegenerateGenerator` takes premise P3: an admissible one-particle generator is skew-Hermitian
and type-preserving (`M i j = 0` across the support/dynamical types). It derives type
preservation only for role relabellings (`gauge_preserves_type`). This file shows that, for
linear dynamics, P3 is the same statement as "the type observable is conserved". It also closes
two gaps left there: the converse "type-preserving flow ⇒ type-preserving generator", and the
cited fact that S(U(3) × U(2)) is reached by exponentials. Matrix level, `Matrix ι ι ℂ`.

`DegenerateGenerator` is not yet built in the repository, so its definitions `RoleType`,
`twoVal`, `typeProj`, `PresType`, `Admissible` and the lemmas `comm_diagonal_iff'`,
`comm_typeProj_iff`, `presType_conjTranspose` are copied verbatim (same statements). When that
module is wired in, these copies can be replaced by an import.

## 1. The type observable

The type of a mode is a future-class observable (`FutureSufficient`). In the linear setting an
observable is a Hermitian matrix, and the type observable is `T = a·P_dyn + b·P_sup` with
`a ≠ b` (`typeObs`, `typeObs_eq_proj`; Hermitian for real `a`, `b`: `typeObs_isHermitian`).

* `comm_typeObs_iff`: a matrix commutes with `T` iff it preserves type (and `comm_typeProj_iff`
  for `T = P_dyn`).

## 2. Heisenberg conservation is the commutator condition

* `HeisenbergConserved τ T`: `exp(sτ)* T exp(sτ) = T` for every real `s`.
* `commute_of_commute_exp`: if every `exp(sτ)` commutes with `T`, then `τ` does. The proof
  differentiates `s ↦ T exp(sτ) − exp(sτ) T` at `s = 0` (`hasDerivAt_exp_smul_const`).
* `heisenberg_iff`: for skew-Hermitian `τ`, `HeisenbergConserved τ T ↔ [τ, T] = 0`.
* `typeObs_conserved_iff_admissible`, `typeProj_conserved_iff_admissible`: for skew-Hermitian
  `τ`, the type observable is conserved iff `τ` is admissible.
* `typeFunctions_conserved_iff`: every function-of-type observable `diag(c (t i))` is conserved
  iff `τ` is admissible. This is the linear form of
  `FutureSufficient.class_burdens_conserved_iff` (every class burden is conserved iff the
  dynamics keeps every state inside its own class).

## 3. The converse gap

* `presType_of_presType_exp`: if every `exp(sτ)` is type-preserving, so is `τ`. No
  skew-Hermiticity is needed. `presType_exp_iff` gives both directions; `admissible_tfae`
  collects the three equivalent forms of admissibility.

## 4–5. S(U(3) × U(2)) is generated, in one step, by exponentials

* `unitary_log`: every unitary `U` is `exp L` with `L` skew-Hermitian. `L = i·arg(U)` is built by
  the continuous functional calculus (finite spectrum, so `arg` is continuous on it), and `L`
  commutes with everything that commutes with `U` and `U*`.
* `special_presType_iff_exp`: in block order (`tBlock`), a 5 × 5 matrix lies in SU(5) and
  preserves type (that is, lies in S(U(3) × U(2)), `DegenerateGenerator.typePreserving_special_iff`)
  iff it is `exp τ` for one traceless admissible `τ`. The trace of `i·arg(U)` is `2πin` because
  `det U = 1`. Adding `2πin·diag(1, 1, 1, −2, −2)` removes it without changing the exponential
  or admissibility. That works because the class sizes 3 and 2 are coprime. So the exponential
  map from traceless admissible generators onto S(U(3) × U(2)) is surjective. The citation in
  `DegenerateGenerator` is no longer needed.

## Verdict

The derivation chain for linear dynamics:

  type is a future-class observable
  → (linear setting) type is the Hermitian observable `T = a·P_dyn + b·P_sup`, `a ≠ b`
  → "admissible dynamics leaves the type observable unchanged" means
     `exp(sτ)* T exp(sτ) = T` for all `s` (Heisenberg picture)
  ⇔ `[τ, T] = 0` (`heisenberg_iff`, derivative at 0 one way, `exp` commuting the other)
  ⇔ `τ` is type-preserving (`comm_typeObs_iff`)
  ⇔ every `exp(sτ)` is type-preserving (`presType_exp_iff`).

So P3 is no longer a separate structural premise about matrix entries. It is exactly the
statement that the type observable is conserved, and every link above is proved.

The residual premise is that the type observable is among the conserved observables. In
`FutureSufficient` terms: the dynamics does not carry states between future classes of
different type. This is the hypothesis `∀ x, futureEquiv τ r (τ' x) x` of
`class_burdens_conserved_iff`, restricted to the type function. Within the linear framework it
cannot be weakened. By `typeFunctions_conserved_iff`, conserving every function of type is
equivalent to admissibility, so any derivation of P3 has to supply exactly this conservation
law. Admissibility is then "type, as a future-class observable, is a constant of the motion".
-/

open Matrix NormedSpace

namespace ToE.TypeAdmissibility

/-! ## 0. Definitions shared with `DegenerateGenerator` (copied; that module is not yet built) -/

/-- The two role types of L4. -/
inductive RoleType
  | support
  | dynamical
  deriving DecidableEq, Repr

/-- The function on types taking value `a` on dynamical and `b` on support. -/
def twoVal (a b : ℂ) : RoleType → ℂ
  | .dynamical => a
  | .support => b

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Projector onto the modes of type `k`. -/
def typeProj (t : ι → RoleType) (k : RoleType) : Matrix ι ι ℂ :=
  diagonal (fun i => if t i = k then 1 else 0)

/-- `M` changes no mode's type: `M i j = 0` whenever modes `i`, `j` have different types. -/
def PresType (t : ι → RoleType) (M : Matrix ι ι ℂ) : Prop := ∀ i j, t i ≠ t j → M i j = 0

/-- A one-particle generator is admissible when it is skew-Hermitian and preserves type. -/
def Admissible (t : ι → RoleType) (τ : Matrix ι ι ℂ) : Prop := τᴴ = -τ ∧ PresType t τ

theorem comm_diagonal_iff' (d : ι → ℂ) (M : Matrix ι ι ℂ) :
    M * diagonal d = diagonal d * M ↔ ∀ i j, d i ≠ d j → M i j = 0 := by
  constructor
  · intro h i j hij
    have := congrFun (congrFun h i) j
    rw [mul_diagonal, diagonal_mul] at this
    have : (d i - d j) * M i j = 0 := by linear_combination -this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hij)
  · intro h
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : d i = d j
    · rw [hij, mul_comm]
    · rw [h i j hij]; ring

/-- Commuting with either type projector is the same as preserving type
(`DegenerateGenerator.comm_typeProj_iff`). -/
theorem comm_typeProj_iff (t : ι → RoleType) (k : RoleType) (M : Matrix ι ι ℂ) :
    M * typeProj t k = typeProj t k * M ↔ PresType t M := by
  unfold typeProj PresType
  rw [comm_diagonal_iff']
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have : ((if t i = k then (1 : ℂ) else 0) ≠ if t j = k then 1 else 0) ↔ t i ≠ t j := by
    cases hi : t i <;> cases hj : t j <;> cases k <;> simp
  rw [this]

/-! ## 1. The type observable -/

/-- The type observable with value `a` on dynamical modes and `b` on support modes,
`a · P_dyn + b · P_sup`. -/
def typeObs (t : ι → RoleType) (a b : ℂ) : Matrix ι ι ℂ := diagonal (fun i => twoVal a b (t i))

omit [Fintype ι] in
theorem typeObs_eq_proj (t : ι → RoleType) (a b : ℂ) :
    typeObs t a b = a • typeProj t .dynamical + b • typeProj t .support := by
  unfold typeObs typeProj
  rw [← diagonal_smul, ← diagonal_smul, diagonal_add]
  congr 1
  funext i
  cases h : t i <;> simp [h, twoVal]

omit [Fintype ι] in
/-- For real `a`, `b` the type observable is Hermitian: it is an observable. -/
theorem typeObs_isHermitian (t : ι → RoleType) (a b : ℝ) : (typeObs t a b).IsHermitian := by
  unfold typeObs
  rw [IsHermitian, diagonal_conjTranspose]
  congr 1
  funext i
  cases h : t i <;> simp [h, twoVal]

/-- **The type observable separates types.** For `a ≠ b`, a matrix commutes with the type
observable iff it preserves type. -/
theorem comm_typeObs_iff (t : ι → RoleType) {a b : ℂ} (hab : a ≠ b) (M : Matrix ι ι ℂ) :
    M * typeObs t a b = typeObs t a b * M ↔ PresType t M := by
  unfold typeObs PresType
  rw [comm_diagonal_iff']
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have : twoVal a b (t i) ≠ twoVal a b (t j) ↔ t i ≠ t j := by
    cases t i <;> cases t j <;> simp [twoVal, hab, Ne.symm hab]
  rw [this]

/-! ## 2. Heisenberg conservation and the commutator -/

/-- Heisenberg-picture conservation of the observable `T` along the one-parameter group of `τ`:
`exp(sτ)* T exp(sτ) = T` for every real time `s`. -/
def HeisenbergConserved (τ T : Matrix ι ι ℂ) : Prop :=
  ∀ s : ℝ, star (exp (s • τ)) * T * exp (s • τ) = T

open scoped Matrix.Norms.L2Operator in
/-- **Derivative at 0.** If every `exp(sτ)` (real `s`) commutes with `T`, then `τ` commutes with
`T`. -/
theorem commute_of_commute_exp (τ T : Matrix ι ι ℂ)
    (h : ∀ s : ℝ, T * exp (s • τ) = exp (s • τ) * T) : T * τ = τ * T := by
  set g : ℂ → Matrix ι ι ℂ := fun u => T * exp (u • τ) - exp (u • τ) * T with hg
  have hd : HasDerivAt g (T * (exp ((0 : ℂ) • τ) * τ) - exp ((0 : ℂ) • τ) * τ * T) 0 :=
    ((hasDerivAt_exp_smul_const τ (0 : ℂ)).const_mul T).sub
      ((hasDerivAt_exp_smul_const τ (0 : ℂ)).mul_const T)
  have hdr : HasDerivAt (fun s : ℝ => g s)
      (T * (exp ((0 : ℂ) • τ) * τ) - exp ((0 : ℂ) • τ) * τ * T) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have hd' : HasDerivAt g (T * (exp ((0 : ℂ) • τ) * τ) - exp ((0 : ℂ) • τ) * τ * T)
        (((0 : ℝ) : ℂ)) := by rw [Complex.ofReal_zero]; exact hd
    have := hd'.scomp (0 : ℝ) h1
    simpa [Function.comp_def] using this
  have hzero : (fun s : ℝ => g s) = fun _ => 0 := by
    funext s
    simp only [hg]
    rw [Complex.coe_smul, h s, sub_self]
  rw [hzero] at hdr
  have := hdr.unique (hasDerivAt_const (0 : ℝ) (0 : Matrix ι ι ℂ))
  simp only [zero_smul, exp_zero, one_mul] at this
  exact sub_eq_zero.1 this

omit [Fintype ι] [DecidableEq ι] in
theorem presType_conjTranspose {t : ι → RoleType} {M : Matrix ι ι ℂ} (h : PresType t M) :
    PresType t Mᴴ := by
  intro i j hij
  simp [conjTranspose_apply, h j i (Ne.symm hij)]

/-- For skew-Hermitian `τ`, `exp(sτ)` is unitary: `exp(sτ)* exp(sτ) = 1 = exp(sτ) exp(sτ)*`. -/
theorem star_exp_mul_exp (τ : Matrix ι ι ℂ) (hτ : τᴴ = -τ) (s : ℝ) :
    star (exp (s • τ)) * exp (s • τ) = 1 ∧ exp (s • τ) * star (exp (s • τ)) = 1 := by
  have hs : star (exp (s • τ)) = exp (-(s • τ)) := by
    rw [star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul, hτ, star_trivial,
      smul_neg]
  have hdet : IsUnit (exp (s • τ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _)
  rw [hs, Matrix.exp_neg]
  exact ⟨Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet⟩

/-- **Heisenberg conservation is the commutator condition.** For a skew-Hermitian generator `τ`
and any matrix `T`, the observable `T` is conserved along `s ↦ exp(sτ)` (Heisenberg picture) iff
`[τ, T] = 0`. The forward direction differentiates at `s = 0`. -/
theorem heisenberg_iff (τ T : Matrix ι ι ℂ) (hτ : τᴴ = -τ) :
    HeisenbergConserved τ T ↔ T * τ = τ * T := by
  constructor
  · intro h
    apply commute_of_commute_exp
    intro s
    obtain ⟨h1, h2⟩ := star_exp_mul_exp τ hτ s
    have := congrArg (fun X => exp (s • τ) * X) (h s)
    rw [← this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  · intro h s
    have hc : Commute (s • τ) T := (Commute.smul_left (h.symm : Commute τ T) s)
    have hE : exp (s • τ) * T = T * exp (s • τ) := hc.exp_left.eq
    rw [Matrix.mul_assoc, ← hE, ← Matrix.mul_assoc, (star_exp_mul_exp τ hτ s).1, Matrix.one_mul]

/-- **P3 for linear dynamics = conservation of the type observable.** For a skew-Hermitian
generator `τ` and any type observable `a·P_dyn + b·P_sup` with `a ≠ b`: the type observable is
conserved in the Heisenberg picture iff `τ` is admissible (type-preserving). -/
theorem typeObs_conserved_iff_admissible (t : ι → RoleType) (τ : Matrix ι ι ℂ) (hτ : τᴴ = -τ)
    {a b : ℂ} (hab : a ≠ b) :
    HeisenbergConserved τ (typeObs t a b) ↔ Admissible t τ := by
  rw [heisenberg_iff τ _ hτ, eq_comm, comm_typeObs_iff t hab]
  exact ⟨fun h => ⟨hτ, h⟩, fun h => h.2⟩

/-- The same with the dynamical projector as the type observable. -/
theorem typeProj_conserved_iff_admissible (t : ι → RoleType) (k : RoleType) (τ : Matrix ι ι ℂ)
    (hτ : τᴴ = -τ) : HeisenbergConserved τ (typeProj t k) ↔ Admissible t τ := by
  rw [heisenberg_iff τ _ hτ, eq_comm, comm_typeProj_iff]
  exact ⟨fun h => ⟨hτ, h⟩, fun h => h.2⟩

/-- **The linear form of `FutureSufficient.class_burdens_conserved_iff`.** Every observable that
is a function of type (`diag(c (t i))`) is conserved by `τ` iff `τ` keeps every mode inside its
own type class (is type-preserving). -/
theorem typeFunctions_conserved_iff (t : ι → RoleType) (τ : Matrix ι ι ℂ) (hτ : τᴴ = -τ) :
    (∀ c : RoleType → ℂ, HeisenbergConserved τ (diagonal (fun i => c (t i)))) ↔
      Admissible t τ := by
  constructor
  · intro h
    have := h (twoVal 1 0)
    exact (typeObs_conserved_iff_admissible t τ hτ one_ne_zero).1 this
  · intro h c
    rw [heisenberg_iff τ _ hτ, eq_comm, comm_diagonal_iff']
    intro i j hij
    exact h.2 i j fun e => hij (by rw [e])

/-! ## 3. The converse gap: type-preserving flow ⇒ type-preserving generator -/

/-- **Converse of `exp_admissible`.** If every `exp(sτ)` (real `s`) is type-preserving, so is
`τ`. No skew-Hermiticity is needed. -/
theorem presType_of_presType_exp (t : ι → RoleType) (τ : Matrix ι ι ℂ)
    (h : ∀ s : ℝ, PresType t (exp (s • τ))) : PresType t τ := by
  rw [← comm_typeProj_iff t .dynamical]
  refine (commute_of_commute_exp τ _ fun s => ?_).symm
  exact ((comm_typeProj_iff t .dynamical _).2 (h s)).symm

/-- Both directions: the one-parameter group is type-preserving iff the generator is. -/
theorem presType_exp_iff (t : ι → RoleType) (τ : Matrix ι ι ℂ) :
    (∀ s : ℝ, PresType t (exp (s • τ))) ↔ PresType t τ := by
  refine ⟨presType_of_presType_exp t τ, fun h s => ?_⟩
  have hc0 : Commute (typeProj t .dynamical) τ := ((comm_typeProj_iff t .dynamical τ).2 h).symm
  have hc : Commute (typeProj t .dynamical) (s • τ) := hc0.smul_right s
  rw [← comm_typeProj_iff t .dynamical]
  exact hc.exp_right.symm.eq

/-- Admissibility of a skew-Hermitian generator, three equivalent ways: type-preserving
generator, type-preserving one-parameter group, conserved type observable. -/
theorem admissible_tfae (t : ι → RoleType) (τ : Matrix ι ι ℂ) (hτ : τᴴ = -τ) :
    (Admissible t τ ↔ ∀ s : ℝ, PresType t (exp (s • τ))) ∧
    (Admissible t τ ↔ HeisenbergConserved τ (typeProj t .dynamical)) := by
  refine ⟨?_, (typeProj_conserved_iff_admissible t _ τ hτ).symm⟩
  rw [presType_exp_iff]
  exact ⟨fun h => h.2, fun h => ⟨hτ, h⟩⟩

/-! ## 4. Logarithm of a unitary commuting with given matrices -/

section Log

open scoped Matrix.Norms.L2Operator

/-- Every unitary matrix `U` is `exp L` with `L` skew-Hermitian, and `L` commutes with every matrix
that commutes with `U` and `U*` (spectral calculus: `L = i·arg(U)`). -/
theorem unitary_log (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    ∃ L : Matrix ι ι ℂ, Lᴴ = -L ∧ exp L = U ∧
      ∀ M : Matrix ι ι ℂ, U * M = M * U → star U * M = M * star U → L * M = M * L := by
  have hn : IsStarNormal U := isStarNormal_of_mem_unitary hU
  set f : ℂ → ℂ := fun z => Complex.I * (Complex.arg z : ℂ) with hf
  have hcont : ContinuousOn f (spectrum ℂ U) := (Matrix.finite_spectrum U).continuousOn f
  refine ⟨cfc f U, ?_, ?_, ?_⟩
  · rw [← star_eq_conjTranspose, ← cfc_star f U, ← cfc_neg f U]
    apply cfc_congr
    intro z _
    simp [hf]
  · have hcont' : ContinuousOn Complex.exp (f '' spectrum ℂ U) :=
      Complex.continuous_exp.continuousOn
    rw [← CFC.complex_exp_eq_normedSpace_exp (a := cfc f U), ← cfc_comp Complex.exp f U]
    conv_rhs => rw [← cfc_id' ℂ U]
    apply cfc_congr
    intro z hz
    have h1 : ‖z‖ = 1 := by simpa using spectrum.subset_circle_of_unitary hU hz
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [h1, Complex.ofReal_one, one_mul] at this
    simp only [Function.comp_apply, hf]
    rw [mul_comm]
    exact this
  · intro M h1 h2
    exact (Commute.cfc (a := U) (b := M) h1 h2 f).eq

end Log

end Generic

/-! ## 5. S(U(3) × U(2)) is the image of traceless admissible generators -/

/-- The L4 typing in block order: modes 0–2 dynamical, 3–4 support. -/
def tBlock : Fin 5 → RoleType := fun i => if i.val < 3 then .dynamical else .support

/-- The integer type-scalar correction `diag(1, 1, 1, −2, −2)`, of trace −1. -/
def corr : Fin 5 → ℂ := fun i => if i.val < 3 then 1 else -2

theorem corr_sum : ∑ i, corr i = -1 := by
  simp [Fin.sum_univ_five, corr]; norm_num

/-- `exp` of an admissible generator is a type-preserving unitary; if it is traceless, the
exponential has determinant one. -/
theorem exp_traceless_admissible (τ : Matrix (Fin 5) (Fin 5) ℂ) (hτ : Admissible tBlock τ)
    (htr : τ.trace = 0) :
    exp τ ∈ specialUnitaryGroup (Fin 5) ℂ ∧ PresType tBlock (exp τ) := by
  have h1 := star_exp_mul_exp τ hτ.1 1
  simp only [one_smul] at h1
  refine ⟨mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩, ?_⟩
  · exact Unitary.mem_iff.2 h1
  · have hH : ((-Complex.I) • τ).IsHermitian := by
      unfold IsHermitian
      rw [conjTranspose_smul, hτ.1]
      simp
    have hτH : τ = Complex.I • ((-Complex.I) • τ) := by
      rw [smul_smul]; simp
    rw [hτH, ToE.DetExp.det_exp_smul_hermitian _ hH, trace_smul, htr]
    simp
  · have := (presType_exp_iff tBlock τ).2 hτ.2 1
    simpa using this

/-- **Every element of S(U(3) × U(2)) is `exp τ` of a traceless admissible generator**, so
S(U(3) × U(2)) is exactly the set of time-one maps of traceless admissible dynamics. -/
theorem special_presType_iff_exp (U : Matrix (Fin 5) (Fin 5) ℂ) :
    (U ∈ specialUnitaryGroup (Fin 5) ℂ ∧ PresType tBlock U) ↔
      ∃ τ, Admissible tBlock τ ∧ τ.trace = 0 ∧ exp τ = U := by
  constructor
  · rintro ⟨hU, hP⟩
    obtain ⟨hUu, hdet⟩ := mem_specialUnitaryGroup_iff.1 hU
    obtain ⟨L, hLs, hLe, hLc⟩ := unitary_log U hUu
    set P := typeProj tBlock .dynamical
    have hUP : U * P = P * U := (comm_typeProj_iff tBlock _ U).2 hP
    have hUsP : star U * P = P * star U := by
      rw [star_eq_conjTranspose]
      exact (comm_typeProj_iff tBlock _ _).2 (presType_conjTranspose hP)
    have hLP : PresType tBlock L :=
      (comm_typeProj_iff tBlock _ L).1 (hLc P hUP hUsP)
    -- the trace of `L` is an integer multiple of 2πi
    have hH : ((-Complex.I) • L).IsHermitian := by
      unfold IsHermitian
      rw [conjTranspose_smul, hLs]
      simp
    have hLH : L = Complex.I • ((-Complex.I) • L) := by
      rw [smul_smul]; simp
    have hexp : Complex.exp L.trace = 1 := by
      have := ToE.DetExp.det_exp_smul_hermitian _ hH Complex.I
      rw [← hLH, hLe, hdet, trace_smul, smul_eq_mul, ← mul_assoc] at this
      simpa using this.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
    set c : ℂ := n * (2 * Real.pi * Complex.I) with hc
    set D : Matrix (Fin 5) (Fin 5) ℂ := diagonal (fun i => c * corr i) with hD
    have hDc : L * D = D * L := by
      rw [hD, comm_diagonal_iff']
      intro i j hij
      apply hLP
      intro e
      apply hij
      unfold tBlock at e
      by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;> simp [hi, hj, corr] at e ⊢
    refine ⟨L + D, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [conjTranspose_add, hLs, hD, diagonal_conjTranspose, neg_add]
      congr 1
      ext i j
      by_cases h : i = j
      · subst h
        simp only [diagonal_apply_eq, Matrix.neg_apply, Pi.star_apply, star_mul', hc, corr]
        split_ifs <;> simp
      · simp [diagonal_apply_ne _ h]
    · intro i j hij
      have hne : i ≠ j := fun e => hij (by rw [e])
      rw [Matrix.add_apply, hLP i j hij, hD, diagonal_apply_ne _ hne, add_zero]
    · rw [trace_add, hD, trace_diagonal, ← Finset.mul_sum, corr_sum, hn]
      ring
    · rw [Matrix.exp_add_of_commute _ _ hDc, hLe, hD, Matrix.exp_diagonal]
      have : NormedSpace.exp (fun i => c * corr i) = (1 : Fin 5 → ℂ) := by
        funext i
        rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ, Pi.one_apply, Complex.exp_eq_one_iff]
        by_cases h : i.val < 3
        · exact ⟨n, by simp [hc, corr, h]⟩
        · exact ⟨-2 * n, by simp [hc, corr, h]; ring⟩
      rw [this]
      simp
  · rintro ⟨τ, hτ, htr, rfl⟩
    exact exp_traceless_admissible τ hτ htr

end ToE.TypeAdmissibility
