import Mathlib
import TypeConservation

/-!
# How the re-presentation acts: deriving M1 and M2 from one generator

`TypeConservation` reduced type conservation to gauge invariance plus two modelling premises
on the re-presentation group `G`: (M1) its fixed space is the support span, and (M2) it acts on
all dynamical modes by one common phase. This file asks what M1 and M2 say about the
*generator* of the re-presentation, and which premise about that generator yields them.

## Route A: one generator

Model the re-presentations as a one-parameter group `flow q s = diag(exp(i s q_k))`, generated
by a real charge `q` read on each mode (`flowGroup q`).

* `comm_preserves_eigenspace`: any `τ` commuting with any `Q` maps each eigenspace of `Q` into
  itself; for diagonal `Q` the converse holds (`comm_diagonal_iff'`).
* `fix_flowGroup`: the fixed space is the span of the modes with zero charge.
  `equivariant_flowGroup_iff`: `τ` commutes with the whole flow iff `τ` vanishes between modes of
  different charge; `equivariant_flowGroup_iff_comm`: iff `[τ, Q] = 0`.
* `M1_iff`: M1 holds iff the zero-charge modes are exactly the support modes.
* `levels_iff`, `M2_iff`: the commutant of the flow is exactly the type-preserving matrices iff
  the level sets of the charge are exactly the type classes.
* `M1_M2_iff_typeCharge` (main): given one dynamical mode, M1 and M2 together hold iff
  `q = f ∘ type` with `f support = 0` and `f dynamical = c ≠ 0`. That is: M1 and M2 say exactly
  that the generator acts on a mode only through its type, and is zero on support.
* `flowGroup_eq_phaseGroup`: such a flow is exactly the uniform phase group of
  `TypeConservation`. `typeCharge_conserved_traceless_iff`: with it, the traceless charges
  conserved by every gauge-invariant skew generator are exactly the multiples of hypercharge
  (role order O, R, A, C, F). `M1_conserves_hypercharge`: M1 alone gives conservation of Y.
* Countermodels. `qIndep = (1, 2, 3, 0, 0)` (block order) satisfies M1 (`qIndep_M1`), is not a
  function of type (`qIndep_not_typeFunction`), fails M2 (`qIndep_not_M2`), and its flow
  conserves `X₀ = diag(1, −1, 0, 0, 0)`, not a multiple of Y (`qIndep_conserves_X₀`). The
  independent sign flips of `TypeConservation` are flows of per-mode number charges
  (`signFlip_mem_flowGroup`), which are not functions of type (`modeCharge_not_typeFunction`).

## Route B: type-blindness from relabelling symmetry

* `diag_comm_relabellings_iff`: a diagonal generator commutes with every type-preserving
  relabelling of modes iff it is constant on each type class. `typeFunction_of_relabelling`.
* `M2_of_M1_relabelling` (main): M1 plus invariance of the (diagonal) generator under
  type-preserving relabellings gives M2, hence uniqueness of Y
  (`relabelling_conserved_traceless_iff`).
* Without diagonality relabelling invariance is weaker: `relabelling_invariant_entries`
  (a relabelling-invariant `Q` satisfies `Q (σ i) (σ j) = Q i j`), and the block-order
  `QJ = P_dyn + J_dyn` (all-ones on the dynamical block) commutes with every type-preserving
  relabelling (`QJ_comm_relabellings`), has kernel exactly the support span (`QJ_ker`, M1 at
  generator level), but does not commute with the admissible rotation `τRot` (`QJ_not_M2`).
* Native status of the premise. The repository does not supply relabelling symmetry of the
  dynamical roles: a native operation (restriction to the possibilities in use) preserves R and C
  on every snapshot but changes F on some (`dynamical_roles_not_interchangeable`). What the
  native arena does supply is that one arena move can change R, C and F at once while O and A
  are untouched (`joint_move`); this shows a single re-presentation can act on all dynamical
  conditions together, not that every re-presentation does so uniformly.

## Verdict

M1 and M2 are equivalent (`M1_M2_iff_typeCharge`) to one statement about the generator of the
re-presentation: it is a function of the role type alone, zero on support and nonzero on
dynamical. M1 by itself is the zero-set half ("support conditions are invariant", the linear
reading of `typing_from_attainment`); M2 is the type-blindness half ("within a type the
re-presentation does not distinguish roles"). Type-blindness follows from M1 together with
relabelling invariance of a diagonal generator (`M2_of_M1_relabelling`). Neither diagonality nor
relabelling invariance is derived from the native structure here, and the native structure
does distinguish F from R and C by restriction, so M2 remains a premise: it is now the single,
sharp premise "the re-presentation generator is a function of type". Countermodels:
`qIndep` (M1 without M2, generator not a type function), `QJ` (relabelling-invariant and M1 at
generator level, but not diagonal, M2 fails).
-/

open Matrix

namespace ToE.ReprAction

open ToE.DegenerateGenerator ToE.TypeConservation

/-! ## Generic facts -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A matrix commuting with `Q` maps each eigenspace of `Q` into itself. -/
theorem comm_preserves_eigenspace (Q τ : Matrix ι ι ℂ) (h : τ * Q = Q * τ) (μ : ℂ)
    (v : ι → ℂ) (hv : Q *ᵥ v = μ • v) : Q *ᵥ (τ *ᵥ v) = μ • (τ *ᵥ v) := by
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, hv, mulVec_smul]

/-- The re-presentation at parameter `s` generated by the real mode charge `q`. -/
noncomputable def flow (q : ι → ℝ) (s : ℝ) : Matrix ι ι ℂ :=
  diagonal (fun i => Complex.exp (Complex.I * ((s : ℂ) * (q i : ℂ))))

/-- The one-parameter re-presentation group generated by `q`. -/
def flowGroup (q : ι → ℝ) : Set (Matrix ι ι ℂ) := {g | ∃ s : ℝ, g = flow q s}

theorem half_turn (a : ℝ) (ha : a ≠ 0) :
    Complex.exp (Complex.I * (((Real.pi / a : ℝ) : ℂ) * (a : ℂ))) = -1 := by
  have : Complex.I * (((Real.pi / a : ℝ) : ℂ) * (a : ℂ)) = (Real.pi : ℂ) * Complex.I := by
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    push_cast; field_simp
  rw [this, Complex.exp_pi_mul_I]

theorem flow_sep (a b : ℝ) (hab : a ≠ b) : ∃ s : ℝ,
    Complex.exp (Complex.I * ((s : ℂ) * (a : ℂ))) ≠
      Complex.exp (Complex.I * ((s : ℂ) * (b : ℂ))) := by
  refine ⟨Real.pi / (a - b), fun heq => ?_⟩
  have hsplit : Complex.I * (((Real.pi / (a - b) : ℝ) : ℂ) * (a : ℂ)) =
      Complex.I * (((Real.pi / (a - b) : ℝ) : ℂ) * (b : ℂ)) +
        Complex.I * (((Real.pi / (a - b) : ℝ) : ℂ) * ((a - b : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, half_turn _ (sub_ne_zero.2 hab)] at heq
  have h2 : (2 : ℂ) * Complex.exp (Complex.I * (((Real.pi / (a - b) : ℝ) : ℂ) * (b : ℂ))) = 0 := by
    linear_combination -heq
  rcases mul_eq_zero.1 h2 with h | h
  · norm_num at h
  · exact Complex.exp_ne_zero _ h

/-- **Fixed space of a flow**: the span of the zero-charge modes. -/
theorem fix_flowGroup (q : ι → ℝ) : TypeConservation.Fix (flowGroup q) = {v | ∀ i, q i ≠ 0 → v i = 0} := by
  ext v
  constructor
  · intro hv i hi
    have := congrFun (hv _ ⟨Real.pi / q i, rfl⟩) i
    rw [flow, mulVec_diagonal, half_turn _ hi] at this
    linear_combination (-(1 / 2) : ℂ) * this
  · rintro hv g ⟨s, rfl⟩
    funext i
    rw [flow, mulVec_diagonal]
    by_cases h : q i = 0
    · simp [h]
    · rw [hv i h, mul_zero]

/-- **Commutant of a flow**: `τ` commutes with every `flow q s` iff it vanishes between modes of
different charge. -/
theorem equivariant_flowGroup_iff (q : ι → ℝ) (τ : Matrix ι ι ℂ) :
    Equivariant (flowGroup q) τ ↔ ∀ i j, q i ≠ q j → τ i j = 0 := by
  constructor
  · intro h i j hij
    obtain ⟨s, hs⟩ := flow_sep _ _ hij
    exact (comm_diagonal_iff' _ τ).1 (h _ ⟨s, rfl⟩) i j hs
  · rintro h g ⟨s, rfl⟩
    exact (comm_diagonal_iff' _ τ).2 fun i j hd => h i j fun e => hd (by simp only [e])

/-- Equivariance under the whole flow is commuting with its generator. -/
theorem equivariant_flowGroup_iff_comm (q : ι → ℝ) (τ : Matrix ι ι ℂ) :
    Equivariant (flowGroup q) τ ↔
      τ * diagonal (fun i => (q i : ℂ)) = diagonal (fun i => (q i : ℂ)) * τ := by
  rw [equivariant_flowGroup_iff, comm_diagonal_iff']
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Ne, Ne, Complex.ofReal_inj]

/-- **M1 for a flow**: the fixed space is the support span iff the zero-charge modes are exactly
the support modes. -/
theorem M1_iff (t : ι → RoleType) (q : ι → ℝ) :
    TypeConservation.Fix (flowGroup q) = TypeSubspace t .support ↔ ∀ i, (q i = 0 ↔ t i = .support) := by
  rw [fix_flowGroup]
  constructor
  · intro h i
    constructor
    · intro hq
      by_contra hs
      have hmem : (Pi.single i 1 : ι → ℂ) ∈ {v : ι → ℂ | ∀ i, q i ≠ 0 → v i = 0} := by
        intro j hj
        have : j ≠ i := fun e => hj (e ▸ hq)
        simp [this]
      rw [h] at hmem
      simpa using hmem i hs
    · intro hs
      by_contra hq
      have hmem : (Pi.single i 1 : ι → ℂ) ∈ TypeSubspace t .support := by
        intro j hj
        have : j ≠ i := fun e => hj (e ▸ hs)
        simp [this]
      rw [← h] at hmem
      simpa using hmem i hq
  · intro h
    ext v
    show (∀ i, q i ≠ 0 → v i = 0) ↔ (∀ i, t i ≠ .support → v i = 0)
    exact forall_congr' fun i => by rw [Ne, Ne, h i]

omit [Fintype ι] in
/-- **Commutant equals type preservation iff levels equal types.** -/
theorem levels_iff {α : Type*} (t : ι → RoleType) (d : ι → α) :
    (∀ τ : Matrix ι ι ℂ, (∀ i j, d i ≠ d j → τ i j = 0) ↔ PresType t τ) ↔
      ∀ i j, (d i = d j ↔ t i = t j) := by
  constructor
  · intro h i j
    constructor
    · intro hd
      by_contra ht
      have := (h (single i j 1)).1 (fun a b hab => by
        rw [single_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact (hab hd).elim) i j ht
      simp at this
    · intro ht
      by_contra hd
      have := (h (single i j 1)).2 (fun a b hab => by
        rw [single_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact (hab ht).elim) i j hd
      simp at this
  · intro h τ
    unfold PresType
    exact forall_congr' fun i => forall_congr' fun j => by rw [Ne, Ne, h i j]

/-- **M2 for a flow**: its commutant is exactly the type-preserving matrices iff the charge
levels are exactly the type classes. -/
theorem M2_iff (t : ι → RoleType) (q : ι → ℝ) :
    (∀ τ, Equivariant (flowGroup q) τ ↔ PresType t τ) ↔ ∀ i j, (q i = q j ↔ t i = t j) := by
  simp_rw [equivariant_flowGroup_iff]
  exact levels_iff t q

/-- The charge that is `c` on dynamical modes and `0` on support modes. -/
def typeCharge (c : ℝ) : RoleType → ℝ
  | .dynamical => c
  | .support => 0

/-- **M1 and M2 together say exactly: the generator is a function of type, zero on support and
nonzero on dynamical.** -/
theorem M1_M2_iff_typeCharge (t : ι → RoleType) (q : ι → ℝ) (i₀ : ι)
    (h₀ : t i₀ = .dynamical) :
    (TypeConservation.Fix (flowGroup q) = TypeSubspace t .support ∧
        ∀ τ, Equivariant (flowGroup q) τ ↔ PresType t τ) ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∀ i, q i = typeCharge c (t i) := by
  rw [M1_iff, M2_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨q i₀, fun h0 => ?_, fun i => ?_⟩
    · have := (h1 i₀).1 h0; rw [h₀] at this; cases this
    · cases ht : t i
      · exact (h1 i).2 ht
      · exact (h2 i i₀).2 (by rw [ht, h₀])
  · rintro ⟨c, hc, hq⟩
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · rw [hq i]; cases t i <;> simp [typeCharge, hc]
    · rw [hq i, hq j]; cases t i <;> cases t j <;> simp [typeCharge, hc, Ne.symm hc]

omit [Fintype ι] in
/-- A type-charge flow is exactly the uniform phase group of `TypeConservation`. -/
theorem flowGroup_eq_phaseGroup (t : ι → RoleType) {c : ℝ} (hc : c ≠ 0) :
    flowGroup (fun i => typeCharge c (t i)) = phaseGroup t := by
  ext g
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨Complex.exp (((s * c : ℝ) : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
    rw [flow, phaseRep]
    congr 1; funext i
    cases t i
    · simp [typeCharge]
    · simp only [typeCharge, ↓reduceIte]; push_cast; ring_nf
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Complex.arg z / c, ?_⟩
    rw [flow, phaseRep]
    congr 1; funext i
    cases t i
    · simp [typeCharge]
    · simp only [typeCharge, ↓reduceIte]
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
      have e : Complex.I * (((Complex.arg z / c : ℝ) : ℂ) * (c : ℂ)) =
          (Complex.arg z : ℂ) * Complex.I := by
        push_cast; field_simp
      rw [e]
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hz] at this
      simpa using this.symm

end Generic

/-! ## Role order: hypercharge -/

/-- M1 alone gives conservation of hypercharge. -/
theorem M1_conserves_hypercharge (q : Fin 5 → ℝ) (hM1 : ∀ i, (q i = 0 ↔ tRole i = .support))
    (τ : Matrix (Fin 5) (Fin 5) ℂ) (hskew : τᴴ = -τ) (hτ : Equivariant (flowGroup q) τ) :
    diagonal yRole * τ = τ * diagonal yRole :=
  equivariant_conserves_hypercharge _ ((M1_iff tRole q).2 hM1) τ hskew hτ

theorem tRole_one : tRole 1 = .dynamical := by decide

/-- **Uniqueness of hypercharge from a type-charge generator.** -/
theorem typeCharge_conserved_traceless_iff {c : ℝ} (hc : c ≠ 0) (X : Matrix (Fin 5) (Fin 5) ℂ) :
    ((∀ τ : Matrix (Fin 5) (Fin 5) ℂ, τᴴ = -τ →
        Equivariant (flowGroup (fun i => typeCharge c (tRole i))) τ → X * τ = τ * X) ∧
        X.trace = 0) ↔ ∃ s : ℂ, X = s • diagonal yRole := by
  have hM2 := ((M1_M2_iff_typeCharge tRole _ 1 tRole_one).2 ⟨c, hc, fun _ => rfl⟩).2
  rw [← role_conserved_traceless_iff]
  exact and_congr_left fun _ =>
    ⟨fun h τ hτ => h τ hτ.1 ((hM2 τ).2 hτ.2), fun h τ hs he => h τ ⟨hs, (hM2 τ).1 he⟩⟩

/-! ## Countermodels to M2 at the generator level -/

/-- Independent charges on the three dynamical modes (block order). -/
noncomputable def qIndep : Fin 5 → ℝ := ![1, 2, 3, 0, 0]

theorem qIndep_M1 : TypeConservation.Fix (flowGroup qIndep) = TypeSubspace tBlock .support := by
  rw [M1_iff]
  intro i; fin_cases i <;> norm_num [qIndep, tBlock]

theorem qIndep_not_typeFunction : ¬ ∃ f : RoleType → ℝ, ∀ i, qIndep i = f (tBlock i) := by
  rintro ⟨f, hf⟩
  have h0 := hf 0
  have h1 := hf 1
  have e : tBlock 0 = tBlock 1 := by decide
  rw [e] at h0
  have : qIndep 0 = qIndep 1 := by rw [h0, h1]
  norm_num [qIndep] at this

theorem qIndep_not_M2 : ¬ ∀ τ, Equivariant (flowGroup qIndep) τ ↔ PresType tBlock τ := by
  intro h
  have := (equivariant_flowGroup_iff qIndep τRot).1 ((h τRot).2 τRot_admissible.2) 0 1
    (by norm_num [qIndep])
  simp [τRot] at this

theorem qIndep_conserves_X₀ (τ : Matrix (Fin 5) (Fin 5) ℂ)
    (h : Equivariant (flowGroup qIndep) τ) : X₀ * τ = τ * X₀ := by
  refine ((comm_diagonal_iff' _ τ).2 fun i j hd => ?_).symm
  refine (equivariant_flowGroup_iff qIndep τ).1 h i j ?_
  fin_cases i <;> fin_cases j <;> simp [qIndep] at hd ⊢

section Generic2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number charge of a single dynamical mode `k`. -/
def modeCharge (t : ι → RoleType) (k : ι) : ι → ℝ :=
  fun i => if i = k ∧ t i = .dynamical then 1 else 0

omit [Fintype ι] in
/-- The independent sign flips are half-turns of per-mode number charges. -/
theorem signFlip_mem_flowGroup (t : ι → RoleType) (k : ι) :
    signFlip t k ∈ flowGroup (modeCharge t k) := by
  refine ⟨Real.pi, ?_⟩
  rw [signFlip, flow]
  congr 1; funext i
  by_cases h : i = k ∧ t i = .dynamical
  · obtain ⟨rfl, hd⟩ := h
    have hm : (modeCharge t i i : ℂ) = 1 := by simp [modeCharge, hd]
    have hi : (if i = i ∧ t i = .dynamical then (-1 : ℂ) else 1) = -1 := by simp [hd]
    rw [hm, hi, mul_one, mul_comm, Complex.exp_pi_mul_I]
  · simp [modeCharge, h]

omit [Fintype ι] in
/-- A per-mode number charge is not a function of type once two dynamical modes exist. -/
theorem modeCharge_not_typeFunction (t : ι → RoleType) (k k' : ι) (hne : k ≠ k')
    (hk : t k = .dynamical) (hk' : t k' = .dynamical) :
    ¬ ∃ f : RoleType → ℝ, ∀ i, modeCharge t k i = f (t i) := by
  rintro ⟨f, hf⟩
  have a := hf k
  have b := hf k'
  rw [hk] at a; rw [hk'] at b
  simp [modeCharge, hk, Ne.symm hne] at a b
  rw [← a] at b; norm_num at b

/-! ## Route B: type-blindness from relabelling invariance -/

/-- **A diagonal generator commutes with every type-preserving relabelling iff it is constant on
each type class.** -/
theorem diag_comm_relabellings_iff (t : ι → RoleType) (d : ι → ℂ) :
    (∀ σ : ι ≃ ι, (∀ k, t (σ k) = t k) → permMat σ * diagonal d = diagonal d * permMat σ) ↔
      ∀ i j, t i = t j → d i = d j := by
  constructor
  · intro h i j hij
    have hσ : ∀ k, t (Equiv.swap i j k) = t k := by
      intro k
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · subst h1; exact hij.symm
      · subst h2; exact hij
      · rfl
    have := congrFun (congrFun (h _ hσ) j) i
    rw [mul_diagonal, diagonal_mul] at this
    simpa [permMat, Equiv.swap_apply_left] using this
  · intro h σ hσ
    ext a b
    rw [mul_diagonal, diagonal_mul]
    simp only [permMat]
    split_ifs with e
    · subst e; rw [one_mul, mul_one, h b (σ b) (hσ b).symm]
    · simp

omit [DecidableEq ι] in
/-- Constant on type classes means a function of type. -/
theorem typeFunction_of_classConst (t : ι → RoleType) (q : ι → ℝ)
    (h : ∀ i j, t i = t j → q i = q j) : ∃ f : RoleType → ℝ, ∀ i, q i = f (t i) := by
  classical
  refine ⟨fun k => if hk : ∃ i, t i = k then q hk.choose else 0, fun i => ?_⟩
  have hk : ∃ i', t i' = t i := ⟨i, rfl⟩
  simp only [hk, dite_true]
  exact h i hk.choose hk.choose_spec.symm

theorem typeFunction_of_relabelling (t : ι → RoleType) (q : ι → ℝ)
    (h : ∀ σ : ι ≃ ι, (∀ k, t (σ k) = t k) →
      permMat σ * diagonal (fun i => (q i : ℂ)) = diagonal (fun i => (q i : ℂ)) * permMat σ) :
    ∃ f : RoleType → ℝ, ∀ i, q i = f (t i) :=
  typeFunction_of_classConst t q fun i j hij => by
    exact_mod_cast (diag_comm_relabellings_iff t _).1 h i j hij

/-- **Route B: M1 plus relabelling invariance of the generator gives M2.** -/
theorem M2_of_M1_relabelling (t : ι → RoleType) (q : ι → ℝ) (i₀ : ι)
    (h₀ : t i₀ = .dynamical) (hM1 : TypeConservation.Fix (flowGroup q) = TypeSubspace t .support)
    (hrel : ∀ σ : ι ≃ ι, (∀ k, t (σ k) = t k) →
      permMat σ * diagonal (fun i => (q i : ℂ)) = diagonal (fun i => (q i : ℂ)) * permMat σ) :
    ∀ τ, Equivariant (flowGroup q) τ ↔ PresType t τ := by
  have hconst := (diag_comm_relabellings_iff t _).1 hrel
  have h1 := (M1_iff t q).1 hM1
  refine ((M1_M2_iff_typeCharge t q i₀ h₀).2 ⟨q i₀, fun h0 => ?_, fun i => ?_⟩).2
  · have := (h1 i₀).1 h0; rw [h₀] at this; cases this
  · cases ht : t i
    · exact (h1 i).2 ht
    · exact_mod_cast hconst i i₀ (by rw [ht, h₀])

/-- A relabelling-invariant matrix has `Q (σ i) (σ j) = Q i j`. -/
theorem relabelling_invariant_entries (Q : Matrix ι ι ℂ) (σ : ι ≃ ι)
    (h : permMat σ * Q = Q * permMat σ) (i j : ι) : Q (σ i) (σ j) = Q i j := by
  have := congrFun (congrFun h (σ i)) j
  simp only [mul_apply, permMat, σ.injective.eq_iff, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    at this
  exact this.symm

/-- Conversely, entrywise invariance gives commutation. -/
theorem comm_of_invariant_entries (Q : Matrix ι ι ℂ) (σ : ι ≃ ι)
    (h : ∀ i j, Q (σ i) (σ j) = Q i j) : permMat σ * Q = Q * permMat σ := by
  ext a b
  have e : ∀ c, (a = σ c) ↔ (c = σ.symm a) := fun c => by
    rw [Equiv.eq_symm_apply]; exact eq_comm
  simp only [mul_apply, permMat, e, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have := h (σ.symm a) b
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

end Generic2

/-- Uniqueness of Y under Route B (role order). -/
theorem relabelling_conserved_traceless_iff (q : Fin 5 → ℝ)
    (hM1 : TypeConservation.Fix (flowGroup q) = TypeSubspace tRole .support)
    (hrel : ∀ σ : Fin 5 ≃ Fin 5, (∀ k, tRole (σ k) = tRole k) →
      permMat σ * diagonal (fun i => (q i : ℂ)) = diagonal (fun i => (q i : ℂ)) * permMat σ)
    (X : Matrix (Fin 5) (Fin 5) ℂ) :
    ((∀ τ : Matrix (Fin 5) (Fin 5) ℂ, τᴴ = -τ → Equivariant (flowGroup q) τ → X * τ = τ * X) ∧
        X.trace = 0) ↔ ∃ s : ℂ, X = s • diagonal yRole := by
  have hM2 := M2_of_M1_relabelling tRole q 1 tRole_one hM1 hrel
  rw [← role_conserved_traceless_iff]
  exact and_congr_left fun _ =>
    ⟨fun h τ hτ => h τ hτ.1 ((hM2 τ).2 hτ.2), fun h τ hs he => h τ ⟨hs, (hM2 τ).1 he⟩⟩

/-! ## A relabelling-invariant non-diagonal generator: M1 without M2 -/

/-- `P_dyn + J_dyn` in block order: 2 on the dynamical diagonal, 1 off it, 0 elsewhere. -/
def QJ : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => if tBlock i = .dynamical ∧ tBlock j = .dynamical then (if i = j then 2 else 1) else 0

theorem QJ_comm_relabellings (σ : Fin 5 ≃ Fin 5) (hσ : ∀ k, tBlock (σ k) = tBlock k) :
    permMat σ * QJ = QJ * permMat σ :=
  comm_of_invariant_entries QJ σ fun i j => by
    simp only [QJ, hσ, σ.injective.eq_iff]

theorem QJ_ker (v : Fin 5 → ℂ) : QJ *ᵥ v = 0 ↔ v ∈ TypeSubspace tBlock .support := by
  have hv : ∀ i, (QJ *ᵥ v) i = if i.val < 3 then v 0 + v 1 + v 2 + v i else 0 := by
    intro i
    simp only [mulVec, dotProduct, QJ, Fin.sum_univ_five]
    fin_cases i <;> simp [tBlock] <;> ring
  constructor
  · intro h i hi
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    rw [hv] at h0 h1 h2
    simp at h0 h1 h2
    have e : v 0 + v 1 + v 2 = 0 := by linear_combination (h0 + h1 + h2) / 4
    fin_cases i <;> simp [tBlock] at hi ⊢
    · linear_combination h0 - e
    · linear_combination h1 - e
    · linear_combination h2 - e
  · intro h
    have z0 := h 0 (by decide); have z1 := h 1 (by decide); have z2 := h 2 (by decide)
    funext i
    rw [hv]
    split_ifs with hi
    · rw [z0, z1, z2]
      fin_cases i <;> simp_all
    · rfl

theorem QJ_not_M2 : τRot * QJ ≠ QJ * τRot := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [mul_apply, Fin.sum_univ_five, τRot, QJ, tBlock] at this
  norm_num at this

/-! ## Native status of the premises -/

open ToE.SixConditions ToE.ArenaTyping in
/-- The native structure distinguishes F from R and C: restricting to the possibilities in use
preserves R and C on every snapshot but changes F on some. -/
theorem dynamical_roles_not_interchangeable :
    (∀ {Ω Λ : Type} (r : Ω → Λ → Prop),
      (snapR (restrictPoss r) ↔ snapR r) ∧ (snapC (restrictPoss r) ↔ snapC r)) ∧
    ∃ r : Bool → Bool → Prop, ¬ snapF r ∧ snapF (restrictPoss r) :=
  ⟨fun r => ⟨restrictPoss_R r, restrictPoss_C r⟩, restrictPoss_visible⟩

/-- The identity snapshot on three possibilities and three marks. -/
def idSnap3 : Fin 3 → Fin 3 → Prop := fun x l => l = x

/-- One arena move that breaks R, C and F together. -/
def jointMove : Fin 3 → Fin 3 → Prop :=
  fun x l => (x = 0 ∧ (l = 0 ∨ l = 1)) ∨ (x = 1 ∧ (l = 0 ∨ l = 2))

open ToE.SixConditions in
/-- **A single arena move can change all three dynamical conditions at once** (and, being an
arena move, leaves A unchanged; O depends only on the possibility type). -/
theorem joint_move :
    sameMarks idSnap3 jointMove ∧ snapR idSnap3 ∧ snapC idSnap3 ∧ snapF idSnap3 ∧
      ¬ snapR jointMove ∧ ¬ snapC jointMove ∧ ¬ snapF jointMove ∧
      (snapA idSnap3 ↔ snapA jointMove) := by
  have hm : sameMarks idSnap3 jointMove := by
    unfold sameMarks idSnap3 jointMove; decide
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_, A_arena _ _ hm⟩ <;>
    simp only [snapR, snapC, snapF, idSnap3, jointMove] <;> decide

end ToE.ReprAction
