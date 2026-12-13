import Mathlib
import DegenerateGenerator

/-!
# Type conservation from gauge invariance of the dynamics

`DegenerateGenerator` showed that hypercharge Y is the unique traceless charge conserved by all
*admissible* (skew-Hermitian, type-preserving) generators, and left type preservation itself as
a premise for general linear generators: only relabellings were derived to preserve type. This
file replaces that premise by a more natural one, gauge invariance of the dynamics, and proves
exactly what modelling assumption about the re-presentation group is still needed.

## The argument

The support type is *defined* by invariance under re-presentation (`FramePremise`,
`DegenerateGenerator.typeOf`): a role is support iff its condition is unchanged by every arena
re-presentation. Linearly: a re-presentation group `G` acts on the five modes, and the support
subspace is what `G` leaves fixed. A gauge transformation is by definition a symmetry of the
dynamics (`FutureQuotient`: gauges commute with the step), so the generator commutes with `G`.

## Results

* `fix_invariant`: a matrix commuting with every element of `G` maps `Fix G` into itself.
  `orth_invariant`: a skew-Hermitian matrix preserving a set preserves its orthogonal complement.
  `orth_support`: the orthogonal complement of the support span is the dynamical span.
* `admissible_of_equivariant` (main abstract theorem): if `Fix G` is exactly the support span,
  every skew-Hermitian `τ` commuting with `G` is admissible (type-preserving); unitarity of `G` is
  not used. `comm_typeProj_of_equivariant`: `τ` commutes with the type projectors, hence with the
  type observable a·P_dyn + b·P_sup. `equivariant_conserves`: every admissible-conserved charge is
  conserved by gauge-invariant dynamics.
* `equivariant_conserves_hypercharge` (role order O, R, A, C, F): for every such `G`,
  gauge-invariant skew dynamics conserves hypercharge `diag yRole`.
* Relabellings are not enough: `permMat_fixes_dynIndicator`, `relabellings_insufficient`. Any
  group of type-preserving relabellings fixes the indicator of the dynamical modes, so its fixed
  space is never the support span. `G` must act on modes by more than permutations.
* The uniform phase model: `phaseRep t z = diag(z on dynamical, 1 on support)`, `phaseGroup` the
  U(1) with |z| = 1. `phaseRep_unitary`; `fix_phaseGroup`: its fixed space is exactly the support
  span; `equivariant_phaseGroup_iff`: its commutant is exactly the type-preserving matrices, so
  `phase_admissible_iff`: skew + phase-equivariant ⇔ admissible (u(3) ⊕ u(2) in block order).
  `phase_conserved_traceless_iff`: the traceless charges conserved by all phase-equivariant skew
  generators are exactly the multiples of hypercharge.
* Independent signs are too strong: `signFlip`, `signGroup` (a −1 on one dynamical mode at a
  time), `signFlip_unitary`, `fix_signGroup` (fixed space again the support span), but
  `signGroup_offdiag` kills every coupling between distinct dynamical modes. `τRot_admissible`,
  `τRot_not_signEquivariant`: a type-preserving rotation of two dynamical modes is not
  sign-equivariant, so type preservation does not imply equivariance for a general `G` with the
  right fixed space. `X₀_conserved_by_sign`, `X₀_trace`, `X₀_not_Y`: under sign equivariance
  diag(1, −1, 0, 0, 0) is a conserved traceless charge that is not a multiple of Y, so uniqueness
  of Y is lost.

## Verdict

Type conservation is derived from gauge invariance of the dynamics (`τ` commutes with the
re-presentation group `G`) together with one modelling premise on how `G` acts:

* (M1, fixed space) a re-presentation acts trivially on a support mode, and for every dynamical
  mode some re-presentation acts on it non-trivially, so `Fix G` is exactly the support span.
  This is the linear reading of `typing_from_attainment`; with it, gauge-invariant skew dynamics
  is type-preserving (`admissible_of_equivariant`) and conserves Y. Equivariance is then a
  sufficient premise, and in general strictly stronger than type preservation (`τRot`).
* (M2, uniformity) for Y to be the *unique* traceless conserved charge, the class of
  gauge-invariant generators must be all of u(3) ⊕ u(2), which holds when `G` acts by a common
  phase on all dynamical modes (`phaseGroup`): then equivariance and type preservation coincide
  exactly. Grounding: the dynamical roles share one type and the re-presentation sees only type,
  not which dynamical role, so it acts on them alike. This is a premise, not derived: a `G` that
  distinguishes dynamical roles (`signGroup`) satisfies M1 but breaks uniqueness.

So the residual premise of `DegenerateGenerator` (type conservation) is reduced to gauge
invariance of the dynamics plus M1, which yields conservation of Y; uniqueness of Y additionally
needs M2. Neither M1 nor M2 is derived from the snapshot-level `FramePremise` statements here:
the passage from "condition invariant under re-presentation" to "mode fixed by a linear action"
is the modelling step.
-/

open Matrix

namespace ToE.TypeConservation

open ToE.DegenerateGenerator

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vectors fixed by every element of `G`. -/
def Fix (G : Set (Matrix ι ι ℂ)) : Set (ι → ℂ) := {v | ∀ g ∈ G, g *ᵥ v = v}

/-- Orthogonal complement for the standard Hermitian form. -/
def Orth (S : Set (ι → ℂ)) : Set (ι → ℂ) := {v | ∀ w ∈ S, star w ⬝ᵥ v = 0}

/-- `τ` commutes with every element of `G`. -/
def Equivariant (G : Set (Matrix ι ι ℂ)) (τ : Matrix ι ι ℂ) : Prop := ∀ g ∈ G, τ * g = g * τ

omit [DecidableEq ι] in
theorem fix_invariant {G : Set (Matrix ι ι ℂ)} {τ : Matrix ι ι ℂ} (hτ : Equivariant G τ)
    {v : ι → ℂ} (hv : v ∈ Fix G) : τ *ᵥ v ∈ Fix G := by
  intro g hg
  rw [mulVec_mulVec, ← hτ g hg, ← mulVec_mulVec, hv g hg]

omit [DecidableEq ι] in
theorem orth_invariant {S : Set (ι → ℂ)} {τ : Matrix ι ι ℂ} (hskew : τᴴ = -τ)
    (hS : ∀ w ∈ S, τ *ᵥ w ∈ S) {v : ι → ℂ} (hv : v ∈ Orth S) : τ *ᵥ v ∈ Orth S := by
  intro w hw
  have h1 : star w ᵥ* τ = -(star (τ *ᵥ w)) := by
    rw [star_mulVec, hskew, vecMul_neg, neg_neg]
  rw [dotProduct_mulVec, h1, neg_dotProduct, hv _ (hS w hw), neg_zero]

theorem orth_support (t : ι → RoleType) :
    Orth (TypeSubspace t .support) = TypeSubspace t .dynamical := by
  ext v
  constructor
  · intro hv i hi
    have hs : t i = .support := by cases h : t i <;> simp_all
    have hw : (Pi.single i 1 : ι → ℂ) ∈ TypeSubspace t .support := by
      intro j hj
      have : j ≠ i := fun e => hj (e ▸ hs)
      simp [this]
    simpa [dotProduct, Pi.single_apply] using hv _ hw
  · intro hv w hw
    refine Finset.sum_eq_zero fun i _ => ?_
    cases h : t i
    · rw [hv i (by rw [h]; simp), mul_zero]
    · rw [Pi.star_apply, hw i (by rw [h]; simp), star_zero, zero_mul]


/-- **Equivariant skew dynamics is type-preserving.** If the support subspace is exactly the
fixed space of `G`, every skew-Hermitian `τ` commuting with all of `G` is admissible. No
unitarity of `G` is used. -/
theorem admissible_of_equivariant (t : ι → RoleType) (G : Set (Matrix ι ι ℂ))
    (hfix : Fix G = TypeSubspace t .support) (τ : Matrix ι ι ℂ) (hskew : τᴴ = -τ)
    (hτ : Equivariant G τ) : Admissible t τ := by
  refine ⟨hskew, (presType_iff_subspaces t τ).2 ?_⟩
  have hs : ∀ v ∈ TypeSubspace t .support, τ *ᵥ v ∈ TypeSubspace t .support := by
    intro v hv; rw [← hfix] at hv ⊢; exact fix_invariant hτ hv
  intro k v hv
  cases k
  · exact hs v hv
  · rw [← orth_support] at hv ⊢; exact orth_invariant hskew hs hv

/-- Equivalently, `τ` commutes with the support projector (and so with the type observable). -/
theorem comm_typeProj_of_equivariant (t : ι → RoleType) (G : Set (Matrix ι ι ℂ))
    (hfix : Fix G = TypeSubspace t .support) (τ : Matrix ι ι ℂ) (hskew : τᴴ = -τ)
    (hτ : Equivariant G τ) (k : RoleType) : τ * typeProj t k = typeProj t k * τ :=
  (comm_typeProj_iff t k τ).2 (admissible_of_equivariant t G hfix τ hskew hτ).2

/-- Every charge conserved by admissible dynamics is conserved by equivariant dynamics. -/
theorem equivariant_conserves (t : ι → RoleType) (G : Set (Matrix ι ι ℂ))
    (hfix : Fix G = TypeSubspace t .support) (X : Matrix ι ι ℂ) (hX : Conserved t X)
    (τ : Matrix ι ι ℂ) (hskew : τᴴ = -τ) (hτ : Equivariant G τ) : X * τ = τ * X :=
  hX τ (admissible_of_equivariant t G hfix τ hskew hτ)

/-! ## Relabellings alone cannot cut out the support -/

/-- The indicator of the dynamical modes. -/
def dynIndicator (t : ι → RoleType) : ι → ℂ := fun i => if t i = .dynamical then 1 else 0

/-- A type-preserving relabelling fixes the dynamical indicator. -/
theorem permMat_fixes_dynIndicator (t : ι → RoleType) (σ : ι ≃ ι) (hσ : ∀ k, t (σ k) = t k) :
    permMat σ *ᵥ dynIndicator t = dynIndicator t := by
  funext i
  have he : ∀ j, (i = σ j) ↔ (j = σ.symm i) := fun j => by
    rw [Equiv.eq_symm_apply]; exact eq_comm
  have hi : t (σ.symm i) = t i := by
    have := hσ (σ.symm i); rw [Equiv.apply_symm_apply] at this; exact this.symm
  simp only [mulVec, dotProduct, permMat]
  simp_rw [he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [dynIndicator, hi]

/-- **Relabellings are insufficient.** If `G` consists of permutation matrices of type-preserving
relabellings and some mode is dynamical, `Fix G` is strictly larger than the support subspace. -/
theorem relabellings_insufficient (t : ι → RoleType) (G : Set (Matrix ι ι ℂ))
    (hG : ∀ g ∈ G, ∃ σ : ι ≃ ι, (∀ k, t (σ k) = t k) ∧ g = permMat σ)
    (i₀ : ι) (h₀ : t i₀ = .dynamical) : Fix G ≠ TypeSubspace t .support := by
  intro h
  have hmem : dynIndicator t ∈ Fix G := by
    intro g hg
    obtain ⟨σ, hσ, rfl⟩ := hG g hg
    exact permMat_fixes_dynIndicator t σ hσ
  rw [h] at hmem
  have := hmem i₀ (by rw [h₀]; simp)
  simp [dynIndicator, h₀] at this

/-! ## The uniform phase re-presentation -/

/-- A re-presentation acting by a common phase `z` on every dynamical mode and trivially on
every support mode. -/
def phaseRep (t : ι → RoleType) (z : ℂ) : Matrix ι ι ℂ :=
  diagonal (fun i => if t i = .dynamical then z else 1)

/-- The U(1) of uniform phase re-presentations. -/
def phaseGroup (t : ι → RoleType) : Set (Matrix ι ι ℂ) :=
  {g | ∃ z : ℂ, ‖z‖ = 1 ∧ g = phaseRep t z}

theorem phaseRep_unitary (t : ι → RoleType) {z : ℂ} (hz : ‖z‖ = 1) :
    (phaseRep t z)ᴴ * phaseRep t z = 1 := by
  rw [phaseRep, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i
  by_cases h : t i = .dynamical
  · simp only [Pi.star_apply, h, ↓reduceIte, Complex.star_def, Complex.conj_mul', hz]; simp
  · simp [h]

theorem fix_phaseGroup (t : ι → RoleType) : Fix (phaseGroup t) = TypeSubspace t .support := by
  ext v
  constructor
  · intro hv i hi
    have hd : t i = .dynamical := by cases h : t i <;> simp_all
    have := congrFun (hv _ ⟨-1, by simp, rfl⟩) i
    rw [phaseRep, mulVec_diagonal] at this
    simp only [hd, ↓reduceIte] at this
    linear_combination (-(1 / 2) : ℂ) * this
  · rintro hv g ⟨z, -, rfl⟩
    funext i
    rw [phaseRep, mulVec_diagonal]
    split_ifs with h
    · rw [hv i (by rw [h]; simp), mul_zero]
    · rw [one_mul]

/-- **The commutant of the uniform phase group is exactly the type-preserving matrices.** -/
theorem equivariant_phaseGroup_iff (t : ι → RoleType) (τ : Matrix ι ι ℂ) :
    Equivariant (phaseGroup t) τ ↔ PresType t τ := by
  constructor
  · intro h i j hij
    have := (comm_diagonal_iff' (fun i => if t i = .dynamical then (-1 : ℂ) else 1) τ).1
      (h _ ⟨-1, by simp, rfl⟩) i j
    apply this
    cases hi : t i <;> cases hj : t j <;> simp_all <;> norm_num
  · rintro h g ⟨z, -, rfl⟩
    exact (comm_diagonal_iff' _ τ).2 fun i j hz => h i j fun e => hz (by simp only [e])

/-- Skew-Hermitian and phase-equivariant is the same as admissible. -/
theorem phase_admissible_iff (t : ι → RoleType) (τ : Matrix ι ι ℂ) :
    (τᴴ = -τ ∧ Equivariant (phaseGroup t) τ) ↔ Admissible t τ := by
  rw [equivariant_phaseGroup_iff]; rfl

/-! ## Independent sign re-presentations: too strong -/

/-- The re-presentation flipping the sign of dynamical mode `k` alone. -/
def signFlip (t : ι → RoleType) (k : ι) : Matrix ι ι ℂ :=
  diagonal (fun i => if i = k ∧ t i = .dynamical then -1 else 1)

def signGroup (t : ι → RoleType) : Set (Matrix ι ι ℂ) := {g | ∃ k, g = signFlip t k}

theorem signFlip_unitary (t : ι → RoleType) (k : ι) : (signFlip t k)ᴴ * signFlip t k = 1 := by
  rw [signFlip, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i
  by_cases h : i = k ∧ t i = .dynamical
  · obtain ⟨rfl, h2⟩ := h; simp [h2]
  · simp [h]

theorem fix_signGroup (t : ι → RoleType) : Fix (signGroup t) = TypeSubspace t .support := by
  ext v
  constructor
  · intro hv i hi
    have hd : t i = .dynamical := by cases h : t i <;> simp_all
    have := congrFun (hv _ ⟨i, rfl⟩) i
    rw [signFlip, mulVec_diagonal] at this
    simp only [hd, and_self, ↓reduceIte] at this
    linear_combination (-(1 / 2) : ℂ) * this
  · rintro hv g ⟨k, rfl⟩
    funext i
    rw [signFlip, mulVec_diagonal]
    split_ifs with h
    · rw [hv i (by rw [h.2]; simp), mul_zero]
    · rw [one_mul]

/-- Sign-equivariant generators vanish between distinct modes when either is dynamical. -/
theorem signGroup_offdiag (t : ι → RoleType) (τ : Matrix ι ι ℂ)
    (h : Equivariant (signGroup t) τ) (i j : ι) (hij : i ≠ j)
    (hd : t i = .dynamical ∨ t j = .dynamical) : τ i j = 0 := by
  rcases hd with hd | hd
  · refine (comm_diagonal_iff' _ τ).1 (h _ ⟨i, rfl⟩) i j ?_
    simp [hd, Ne.symm hij]; norm_num
  · refine (comm_diagonal_iff' _ τ).1 (h _ ⟨j, rfl⟩) i j ?_
    simp [hd, hij]; norm_num

end Generic

/-! ## Block order: a type-preserving generator that is not sign-equivariant -/

/-- A rotation between dynamical modes 0 and 1. -/
def τRot : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

theorem τRot_admissible : Admissible tBlock τRot := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [τRot]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [τRot, tBlock]

theorem τRot_not_signEquivariant : ¬ Equivariant (signGroup tBlock) τRot := by
  intro h
  have := signGroup_offdiag tBlock τRot h 0 1 (by decide) (Or.inl (by decide))
  simp [τRot] at this

/-- With independent signs the conserved charges are not pinned to Y. -/
noncomputable def X₀ : Matrix (Fin 5) (Fin 5) ℂ := diagonal ![1, -1, 0, 0, 0]

theorem X₀_conserved_by_sign (τ : Matrix (Fin 5) (Fin 5) ℂ)
    (h : Equivariant (signGroup tBlock) τ) : X₀ * τ = τ * X₀ := by
  refine ((comm_diagonal_iff' _ τ).2 fun i j hd => ?_).symm
  have key : i ≠ j ∧ (tBlock i = .dynamical ∨ tBlock j = .dynamical) := by
    fin_cases i <;> fin_cases j <;> simp [tBlock] at hd ⊢
  exact signGroup_offdiag tBlock τ h i j key.1 key.2

theorem X₀_trace : X₀.trace = 0 := by
  simp [X₀, trace_diagonal, Fin.sum_univ_five]

theorem X₀_not_Y : ¬ ∃ s : ℂ, X₀ = s • CarrierSymmetry.Y := by
  rintro ⟨s, hs⟩
  have h0 := congrFun (congrFun hs 0) 0
  have h1 := congrFun (congrFun hs 1) 1
  simp [X₀, CarrierSymmetry.Y_twoValued] at h0 h1
  have h2 : (2 : ℂ) = 0 := by linear_combination h0 - h1
  norm_num at h2

/-! ## Role order: hypercharge from gauge invariance -/

/-- **Hypercharge is conserved by every gauge-invariant generator.** For any re-presentation
set `G` whose fixed space is the span of the support roles {O, A}, every skew-Hermitian generator
commuting with `G` commutes with hypercharge `diag yRole`. -/
theorem equivariant_conserves_hypercharge (G : Set (Matrix (Fin 5) (Fin 5) ℂ))
    (hfix : Fix G = TypeSubspace tRole .support) (τ : Matrix (Fin 5) (Fin 5) ℂ)
    (hskew : τᴴ = -τ) (hτ : Equivariant G τ) : diagonal yRole * τ = τ * diagonal yRole :=
  equivariant_conserves tRole G hfix _
    ((role_conserved_traceless_iff _).2 ⟨1, (one_smul _ _).symm⟩).1 τ hskew hτ

/-- **Uniqueness under the uniform phase re-presentation.** The traceless charges conserved by
every skew-Hermitian generator commuting with the uniform U(1) phase re-presentation are exactly
the multiples of hypercharge. -/
theorem phase_conserved_traceless_iff (X : Matrix (Fin 5) (Fin 5) ℂ) :
    ((∀ τ : Matrix (Fin 5) (Fin 5) ℂ, τᴴ = -τ → Equivariant (phaseGroup tRole) τ →
        X * τ = τ * X) ∧ X.trace = 0) ↔ ∃ s : ℂ, X = s • diagonal yRole := by
  rw [← role_conserved_traceless_iff]
  refine and_congr_left fun _ => ⟨fun h τ hτ => h τ hτ.1 ((equivariant_phaseGroup_iff _ _).2 hτ.2),
    fun h τ hs he => h τ ((phase_admissible_iff _ _).1 ⟨hs, he⟩)⟩

end ToE.TypeConservation
