import Mathlib
import CarrierSymmetry
import ParitySector
import FramePremise
import NewLaws
import FutureSufficient
import DetExp

/-!
# Hypercharge as the conserved charge of type-preserving dynamics

`CarrierSymmetry` proved that "SU(5) → S(U(3) × U(2))" is the same statement as "a generator
with a 3 + 2 degenerate spectrum is present", and left open why such a generator exists: the
link from the role classes of L4 (support {O, A}, dynamical {R, C, F}) to the eigenspaces of a
dynamical generator. This file closes that link by reading Y as a *conserved charge* of all
admissible dynamics, not as a field. Matrix level, `Matrix (Fin 5) (Fin 5) ℂ`.

## Premises, stated explicitly

* (P1, L1 "carrier records status") the five carrier modes are the five snapshot roles
  O, R, A, C, F (`tRole`, using `NewLaws.supportRoles`); and (P2, L4) the role typing of
  `FramePremise.typing_from_attainment`, support {O, A}, dynamical {R, C, F}.
* (P3, admissibility) a one-particle generator is admissible when it is skew-Hermitian and
  changes no mode's type (`Admissible`, `PresType`). Hermitian generators H = iτ give the same
  commutant.

## 1. Why admissible dynamics preserves type (partial derivation of P3)

* `rePresentation_invariance`, `typeOf_relabel`: the type of a role, read off from an arena as
  "its condition is arena-invariant" (`typeOf`), is preserved by every relabelling of roles
  induced by an onto re-presentation that preserves the arena.
* `gauge_preserves_type`: when the arena is future equivalence of a system (X, f, r), every onto
  gauge (commuting with the step, preserving the readout) preserves it
  (`FutureQuotient.gauge_preserves`), so every induced role relabelling preserves type. The type
  is a future-class invariant.
* `permMat_presType_iff`: a relabelling's permutation matrix is type-preserving iff the
  relabelling preserves type. `presType_iff_subspaces`: a matrix is type-preserving iff it maps
  each type subspace (span of the modes of one type) into itself; `comm_typeProj_iff`: iff it
  commutes with the type projectors.
So, for relabellings, "admissible ⇒ type-preserving" is derived from future-class invariance.
For general linear generators it is the linear form of the same condition (each type subspace
is invariant), and stays a premise: the span of type-preserving permutation matrices is smaller
than the block-diagonal algebra, so the linear extension is not forced by relabellings alone.
`exp_admissible` proves the integrated direction (type-preserving generator ⇒ type-preserving
one-parameter group); the converse (differentiating at 0) is not formalised.

## 2. Generic typing (any finite mode set, any two-type typing `t`)

* `conserved_comm`: commuting with every admissible (skew-Hermitian) generator is commuting with
  every type-preserving matrix (M = S₁ − i S₂ with S₁, S₂ admissible).
* `conserved_iff`: X is conserved by all admissible dynamics iff X = diag(c(t i)), a scalar on
  each type class; `typeScalar_eq_proj`: = c_dyn·P_dyn + c_sup·P_sup.
* `levels_eq_types`: for a nonzero traceless conserved X, two modes share an eigenvalue iff they
  share a type; `multiplicity_eq_class`: each eigenvalue's multiplicity is its class size.

## 3. Block order (modes 0–2 dynamical = 3-block, 3–4 support = 2-block, as in `ParitySector`)

* `typeProj_dyn_eq_P`: the dynamical projector is `CarrierSymmetry.P`; `presType_block_iff`:
  type-preserving = `BlockDiag`.
* (a) `admissible_iff_blocks`: admissible generators are exactly u(3) ⊕ u(2), `blockEmb A B`
  with A, B skew-Hermitian.
* (b) `conserved_block_iff`: conserved X ⇔ X = a·P_dyn + b·P_sup.
* (c) `conserved_traceless_iff`: conserved and traceless ⇔ X = s·Y. `Y_conserved`, `Y_trace`,
  `Y_spectrum`: Y is conserved, traceless, with eigenvalue −1/3 on the dynamical modes and 1/2 on
  the support modes. `conserved_is_three_two`: every nonzero traceless conserved charge is
  diagonal with exactly two eigenvalues, of multiplicities 3 and 2.
* (d) `typePreserving_special_iff`, `centraliser_conserved`, `centraliser_conserved_special`:
  in SU(5) the type-preserving unitaries, equivalently the centraliser of any nonzero traceless
  conserved charge, are S(U(3) × U(2)). `exp_admissible`, `exp_admissible_special`: exp τ of an
  admissible τ is a type-preserving unitary, and lies in S(U(3) × U(2)) when tr τ = 0 (via
  `DetExp.det_exp_smul_hermitian`). That every element of S(U(3) × U(2)) is a product of such
  exponentials (exp onto a compact connected group) is cited, not proved.

## 4. Role order and the source of 3 + 2

* `tRole_sizes`, `tRole_dynamical_iff`: the L4 typing on O, R, A, C, F has classes of sizes 2 and
  3. `blockToRole`, `tRole_relabel`: the relabelling R, C, F ↦ 0, 1, 2, O, A ↦ 3, 4 carries it to
  the block typing. `yRole_relabel`: hypercharge in role order, diag(1/2, −1/3, 1/2, −1/3, −1/3),
  is Y in block order; `yRole_matches_newLaws`: it is 1/6 of `NewLaws.modeCharge` in the
  Standard-Model world.
* `role_conserved_traceless_iff`: in role order the traceless conserved charges are exactly the
  multiples of diag yRole. `role_pattern`: multiplicities 2 (support) and 3 (dynamical).
* (e) `pattern_from_typing`: for ANY typing of the five modes, the eigenvalue multiplicities of a
  nonzero traceless conserved charge are the class sizes. A (p, q)-degenerate charge arises
  exactly from a (p, q) typing; 3 + 2 comes from L4 (`typing_from_attainment`), not from
  physics. `untyped_no_charge`: with no typing (one class) the only traceless conserved charge
  is 0, so nothing degenerate is singled out.

## Verdict: representation versus dynamics

Derived, from P1, P2, P3: a 3 + 2 degenerate generator exists and is unique up to scale. It is
the unique traceless charge conserved by all admissible dynamics, it is Y, and its degeneracy
pattern is the class sizes of the typing. The symmetry group of admissible dynamics in SU(5) is
S(U(3) × U(2)), the centraliser of that charge. So SU(5) is never a symmetry of admissible
dynamics, only of the undifferentiated carrier (where no typing exists, `untyped_no_charge`).
"SU(5) breaks to S(U(3) × U(2))" holds in the sense that the typing restricts the dynamics. There
is no stage at which the dynamics was SU(5)-invariant and a field broke it.

Not derived: P3 for general linear generators (derived for relabellings only); P1 and P2
themselves. Nothing here is a field, a potential, a vacuum or a Higgs mechanism. L8 still needs
its scalar, whose charge must be put in by hand. L14 is sharpened: if the typing is prior to the
dynamics, SU(5) unification is a symmetry of a carrier no admissible dynamics respects, so it is
not physical in this framework unless some regime erases the typing. That question is open.
-/

open Matrix

namespace ToE.DegenerateGenerator

/-! ## 0. Role types -/

/-- The two role types of L4. -/
inductive RoleType
  | support
  | dynamical
  deriving DecidableEq, Repr

/-- The function on types taking value `a` on dynamical and `b` on support. -/
def twoVal (a b : ℂ) : RoleType → ℂ
  | .dynamical => a
  | .support => b

@[simp] theorem twoVal_dynamical (a b : ℂ) : twoVal a b .dynamical = a := rfl
@[simp] theorem twoVal_support (a b : ℂ) : twoVal a b .support = b := rfl

/-! ## 1. Type invariance from re-presentation invariance -/

section TypeInvariance

variable {Snap : Type*}

/-- A condition is arena-invariant when arena-related snapshots agree on it. -/
def ArenaInvariant (arena : Snap → Snap → Prop) (cond : Snap → Prop) : Prop :=
  ∀ s s', arena s s' → (cond s ↔ cond s')

/-- A re-presentation `g` that is onto, preserves the arena relation in both directions and
carries condition `cond` to condition `cond'` carries arena-invariance with it. -/
theorem rePresentation_invariance (arena : Snap → Snap → Prop) (cond cond' : Snap → Prop)
    (g : Snap → Snap) (hg : Function.Surjective g)
    (harena : ∀ s s', arena (g s) (g s') ↔ arena s s') (hcarry : ∀ s, cond' (g s) ↔ cond s) :
    ArenaInvariant arena cond' ↔ ArenaInvariant arena cond := by
  constructor
  · intro h s s' hss'
    rw [← hcarry s, ← hcarry s']
    exact h _ _ ((harena s s').2 hss')
  · intro h u u' huu'
    obtain ⟨s, rfl⟩ := hg u
    obtain ⟨s', rfl⟩ := hg u'
    rw [hcarry, hcarry]
    exact h s s' ((harena s s').1 huu')

open Classical in
/-- The type of role `k` read off from the arena: support iff its condition is arena-invariant. -/
noncomputable def typeOf {R : Type*} (arena : Snap → Snap → Prop) (cond : R → Snap → Prop)
    (k : R) : RoleType :=
  if ArenaInvariant arena (cond k) then .support else .dynamical

/-- **Re-presentations preserve role type.** If `g` is an onto re-presentation preserving the
arena, and `σ` the induced relabelling of roles (condition `σ k` read on `g s` is condition `k`
read on `s`), then `σ` preserves the type of every role. -/
theorem typeOf_relabel {R : Type*} (arena : Snap → Snap → Prop) (cond : R → Snap → Prop)
    (g : Snap → Snap) (hg : Function.Surjective g)
    (harena : ∀ s s', arena (g s) (g s') ↔ arena s s') (σ : R → R)
    (hcarry : ∀ k s, cond (σ k) (g s) ↔ cond k s) (k : R) :
    typeOf arena cond (σ k) = typeOf arena cond k := by
  unfold typeOf
  rw [propext (rePresentation_invariance arena (cond k) (cond (σ k)) g hg harena (hcarry k))]

/-- The future-class instance: when the arena is future equivalence of a system (X, f, r), every
onto gauge (commuting with the step, preserving the readout) preserves it, so every induced role
relabelling preserves role type. -/
theorem gauge_preserves_type {X O R : Type*} (f : X → X) (r : X → O) (cond : R → X → Prop)
    (g : X → X) (hg : Function.Surjective g) (hgf : ∀ x, g (f x) = f (g x))
    (hgr : ∀ x, r (g x) = r x) (σ : R → R) (hcarry : ∀ k s, cond (σ k) (g s) ↔ cond k s)
    (k : R) :
    typeOf (ToE.FutureQuotient.futureEquiv f r) cond (σ k) =
      typeOf (ToE.FutureQuotient.futureEquiv f r) cond k :=
  typeOf_relabel _ cond g hg (ToE.FutureQuotient.gauge_preserves f r g hgf hgr) σ hcarry k

end TypeInvariance

/-! ## 2. Type-preserving matrices, generically -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Projector onto the modes of type `k`. -/
def typeProj (t : ι → RoleType) (k : RoleType) : Matrix ι ι ℂ :=
  diagonal (fun i => if t i = k then 1 else 0)

/-- `M` changes no mode's type: `M i j = 0` whenever modes `i`, `j` have different types. -/
def PresType (t : ι → RoleType) (M : Matrix ι ι ℂ) : Prop := ∀ i j, t i ≠ t j → M i j = 0

/-- The span of the modes of type `k`. -/
def TypeSubspace (t : ι → RoleType) (k : RoleType) : Set (ι → ℂ) := {v | ∀ i, t i ≠ k → v i = 0}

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

/-- Commuting with either type projector is the same as preserving type. -/
theorem comm_typeProj_iff (t : ι → RoleType) (k : RoleType) (M : Matrix ι ι ℂ) :
    M * typeProj t k = typeProj t k * M ↔ PresType t M := by
  unfold typeProj PresType
  rw [comm_diagonal_iff']
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have : ((if t i = k then (1 : ℂ) else 0) ≠ if t j = k then 1 else 0) ↔ t i ≠ t j := by
    cases hi : t i <;> cases hj : t j <;> cases k <;> simp
  rw [this]

/-- Preserving type is the same as mapping each type subspace into itself. -/
theorem presType_iff_subspaces (t : ι → RoleType) (M : Matrix ι ι ℂ) :
    PresType t M ↔ ∀ k, ∀ v ∈ TypeSubspace t k, M *ᵥ v ∈ TypeSubspace t k := by
  constructor
  · intro h k v hv i hi
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : t j = k
    · rw [h i j (by rw [hj]; exact hi), zero_mul]
    · rw [hv j hj, mul_zero]
  · intro h i j hij
    have hv : (Pi.single j 1 : ι → ℂ) ∈ TypeSubspace t (t j) := by
      intro i' hi'
      have : i' ≠ j := fun e => hi' (e ▸ rfl)
      simp [this]
    have := h (t j) _ hv i hij
    simpa [mulVec, dotProduct, Pi.single_apply] using this

omit [Fintype ι] [DecidableEq ι] in
theorem presType_conjTranspose {t : ι → RoleType} {M : Matrix ι ι ℂ} (h : PresType t M) :
    PresType t Mᴴ := by
  intro i j hij
  simp [conjTranspose_apply, h j i (Ne.symm hij)]

/-- A one-particle generator is admissible when it is skew-Hermitian and preserves type. -/
def Admissible (t : ι → RoleType) (τ : Matrix ι ι ℂ) : Prop := τᴴ = -τ ∧ PresType t τ

/-- `X` is conserved by all admissible dynamics. -/
def Conserved (t : ι → RoleType) (X : Matrix ι ι ℂ) : Prop :=
  ∀ τ, Admissible t τ → X * τ = τ * X

omit [DecidableEq ι] in
/-- Commuting with every admissible (skew-Hermitian) generator is commuting with every
type-preserving matrix: each type-preserving `M` is `S₁ − i S₂` with `S₁`, `S₂` admissible. -/
theorem conserved_comm (t : ι → RoleType) (X : Matrix ι ι ℂ) (hX : Conserved t X)
    (M : Matrix ι ι ℂ) (hM : PresType t M) : X * M = M * X := by
  obtain ⟨S₁, hS₁⟩ : ∃ S : Matrix ι ι ℂ, S = (1 / 2 : ℂ) • (M - Mᴴ) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S : Matrix ι ι ℂ, S = (Complex.I / 2) • (M + Mᴴ) := ⟨_, rfl⟩
  have hMH := presType_conjTranspose hM
  have a₁ : Admissible t S₁ := by
    refine ⟨?_, ?_⟩
    · rw [hS₁, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      ext i j; simp; ring
    · intro i j hij; simp [hS₁, hM i j hij, hM j i (Ne.symm hij)]
  have a₂ : Admissible t S₂ := by
    refine ⟨?_, ?_⟩
    · have hs : star (Complex.I / 2) = -(Complex.I / 2) := by simp [star_div₀, neg_div]
      rw [hS₂, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, hs,
        add_comm, neg_smul]
    · intro i j hij; simp [hS₂, hM i j hij, hM j i (Ne.symm hij)]
  have hdec : M = S₁ - Complex.I • S₂ := by
    ext i j
    simp only [hS₁, hS₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linear_combination ((M i j + Mᴴ i j) / 2) * Complex.I_mul_I
  rw [hdec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hX S₁ a₁,
    hX S₂ a₂]

/-- **Commutant of admissible dynamics, generic typing.** `X` is conserved by every admissible
generator iff it is a scalar on each type class: `X = diag(c (t i))`. -/
theorem conserved_iff (t : ι → RoleType) (X : Matrix ι ι ℂ) :
    Conserved t X ↔ ∃ c : RoleType → ℂ, X = diagonal (fun i => c (t i)) := by
  constructor
  · intro hX
    have off : ∀ i k, k ≠ i → X k i = 0 := by
      intro i k hki
      have := congrFun (congrFun (conserved_comm t X hX (single i i 1)
        (fun a b hab => by
          rw [single_apply, ite_eq_right_iff]
          rintro ⟨rfl, rfl⟩; exact (hab rfl).elim)) k) i
      rw [mul_single_apply_same, single_mul_apply_of_ne _ _ _ _ _ hki] at this
      simpa using this
    have dg : ∀ i j, t i = t j → X i i = X j j := by
      intro i j hij
      have := congrFun (congrFun (conserved_comm t X hX (single i j 1)
        (fun a b hab => by
          rw [single_apply, ite_eq_right_iff]
          rintro ⟨rfl, rfl⟩; exact (hab hij).elim)) i) j
      rw [mul_single_apply_same, single_mul_apply_same] at this
      simpa using this
    classical
    refine ⟨fun k => if h : ∃ i, t i = k then X h.choose h.choose else 0, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      have h : ∃ i', t i' = t i := ⟨i, rfl⟩
      simp only [diagonal_apply_eq, h, dite_true]
      exact dg i h.choose h.choose_spec.symm
    · rw [diagonal_apply_ne _ hij, off j i hij]
  · rintro ⟨c, rfl⟩ τ ⟨-, hτ⟩
    ext i j
    rw [diagonal_mul, mul_diagonal]
    by_cases h : t i = t j
    · rw [h, mul_comm]
    · rw [hτ i j h]; ring

omit [Fintype ι] in
/-- The type-scalar matrices are the combinations a·P_dyn + b·P_sup. -/
theorem typeScalar_eq_proj (t : ι → RoleType) (c : RoleType → ℂ) :
    diagonal (fun i => c (t i)) =
      c .dynamical • typeProj t .dynamical + c .support • typeProj t .support := by
  unfold typeProj
  rw [← diagonal_smul, ← diagonal_smul, diagonal_add]
  congr 1
  funext i
  cases h : t i <;> simp [h]

/-- **Level sets of a nonzero traceless conserved charge are the type classes.** Two modes have
the same eigenvalue of `X` iff they have the same type. -/
theorem levels_eq_types (t : ι → RoleType) (X : Matrix ι ι ℂ) (hX : Conserved t X)
    (htr : X.trace = 0) (hne : X ≠ 0) (i j : ι) : X i i = X j j ↔ t i = t j := by
  obtain ⟨c, rfl⟩ := (conserved_iff t X).1 hX
  simp only [diagonal_apply_eq]
  constructor
  · intro hc
    by_contra hij
    have hall : ∀ k, c k = c .support := by
      intro k
      cases hi : t i <;> cases hj : t j <;> rw [hi, hj] at hc <;> simp_all <;>
        cases k <;> simp_all
    apply hne
    have hX : diagonal (fun i => c (t i)) = diagonal (fun _ => c .support) := by
      congr 1; funext k; exact hall _
    rw [hX, trace_diagonal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htr
    have hcard : (Fintype.card ι : ℂ) ≠ 0 := by
      have : Nonempty ι := ⟨i⟩
      have : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
      exact_mod_cast this
    have h0 : c .support = 0 := (mul_eq_zero.1 htr).resolve_left hcard
    rw [hX, h0]
    ext a b; simp [diagonal_apply]
  · intro h; rw [h]

/-- **Multiplicities.** The multiplicity of each eigenvalue of a nonzero traceless conserved
charge is the size of the corresponding type class. -/
theorem multiplicity_eq_class (t : ι → RoleType) (X : Matrix ι ι ℂ) (hX : Conserved t X)
    (htr : X.trace = 0) (hne : X ≠ 0) (i : ι) :
    (Finset.univ.filter (fun j => X j j = X i i)).card =
      (Finset.univ.filter (fun j => t j = t i)).card := by
  congr 1
  exact Finset.filter_congr fun j _ => levels_eq_types t X hX htr hne j i

omit [Fintype ι] in
/-- Type-preserving relabellings: the permutation matrix of `σ` (sending mode `j` to `σ j`)
preserves type iff `σ` does. -/
def permMat (σ : ι → ι) : Matrix ι ι ℂ := fun i j => if i = σ j then 1 else 0

omit [Fintype ι] in
theorem permMat_presType_iff (t : ι → RoleType) (σ : ι → ι) :
    PresType t (permMat σ) ↔ ∀ k, t (σ k) = t k := by
  constructor
  · intro h k
    by_contra hk
    have := h (σ k) k hk
    simp [permMat] at this
  · intro h i j hij
    simp only [permMat]
    split_ifs with e
    · subst e; exact absurd (h j) hij
    · rfl

end Generic

/-! ## 3. Block order: modes 0–2 dynamical (3-block), 3–4 support (2-block) -/

/-- The L4 typing in the block order of `ParitySector` / `CarrierSymmetry`. -/
def tBlock : Fin 5 → RoleType := fun i => if i.val < 3 then .dynamical else .support

theorem tBlock_sizes :
    (Finset.univ.filter (fun i => tBlock i = .dynamical)).card = 3 ∧
    (Finset.univ.filter (fun i => tBlock i = .support)).card = 2 := by decide

theorem typeProj_dyn_eq_P : typeProj tBlock .dynamical = CarrierSymmetry.P := by
  unfold typeProj CarrierSymmetry.P tBlock
  congr 1; funext i
  by_cases h : i.val < 3 <;> simp [h]

theorem presType_block_iff (M : Matrix (Fin 5) (Fin 5) ℂ) :
    PresType tBlock M ↔ CarrierSymmetry.BlockDiag M := by
  rw [← comm_typeProj_iff tBlock .dynamical, typeProj_dyn_eq_P, CarrierSymmetry.comm_P_iff]

theorem blockEmb_neg (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    CarrierSymmetry.blockEmb (-A) (-B) = -CarrierSymmetry.blockEmb A B := by
  have : fromBlocks (-A) (0 : Matrix (Fin 3) (Fin 2) ℂ) 0 (-B) = -fromBlocks A 0 0 B := by
    rw [fromBlocks_neg, neg_zero, neg_zero]
  rw [CarrierSymmetry.blockEmb, CarrierSymmetry.blockEmb, this]
  rfl

/-- **(a) Admissible = block diagonal.** The admissible generators are exactly u(3) ⊕ u(2):
`blockEmb A B` with `A`, `B` skew-Hermitian. -/
theorem admissible_iff_blocks (τ : Matrix (Fin 5) (Fin 5) ℂ) :
    Admissible tBlock τ ↔ ∃ A B, Aᴴ = -A ∧ Bᴴ = -B ∧ τ = CarrierSymmetry.blockEmb A B := by
  rw [Admissible, presType_block_iff, CarrierSymmetry.blockDiag_iff_exists]
  constructor
  · rintro ⟨hs, A, B, rfl⟩
    rw [CarrierSymmetry.blockEmb_conjTranspose, ← blockEmb_neg,
      CarrierSymmetry.blockEmb_inj] at hs
    exact ⟨A, B, hs.1, hs.2, rfl⟩
  · rintro ⟨A, B, hA, hB, rfl⟩
    refine ⟨?_, A, B, rfl⟩
    rw [CarrierSymmetry.blockEmb_conjTranspose, hA, hB, blockEmb_neg]

/-- **(b) Conserved charges, block order.** `X` commutes with every admissible generator iff
`X = diag(a, a, a, b, b) = a·P_dyn + b·P_sup`. -/
theorem conserved_block_iff (X : Matrix (Fin 5) (Fin 5) ℂ) :
    Conserved tBlock X ↔
      ∃ a b : ℂ, X = a • typeProj tBlock .dynamical + b • typeProj tBlock .support := by
  rw [conserved_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c .dynamical, c .support, typeScalar_eq_proj tBlock c⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨twoVal a b, (typeScalar_eq_proj tBlock (twoVal a b)).symm⟩

theorem twoValued_of_conserved (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : Conserved tBlock X) :
    ∃ a b : ℂ, X = diagonal (fun i : Fin 5 => if i.val < 3 then a else b) := by
  obtain ⟨c, rfl⟩ := (conserved_iff tBlock X).1 hX
  refine ⟨c .dynamical, c .support, ?_⟩
  congr 1; funext i
  by_cases h : i.val < 3 <;> simp [tBlock, h]

theorem Y_trace : CarrierSymmetry.Y.trace = 0 := by
  rw [CarrierSymmetry.Y_twoValued, trace_diagonal, Fin.sum_univ_five]
  norm_num

theorem Y_conserved : Conserved tBlock CarrierSymmetry.Y := by
  rw [conserved_iff]
  refine ⟨twoVal (-1/3) (1/2), ?_⟩
  rw [CarrierSymmetry.Y_twoValued]
  congr 1; funext i
  by_cases h : i.val < 3 <;> simp [tBlock, h]

/-- **(c) The unique traceless conserved charge is hypercharge.** A matrix commuting with every
admissible generator and traceless is a multiple of Y, and every multiple of Y is such. -/
theorem conserved_traceless_iff (X : Matrix (Fin 5) (Fin 5) ℂ) :
    (Conserved tBlock X ∧ X.trace = 0) ↔ ∃ s : ℂ, X = s • CarrierSymmetry.Y := by
  constructor
  · rintro ⟨hX, htr⟩
    obtain ⟨a, b, rfl⟩ := twoValued_of_conserved X hX
    refine ⟨2 * b, CarrierSymmetry.traceless_degenerate_is_Y a b ?_⟩
    simp [trace_diagonal, Fin.sum_univ_five] at htr
    linear_combination htr
  · rintro ⟨s, rfl⟩
    refine ⟨fun τ hτ => ?_, by rw [trace_smul, Y_trace, smul_zero]⟩
    rw [Matrix.smul_mul, Matrix.mul_smul, Y_conserved τ hτ]

/-- The spectrum of Y: eigenvalue −1/3 on the three dynamical modes, 1/2 on the two support
modes. -/
theorem Y_spectrum :
    (∀ i : Fin 5, CarrierSymmetry.Y i i = if tBlock i = .dynamical then -1/3 else 1/2) ∧
    (∀ i j : Fin 5, i ≠ j → CarrierSymmetry.Y i j = 0) ∧ (-1/3 : ℂ) ≠ 1/2 := by
  refine ⟨fun i => ?_, fun i j h => ?_, by norm_num⟩
  · rw [CarrierSymmetry.Y_twoValued, diagonal_apply_eq]
    by_cases h : i.val < 3 <;> simp [tBlock, h]
  · rw [CarrierSymmetry.Y_twoValued, diagonal_apply_ne _ h]

/-- **(c′) 3 + 2 degeneracy, derived.** Every nonzero traceless conserved charge has exactly two
eigenvalues, of multiplicities 3 (dynamical modes) and 2 (support modes). -/
theorem conserved_is_three_two (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : Conserved tBlock X)
    (htr : X.trace = 0) (hne : X ≠ 0) :
    (Finset.univ.filter (fun j => X j j = X 0 0)).card = 3 ∧
    (Finset.univ.filter (fun j => X j j = X 3 3)).card = 2 ∧ X 0 0 ≠ X 3 3 ∧
    (∀ i j, i ≠ j → X i j = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [multiplicity_eq_class tBlock X hX htr hne]; decide
  · rw [multiplicity_eq_class tBlock X hX htr hne]; decide
  · rw [Ne, levels_eq_types tBlock X hX htr hne]; decide
  · obtain ⟨c, rfl⟩ := (conserved_iff tBlock X).1 hX
    intro i j h; exact diagonal_apply_ne _ h

/-! ## 4. The symmetry group of admissible dynamics -/

/-- **(d) Type-preserving special unitaries are S(U(3) × U(2)).** -/
theorem typePreserving_special_iff (U : Matrix (Fin 5) (Fin 5) ℂ) :
    (U ∈ specialUnitaryGroup (Fin 5) ℂ ∧ PresType tBlock U) ↔
      ∃ A ∈ unitaryGroup (Fin 3) ℂ, ∃ B ∈ unitaryGroup (Fin 2) ℂ,
        A.det * B.det = 1 ∧ U = CarrierSymmetry.blockEmb A B := by
  rw [← comm_typeProj_iff tBlock .dynamical, typeProj_dyn_eq_P]
  exact CarrierSymmetry.stabiliser_special U

/-- The centraliser of any nonzero traceless conserved charge is the type-preserving matrices. -/
theorem centraliser_conserved (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : Conserved tBlock X)
    (htr : X.trace = 0) (hne : X ≠ 0) (U : Matrix (Fin 5) (Fin 5) ℂ) :
    U * X = X * U ↔ PresType tBlock U := by
  obtain ⟨s, rfl⟩ := (conserved_traceless_iff X).1 ⟨hX, htr⟩
  have hs : s ≠ 0 := by rintro rfl; exact hne (zero_smul _ _)
  rw [presType_block_iff, ← CarrierSymmetry.comm_Y_iff, Matrix.mul_smul, Matrix.smul_mul]
  exact ⟨fun h => smul_right_injective _ hs h, fun h => by rw [h]⟩

/-- So, in SU(5), the symmetry group of admissible dynamics (the type-preserving special
unitaries) is exactly the centraliser of the derived charge, S(U(3) × U(2)). -/
theorem centraliser_conserved_special (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : Conserved tBlock X)
    (htr : X.trace = 0) (hne : X ≠ 0) (U : Matrix (Fin 5) (Fin 5) ℂ) :
    (U ∈ specialUnitaryGroup (Fin 5) ℂ ∧ U * X = X * U) ↔
      ∃ A ∈ unitaryGroup (Fin 3) ℂ, ∃ B ∈ unitaryGroup (Fin 2) ℂ,
        A.det * B.det = 1 ∧ U = CarrierSymmetry.blockEmb A B := by
  rw [centraliser_conserved X hX htr hne U]
  exact typePreserving_special_iff U

/-- The one-parameter groups of admissible generators stay inside: `exp τ` is unitary and
type-preserving; if τ is traceless it has determinant one, so it lies in S(U(3) × U(2)). -/
theorem exp_admissible (τ : Matrix (Fin 5) (Fin 5) ℂ) (hτ : Admissible tBlock τ) :
    NormedSpace.exp τ ∈ unitaryGroup (Fin 5) ℂ ∧ PresType tBlock (NormedSpace.exp τ) := by
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hτ.1,
      Matrix.exp_neg]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp τ))
  · have hc : Commute (typeProj tBlock .dynamical) τ :=
      ((comm_typeProj_iff tBlock .dynamical τ).2 hτ.2).symm
    rw [← comm_typeProj_iff tBlock .dynamical]
    exact hc.exp_right.symm.eq

theorem exp_admissible_special (τ : Matrix (Fin 5) (Fin 5) ℂ) (hτ : Admissible tBlock τ)
    (htr : τ.trace = 0) :
    ∃ A ∈ unitaryGroup (Fin 3) ℂ, ∃ B ∈ unitaryGroup (Fin 2) ℂ,
      A.det * B.det = 1 ∧ NormedSpace.exp τ = CarrierSymmetry.blockEmb A B := by
  obtain ⟨hU, hP⟩ := exp_admissible τ hτ
  refine (typePreserving_special_iff _).1 ⟨mem_specialUnitaryGroup_iff.2 ⟨hU, ?_⟩, hP⟩
  -- τ = i • H with H = (−i) • τ Hermitian
  have hH : ((-Complex.I) • τ).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_smul, hτ.1]
    simp
  have hτH : τ = Complex.I • ((-Complex.I) • τ) := by
    rw [smul_smul]; simp
  rw [hτH, ToE.DetExp.det_exp_smul_hermitian _ hH, trace_smul, htr]
  simp

/-! ## 5. Role order (O, R, A, C, F) and the link to L4 -/

/-- L1 + L4: mode `i` is the snapshot role `i` (O, R, A, C, F = 0..4 as in `NewLaws`); its type is
support iff the role is in `NewLaws.supportRoles`. -/
def tRole : Fin 5 → RoleType :=
  fun i => if Fin.castSucc i ∈ ToE.NewLaws.supportRoles then .support else .dynamical

theorem tRole_dynamical_iff (i : Fin 5) :
    tRole i = .dynamical ↔ Fin.castSucc i ∈ ToE.NewLaws.dynamicalRoles := by
  revert i; decide

/-- The class sizes of the L4 typing are 2 (support) and 3 (dynamical). -/
theorem tRole_sizes :
    (Finset.univ.filter (fun i => tRole i = .support)).card = 2 ∧
    (Finset.univ.filter (fun i => tRole i = .dynamical)).card = 3 := by decide

/-- The relabelling from block order to role order: R, C, F ↦ 0, 1, 2 and O, A ↦ 3, 4. -/
def blockToRoleFun : Fin 5 → Fin 5 := ![1, 3, 4, 0, 2]

theorem blockToRole_bij : Function.Bijective blockToRoleFun := by decide

noncomputable def blockToRole : Fin 5 ≃ Fin 5 := Equiv.ofBijective _ blockToRole_bij

theorem tRole_relabel (k : Fin 5) : tRole (blockToRole k) = tBlock k := by
  revert k; decide

/-- The hypercharge in role order (O, R, A, C, F). -/
noncomputable def yRole : Fin 5 → ℂ := ![1/2, -1/3, 1/2, -1/3, -1/3]

theorem yRole_relabel :
    (diagonal yRole).submatrix blockToRole blockToRole = CarrierSymmetry.Y := by
  rw [submatrix_diagonal_equiv, CarrierSymmetry.Y_twoValued]
  congr 1; funext i
  fin_cases i <;> simp [blockToRole, blockToRoleFun, yRole]

/-- Matches the mode charges of `NewLaws` (6Y in the Standard-Model world, O, R, A, C, F). -/
theorem yRole_matches_newLaws (i : Fin 5) :
    ((ToE.NewLaws.modeCharge ToE.NewLaws.smWorld i : ℚ) : ℂ) = 6 * yRole i := by
  fin_cases i <;> simp [ToE.NewLaws.modeCharge, ToE.NewLaws.smWorld, yRole] <;> norm_num

/-- **Role order.** The traceless charges conserved by every admissible generator of the L4
typing are exactly the multiples of `diag yRole`, hypercharge read on the roles. -/
theorem role_conserved_traceless_iff (X : Matrix (Fin 5) (Fin 5) ℂ) :
    (Conserved tRole X ∧ X.trace = 0) ↔ ∃ s : ℂ, X = s • diagonal yRole := by
  have hv : tRole 0 = .support ∧ tRole 1 = .dynamical ∧ tRole 2 = .support ∧
      tRole 3 = .dynamical ∧ tRole 4 = .dynamical := by decide
  obtain ⟨h0, h1, h2, h3, h4⟩ := hv
  constructor
  · rintro ⟨hX, htr⟩
    obtain ⟨c, rfl⟩ := (conserved_iff tRole X).1 hX
    rw [trace_diagonal, Fin.sum_univ_five, h0, h1, h2, h3, h4] at htr
    refine ⟨2 * c .support, ?_⟩
    rw [← diagonal_smul]
    congr 1; funext i
    fin_cases i <;> simp [h0, h1, h2, h3, h4, yRole] <;>
      first | ring1 | linear_combination (1/3 : ℂ) * htr
  · rintro ⟨s, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [conserved_iff]
      refine ⟨twoVal (s * (-1/3)) (s * (1/2)), ?_⟩
      rw [← diagonal_smul]
      congr 1; funext i
      fin_cases i <;> simp [h0, h1, h2, h3, h4, yRole]
    · rw [trace_smul, trace_diagonal, Fin.sum_univ_five]
      simp [yRole]; norm_num

/-- **(e) The degeneracy pattern is the typing's class sizes.** For any typing `t` of five modes,
any nonzero traceless conserved charge has eigenvalue multiplicities equal to the class sizes of
`t`. With the L4 typing (support {O, A}, dynamical {R, C, F}) these are 2 and 3. So a conserved
charge degenerate on a partition (p, q) arises exactly from a typing with classes of sizes
(p, q): the 3 + 2 comes from L4, not from the carrier. -/
theorem pattern_from_typing (t : Fin 5 → RoleType) (X : Matrix (Fin 5) (Fin 5) ℂ)
    (hX : Conserved t X) (htr : X.trace = 0) (hne : X ≠ 0) (i : Fin 5) :
    (Finset.univ.filter (fun j => X j j = X i i)).card =
      (Finset.univ.filter (fun j => t j = t i)).card :=
  multiplicity_eq_class t X hX htr hne i

theorem role_pattern (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : Conserved tRole X)
    (htr : X.trace = 0) (hne : X ≠ 0) :
    (Finset.univ.filter (fun j => X j j = X 0 0)).card = 2 ∧
    (Finset.univ.filter (fun j => X j j = X 1 1)).card = 3 ∧ X 0 0 ≠ X 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [multiplicity_eq_class tRole X hX htr hne]; decide
  · rw [multiplicity_eq_class tRole X hX htr hne]; decide
  · rw [Ne, levels_eq_types tRole X hX htr hne]; decide

/-- Without a typing (every mode the same type) the only traceless conserved charge is zero:
admissible dynamics is all of u(5) and nothing degenerate is singled out. -/
theorem untyped_no_charge (X : Matrix (Fin 5) (Fin 5) ℂ)
    (hX : Conserved (fun _ => RoleType.dynamical) X) (htr : X.trace = 0) : X = 0 := by
  obtain ⟨c, rfl⟩ := (conserved_iff _ X).1 hX
  rw [trace_diagonal, Fin.sum_univ_five] at htr
  have h0 : c .dynamical = 0 := by linear_combination (1/5 : ℂ) * htr
  ext a b; simp [diagonal_apply, h0]

end ToE.DegenerateGenerator
