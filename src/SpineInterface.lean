import Mathlib
import GeneratorExtensions
import BurdenIsStatus
import LastingDynamics

/-!
# The interface between a settled registration and the spine permutation σ

`LastingDynamics.from_point_to_lasting` takes the spine permutation σ as a parameter. This file
asks where σ comes from, given a system satisfying the six.

## The square arena and the registration matrix

A settled system has one injective registration κ : Ω → Λ. Unused marks are invisible to the six
(`ReentryDerived`, trim), so the arena is possibilities × used marks, and κ is a bijection
`regEquiv : Ω ≃ UsedMarks s` (`regRel_settled`: at every replay, x registers u iff u = κ x).
Number both sides by one index type n (`exists_numberings`). With numberings `eΩ`, `eU` the
registration matrix at any replay is the permutation matrix of
`σ = eU ∘ κ ∘ eΩ⁻¹` (`regMatrix_settled`), a completed registration in K (`regMatrix_mem_K`).

## σ is not a property of the system

* `spinePerm_change`: renumbering possibilities by π and marks by ρ sends σ to ρ σ π⁻¹.
* `relabel_reaches_all`, `spinePerm_surjective`: every permutation is reached; in particular every
  completed registration is equivalent to the identity under independent relabelling
  (`relabel_to_identity`). The double coset of σ is everything.
* `involution_not_systemLevel`: with at least three possibilities, one numbering gives σ = 1 and
  another gives a non-involution. So "σ is an involution" (the criterion of
  `LastingDynamics.spine_lasting_iff`) is not a property of the system.

## What σ really is: a relative permutation

* `spinePerm_eq_coordPerm`: σ is the coordinate form (`BurdenIsStatus.coordPerm`) of the relative
  permutation `rel κ P = P⁻¹ ∘ κ` between the registration κ and the pairing P of possibilities
  with marks induced by the numberings (`BurdenIsStatus.pairing`).
* `spinePerm_eq_one_iff`, `self_pairing_identity`: σ = 1 iff the pairing is the registration
  itself. With the self-pairing (identify each possibility with its own mark) σ = 1, τσ = 0, and
  there is no motion below the registration (`self_pairing_static`).
* `coordPerm_change` (conjugation), `coordPerm_cycleType_change`, `coordPerm_involution_iff`,
  `coordPerm_moves_iff`: a relative permutation between two registrations transforms by
  conjugation under any change of numbering, so its cycle type, and whether it is an involution,
  are properties of the pair of registrations. Joint relabelling (the one that keeps the pairing,
  `BurdenIsStatus.pairing_change`) also acts on σ by conjugation (`spinePerm_joint`).

## Registrations at two replays

* `Registers s t k`: at replay t the registration is the graph of k. `relPerm k₁ k₂` is the
  relative permutation (`k₂ ∘ relPerm = k₁`) between two injective registrations with the same
  used marks; `spinePerm_rel`: it is σ for the numbering that pairs possibilities with marks
  through k₂.
* `P_relPerm_eventually_one`: in a system satisfying the six, the relative permutation between any
  two replays after settling is the identity; `settled_relPerm_one` for settled systems.
* `from_point_to_lasting_rel`: `LastingDynamics.from_point_to_lasting` with σ the relative
  permutation between two registrations; lasting dissipative motion iff the relative permutation
  (an intrinsic permutation of Ω) is not an involution.
* `post_settling_static`: if both registrations are after settling, there is no motion at all.
* `transient_reference_lasting`: a system satisfying the six whose registration at replay 0 is a
  three-cycle of its settled registration; relative to that reference the settled registration
  gives lasting, strictly dissipative motion.

## Verdict

The settled registration alone does not determine a spine permutation: the registration matrix
is a permutation matrix only after numbering possibilities and marks, and independent numberings
reach every permutation, so every completed registration is equivalent to the identity. The
canonical pairing (each possibility with its own mark) gives σ = 1 and no dynamics below the
registration. What is well defined, up to conjugation, is the relative permutation between two
registrations of the same possibilities onto the same used marks; its cycle type is a property of
the pair. Between replays after settling it is the identity, so a settled system on its own is
static below the registration. Lasting dynamics requires a second, independent identification of
possibilities with marks, for example a registration from before settling, and then exists
exactly when the relative permutation between that reference and the settled registration is not
an involution (it has a cycle of length at least three). The six do not supply such a reference:
it is extra data (the transient, or an external pairing), and the six allow it to be either an
involution or not (`P_relPerm_eventually_one` versus `transient_reference_lasting`).
-/

namespace ToE.SpineInterface

open ToE.SixConditions ToE.GeneratorExtensions
open ToE.SpineJoin (E tau tau_skew K toE)
open ToE.ParityAndReversibility (replay)
open ToE.BurdenIsStatus (coordPerm pairing)
open Filter Topology Function

/-! ## 1. Numbered registrations of a bijection -/

section Abstract

variable {n : Type} [Fintype n] [DecidableEq n] {Ω U : Type}

/-- The spine permutation of a bijection k : Ω ≃ U under numberings: σ = eU ∘ k ∘ eΩ⁻¹. -/
def spinePerm (k : Ω ≃ U) (eΩ : Ω ≃ n) (eU : U ≃ n) : Equiv.Perm n := eΩ.symm.trans (k.trans eU)

omit [Fintype n] [DecidableEq n] in
theorem spinePerm_apply (k : Ω ≃ U) (eΩ : Ω ≃ n) (eU : U ≃ n) (i : n) :
    spinePerm k eΩ eU i = eU (k (eΩ.symm i)) := rfl

/-- The registration matrix of a relation, read through numberings (rows: possibilities,
columns: marks). -/
noncomputable def regMatrix (R : Ω → U → Prop) (eΩ : Ω ≃ n) (eU : U ≃ n) : Matrix n n ℝ :=
  open Classical in fun i j => if R (eΩ.symm i) (eU.symm j) then 1 else 0

/-- (a) The registration matrix of the graph of a bijection is the permutation matrix of σ. -/
theorem regMatrix_graph (k : Ω ≃ U) (eΩ : Ω ≃ n) (eU : U ≃ n) :
    regMatrix (fun x u => u = k x) eΩ eU = (spinePerm k eΩ eU).permMatrix ℝ := by
  ext i j
  rw [ToE.SpineJoin.permMatrix_entry, spinePerm_apply]
  have h : (eU.symm j = k (eΩ.symm i)) ↔ eU (k (eΩ.symm i)) = j := by
    rw [eq_comm, Equiv.eq_symm_apply]
  by_cases hc : eU (k (eΩ.symm i)) = j
  · simp [regMatrix, h, hc]
  · simp [regMatrix, h, hc]

/-- ... and it is a completed registration, a point of K. -/
theorem regMatrix_mem_K (k : Ω ≃ U) (eΩ : Ω ≃ n) (eU : U ≃ n) :
    toE (regMatrix (fun x u => u = k x) eΩ eU) ∈ K n :=
  ⟨_, permMatrix_mem_doublyStochastic, by rw [regMatrix_graph]⟩

omit [Fintype n] [DecidableEq n] in
/-- (b) Independent renumbering (π on possibilities, ρ on marks) sends σ to ρ σ π⁻¹. -/
theorem spinePerm_change (k : Ω ≃ U) (eΩ : Ω ≃ n) (eU : U ≃ n) (π ρ : Equiv.Perm n) :
    spinePerm k (eΩ.trans π) (eU.trans ρ) = ρ * spinePerm k eΩ eU * π⁻¹ := by
  ext i; rfl

omit [Fintype n] [DecidableEq n] in
/-- Joint renumbering (the one keeping the pairing) acts by conjugation. -/
theorem spinePerm_joint (k : Ω ≃ U) (eΩ : Ω ≃ n) (eU : U ≃ n) (π : Equiv.Perm n) :
    spinePerm k (eΩ.trans π) (eU.trans π) = π * spinePerm k eΩ eU * π⁻¹ :=
  spinePerm_change k eΩ eU π π

omit [Fintype n] [DecidableEq n] in
/-- Under independent relabelling every permutation is equivalent to every other. -/
theorem relabel_reaches_all (σ τ : Equiv.Perm n) : ∃ π ρ : Equiv.Perm n, ρ * σ * π⁻¹ = τ :=
  ⟨1, τ * σ⁻¹, by simp⟩

omit [Fintype n] [DecidableEq n] in
/-- **Every completed registration is equivalent to the identity** under independent
relabelling of possibilities and marks. -/
theorem relabel_to_identity (σ : Equiv.Perm n) : ∃ π ρ : Equiv.Perm n, ρ * σ * π⁻¹ = 1 :=
  relabel_reaches_all σ 1

omit [Fintype n] [DecidableEq n] in
/-- For a fixed numbering of possibilities, the mark numbering can produce any σ: σ is not
determined by the registration. -/
theorem spinePerm_surjective (k : Ω ≃ U) (eΩ : Ω ≃ n) (τ : Equiv.Perm n) :
    ∃ eU : U ≃ n, spinePerm k eΩ eU = τ :=
  ⟨k.symm.trans (eΩ.trans τ), by ext i; simp [spinePerm_apply]⟩

/-- The self-numbering of marks: each used mark gets the number of its own possibility. -/
def selfNumbering (k : Ω ≃ U) (eΩ : Ω ≃ n) : U ≃ n := k.symm.trans eΩ

omit [Fintype n] [DecidableEq n] in
/-- **With the self-pairing σ = 1.** -/
theorem self_pairing_identity (k : Ω ≃ U) (eΩ : Ω ≃ n) :
    spinePerm k eΩ (selfNumbering k eΩ) = 1 := by
  ext i; simp [spinePerm_apply, selfNumbering]

omit [Fintype n] [DecidableEq n] in
/-- σ = 1 iff the pairing induced by the numberings is the registration itself. -/
theorem spinePerm_eq_one_iff (k : Ω ≃ U) (eΩ : Ω ≃ n) (eU : U ≃ n) :
    spinePerm k eΩ eU = 1 ↔ pairing eΩ eU = k := by
  constructor
  · intro h
    ext x
    have := Equiv.ext_iff.1 h (eΩ x)
    simp only [spinePerm_apply, Equiv.symm_apply_apply, Equiv.Perm.coe_one, id_eq] at this
    simp [pairing, ← this]
  · intro h
    ext i
    simp [spinePerm_apply, ← h, pairing]

/-- The relative permutation of two bijections Ω ≃ U: rel k₁ k₂ = k₂⁻¹ ∘ k₁. -/
def rel (k₁ k₂ : Ω ≃ U) : Equiv.Perm Ω := k₁.trans k₂.symm

omit [Fintype n] [DecidableEq n] in
/-- **σ is a relative permutation**: the coordinate form of rel(κ, pairing). -/
theorem spinePerm_eq_coordPerm (k : Ω ≃ U) (eΩ : Ω ≃ n) (eU : U ≃ n) :
    spinePerm k eΩ eU = coordPerm eΩ (rel k (pairing eΩ eU)) := by
  ext i; simp [spinePerm_apply, coordPerm, rel, pairing]

omit [Fintype n] [DecidableEq n] in
/-- With the marks numbered through a reference bijection k₂, σ is the coordinate form of the
relative permutation k₂⁻¹ ∘ k₁. -/
theorem spinePerm_selfNumbering (k₁ k₂ : Ω ≃ U) (eΩ : Ω ≃ n) :
    spinePerm k₁ eΩ (selfNumbering k₂ eΩ) = coordPerm eΩ (rel k₁ k₂) := by
  ext i; simp [spinePerm_apply, coordPerm, rel, selfNumbering]

omit [Fintype n] [DecidableEq n] in
/-- A permutation of Ω, read through a renumbered Ω, changes by conjugation. -/
theorem coordPerm_change (eΩ : Ω ≃ n) (g : Equiv.Perm Ω) (π : Equiv.Perm n) :
    coordPerm (eΩ.trans π) g = π * coordPerm eΩ g * π⁻¹ := by
  ext i; simp [coordPerm]

/-- The cycle type of a relative permutation does not depend on the numbering. -/
theorem coordPerm_cycleType_change (eΩ : Ω ≃ n) (g : Equiv.Perm Ω) (π : Equiv.Perm n) :
    (coordPerm (eΩ.trans π) g).cycleType = (coordPerm eΩ g).cycleType := by
  rw [coordPerm_change, Equiv.Perm.cycleType_conj]

omit [Fintype n] [DecidableEq n] in
/-- Being an involution is intrinsic: the coordinate form is an involution iff g is. -/
theorem coordPerm_involution_iff (eΩ : Ω ≃ n) (g : Equiv.Perm Ω) :
    coordPerm eΩ g * coordPerm eΩ g = 1 ↔ g * g = 1 := by
  constructor
  · intro h; ext x
    have := Equiv.ext_iff.1 h (eΩ x)
    simpa [coordPerm] using this
  · intro h; ext i
    have := Equiv.ext_iff.1 h (eΩ.symm i)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq] at this
    simp [coordPerm, this]

omit [Fintype n] [DecidableEq n] in
/-- The non-involution criterion of `LastingDynamics` read intrinsically on Ω. -/
theorem coordPerm_moves_iff (eΩ : Ω ≃ n) (g : Equiv.Perm Ω) :
    (∃ a, coordPerm eΩ g (coordPerm eΩ g a) ≠ a) ↔ ∃ x, g (g x) ≠ x := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨eΩ.symm a, fun h => ha (by simp [coordPerm, h])⟩
  · rintro ⟨x, hx⟩
    exact ⟨eΩ x, fun h => hx (by simpa [coordPerm] using h)⟩

omit [DecidableEq n] in
/-- A permutation of n with a point not fixed by its square, once n has three elements. -/
theorem exists_non_involution (h : 3 ≤ Fintype.card n) : ∃ τ : Equiv.Perm n, ∃ a, τ (τ a) ≠ a := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := (Fintype.two_lt_card_iff (α := n)).1 (by omega)
  refine ⟨Equiv.swap a b * Equiv.swap b c, c, ?_⟩
  have h1 : (Equiv.swap a b * Equiv.swap b c) c = a := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  rw [h1]
  have h2 : (Equiv.swap a b * Equiv.swap b c) a = b := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac]
  rw [h2]; exact hbc

omit [DecidableEq n] in
/-- **Involutivity of σ is not a property of the registration**: with three or more
possibilities, one mark numbering gives the identity, another a non-involution. -/
theorem involution_not_systemLevel (k : Ω ≃ U) (eΩ : Ω ≃ n) (h : 3 ≤ Fintype.card n) :
    ∃ eU eU' : U ≃ n, spinePerm k eΩ eU = 1 ∧ ∃ a, spinePerm k eΩ eU' (spinePerm k eΩ eU' a) ≠ a := by
  obtain ⟨τ, a, ha⟩ := exists_non_involution h
  obtain ⟨eU', h'⟩ := spinePerm_surjective k eΩ τ
  exact ⟨selfNumbering k eΩ, eU', self_pairing_identity k eΩ, a, by rw [h']; exact ha⟩

/-- The self-pairing gives no dynamics below the registration. -/
theorem self_pairing_static (k : Ω ≃ U) (eΩ : Ω ≃ n) (lam : ℝ) (y : E n) :
    replay (tau (spinePerm k eΩ (selfNumbering k eΩ))) (tau_skew _) lam y = y := by
  rw [self_pairing_identity]
  exact ToE.LastingDynamics.identity_static lam y

end Abstract

/-! ## 2. The registration of a settled system -/

section Settled

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The used marks: those some registration issues. -/
abbrev UsedMarks (s : System) : Type := {l : s.Λ // Issued s l}

/-- The registration at replay t as a relation between possibilities and used marks. -/
def regRel (s : System) (t : ℕ) : s.Ω → UsedMarks s → Prop := fun x u => s.reg x u.1 t

/-- The settled registration κ. -/
noncomputable def kappa (s : System) (hs : Settled s) : s.Ω → s.Λ := hs.choose

theorem kappa_spec (s : System) (hs : Settled s) (x : s.Ω) (l : s.Λ) (t : ℕ) :
    s.reg x l t ↔ l = kappa s hs x := hs.choose_spec.1 x l t

theorem kappa_injective (s : System) (hs : Settled s) : Injective (kappa s hs) :=
  fun x y h => hs.choose_spec.2.1 x y h

/-- The settled registration as a bijection of possibilities onto used marks. -/
noncomputable def regEquiv (s : System) (hs : Settled s) : s.Ω ≃ UsedMarks s :=
  Equiv.ofBijective (fun x => ⟨kappa s hs x, x, 0, (kappa_spec s hs x _ 0).2 rfl⟩)
    ⟨fun _ _ h => kappa_injective s hs (congrArg Subtype.val h),
      fun ⟨l, x, t, h⟩ => ⟨x, Subtype.ext ((kappa_spec s hs x l t).1 h).symm⟩⟩

theorem regEquiv_val (s : System) (hs : Settled s) (x : s.Ω) :
    (regEquiv s hs x).1 = kappa s hs x := rfl

/-- At every replay the registration is the graph of `regEquiv`. -/
theorem regRel_settled (s : System) (hs : Settled s) (t : ℕ) :
    regRel s t = fun x u => u = regEquiv s hs x := by
  funext x u
  rw [regRel, kappa_spec s hs x u.1 t, Subtype.ext_iff, regEquiv_val]

omit [DecidableEq n] in
/-- Square numberings exist exactly for an index type of size |Ω|. -/
theorem exists_numberings (s : System) (hs : Settled s) (hn : Nat.card s.Ω = Fintype.card n) :
    Nonempty (s.Ω ≃ n) ∧ Nonempty (UsedMarks s ≃ n) := by
  have := finite_of_settled s hs
  have e : s.Ω ≃ n := (Finite.card_eq.1 (by rw [hn, Nat.card_eq_fintype_card])).some
  exact ⟨⟨e⟩, ⟨(regEquiv s hs).symm.trans e⟩⟩

/-- **(a) The registration matrix of a settled system**, at every replay and for any numberings,
is the permutation matrix of σ = eU ∘ κ ∘ eΩ⁻¹. -/
theorem regMatrix_settled (s : System) (hs : Settled s) (t : ℕ) (eΩ : s.Ω ≃ n)
    (eU : UsedMarks s ≃ n) :
    regMatrix (regRel s t) eΩ eU = (spinePerm (regEquiv s hs) eΩ eU).permMatrix ℝ := by
  rw [regRel_settled s hs t, regMatrix_graph]

theorem regMatrix_settled_mem_K (s : System) (hs : Settled s) (t : ℕ) (eΩ : s.Ω ≃ n)
    (eU : UsedMarks s ≃ n) : toE (regMatrix (regRel s t) eΩ eU) ∈ K n := by
  rw [regRel_settled s hs t]; exact regMatrix_mem_K _ _ _

/-- A settled system is static below its registration for the self-pairing it induces. -/
theorem settled_self_pairing_static (s : System) (hs : Settled s) (eΩ : s.Ω ≃ n) (lam : ℝ)
    (y : E n) :
    replay (tau (spinePerm (regEquiv s hs) eΩ (selfNumbering (regEquiv s hs) eΩ))) (tau_skew _)
      lam y = y :=
  self_pairing_static _ _ lam y

end Settled

/-! ## 3. Relative permutations between registrations at two replays -/

section Relative

variable {n : Type} [Fintype n] [DecidableEq n]

/-- At replay t the registration of s is the graph of k. -/
def Registers (s : System) (t : ℕ) (k : s.Ω → s.Λ) : Prop := ∀ x l, s.reg x l t ↔ l = k x

theorem registers_unique {s : System} {t : ℕ} {k k' : s.Ω → s.Λ} (h : Registers s t k)
    (h' : Registers s t k') : k = k' :=
  funext fun x => (h' x (k x)).1 ((h x (k x)).2 rfl)

variable {Ω Λ : Type}

/-- The first registration as a bijection onto the used marks of the second. -/
noncomputable def toRange (k₁ k₂ : Ω → Λ) (h₁ : Injective k₁) (hr : Set.range k₁ = Set.range k₂) :
    Ω ≃ Set.range k₂ :=
  (Equiv.ofInjective k₁ h₁).trans (Equiv.subtypeEquivProp (by rw [hr]))

/-- The relative permutation between two injective registrations with the same used marks:
`k₂ ∘ relPerm = k₁`. -/
noncomputable def relPerm (k₁ k₂ : Ω → Λ) (h₁ : Injective k₁) (h₂ : Injective k₂)
    (hr : Set.range k₁ = Set.range k₂) : Equiv.Perm Ω :=
  rel (toRange k₁ k₂ h₁ hr) (Equiv.ofInjective k₂ h₂)

theorem relPerm_spec (k₁ k₂ : Ω → Λ) (h₁ : Injective k₁) (h₂ : Injective k₂)
    (hr : Set.range k₁ = Set.range k₂) (x : Ω) : k₂ (relPerm k₁ k₂ h₁ h₂ hr x) = k₁ x := by
  simp only [relPerm, rel, Equiv.trans_apply]
  rw [Equiv.apply_ofInjective_symm h₂]
  rfl

theorem relPerm_eq_one (k : Ω → Λ) (h₁ h₂ : Injective k) (hr : Set.range k = Set.range k) :
    relPerm k k h₁ h₂ hr = 1 :=
  Equiv.ext fun x => h₂ (relPerm_spec k k h₁ h₂ hr x)

omit [Fintype n] [DecidableEq n] in
/-- σ for the pairing through the reference registration k₂ is the relative permutation. -/
theorem spinePerm_rel (k₁ k₂ : Ω → Λ) (h₁ : Injective k₁) (h₂ : Injective k₂)
    (hr : Set.range k₁ = Set.range k₂) (eΩ : Ω ≃ n) :
    spinePerm (toRange k₁ k₂ h₁ hr) eΩ (selfNumbering (Equiv.ofInjective k₂ h₂) eΩ) =
      coordPerm eΩ (relPerm k₁ k₂ h₁ h₂ hr) :=
  spinePerm_selfNumbering _ _ eΩ

/-- **Settling kills the relative permutation.** In a system satisfying the six, the relative
permutation between registrations at any two replays after settling is the identity. -/
theorem P_relPerm_eventually_one (s : System) (hP : P s) :
    ∃ N, ∀ t₁ t₂, N ≤ t₁ → N ≤ t₂ → ∀ (k₁ k₂ : s.Ω → s.Λ) (h₁ : Injective k₁)
      (h₂ : Injective k₂) (hr : Set.range k₁ = Set.range k₂),
      Registers s t₁ k₁ → Registers s t₂ k₂ → relPerm k₁ k₂ h₁ h₂ hr = 1 := by
  obtain ⟨N, κ, hg, -⟩ := P_imp_Q s hP
  refine ⟨N, fun t₁ t₂ ht₁ ht₂ k₁ k₂ h₁ h₂ hr r₁ r₂ => ?_⟩
  have e₁ : k₁ = κ := registers_unique r₁ (fun x l => hg t₁ ht₁ x l)
  have e₂ : k₂ = κ := registers_unique r₂ (fun x l => hg t₂ ht₂ x l)
  refine Equiv.ext fun x => h₂ ?_
  rw [relPerm_spec k₁ k₂ h₁ h₂ hr, e₁, e₂]; rfl

/-- For a settled system the relative permutation between any two replays is the identity. -/
theorem settled_relPerm_one (s : System) (hs : Settled s) (t₁ t₂ : ℕ) (k₁ k₂ : s.Ω → s.Λ)
    (h₁ : Injective k₁) (h₂ : Injective k₂) (hr : Set.range k₁ = Set.range k₂)
    (r₁ : Registers s t₁ k₁) (r₂ : Registers s t₂ k₂) : relPerm k₁ k₂ h₁ h₂ hr = 1 := by
  have e₁ : k₁ = kappa s hs := registers_unique r₁ (fun x l => kappa_spec s hs x l t₁)
  have e₂ : k₂ = kappa s hs := registers_unique r₂ (fun x l => kappa_spec s hs x l t₂)
  refine Equiv.ext fun x => h₂ ?_
  rw [relPerm_spec k₁ k₂ h₁ h₂ hr, e₁, e₂]; rfl

/-- After settling, no motion below the registration relative to any post-settling reference. -/
theorem post_settling_static (s : System) (hP : P s) :
    ∃ N, ∀ t₁ t₂, N ≤ t₁ → N ≤ t₂ → ∀ (k₁ k₂ : s.Ω → s.Λ) (h₁ : Injective k₁)
      (h₂ : Injective k₂) (hr : Set.range k₁ = Set.range k₂),
      Registers s t₁ k₁ → Registers s t₂ k₂ → ∀ (eΩ : s.Ω ≃ n) (lam : ℝ) (y : E n),
        replay (tau (coordPerm eΩ (relPerm k₁ k₂ h₁ h₂ hr))) (tau_skew _) lam y = y := by
  obtain ⟨N, hN⟩ := P_relPerm_eventually_one s hP
  refine ⟨N, fun t₁ t₂ ht₁ ht₂ k₁ k₂ h₁ h₂ hr r₁ r₂ eΩ lam y => ?_⟩
  have h1 : coordPerm eΩ (relPerm k₁ k₂ h₁ h₂ hr) = 1 := by
    rw [hN t₁ t₂ ht₁ ht₂ k₁ k₂ h₁ h₂ hr r₁ r₂]; ext i; simp [coordPerm]
  rw [h1]
  exact ToE.LastingDynamics.identity_static lam y

open ToE.NullAndO ToE.Development in
/-- **From the point to lasting motion, with σ the relative permutation** between a settled
registration k₁ and a reference registration k₂ of the same possibilities onto the same marks
(numbered by eΩ, marks paired through k₂). Lasting dissipative motion iff the relative
permutation, an intrinsic permutation of Ω, is not an involution. -/
theorem from_point_to_lasting_rel (s : System) (h0 : ¬ RegDistinction s 0) (hP : P s)
    (k₁ k₂ : s.Ω → s.Λ) (h₁ : Injective k₁) (h₂ : Injective k₂)
    (hr : Set.range k₁ = Set.range k₂) (eΩ : s.Ω ≃ n) {lam : ℝ} (hlam : lam ≠ 0) :
    let σ := coordPerm eΩ (relPerm k₁ k₂ h₁ h₂ hr)
    (∃ t, ¬ RegDistinction s t ∧ RegDistinction s (t + 1)) ∧ EventuallyStatic s ∧
      (∀ y : E n, Tendsto (fun k => (replay (tau σ) (tau_skew σ) lam)^[k] y) atTop
        (𝓝 ((LinearMap.ker (tau σ : E n →ₗ[ℝ] E n)).starProjection y))) ∧
      ((∃ y : E n, ∀ k,
        (replay (tau σ) (tau_skew σ) lam)^[k + 1] y ≠ (replay (tau σ) (tau_skew σ) lam)^[k] y ∧
        ‖(replay (tau σ) (tau_skew σ) lam)^[k + 1] y‖ <
          ‖(replay (tau σ) (tau_skew σ) lam)^[k] y‖) ↔
        ∃ x, relPerm k₁ k₂ h₁ h₂ hr (relPerm k₁ k₂ h₁ h₂ hr x) ≠ x) := by
  intro σ
  obtain ⟨a, b, c, d⟩ := ToE.LastingDynamics.from_point_to_lasting s h0 hP σ hlam
  exact ⟨a, b, c, d.trans (coordPerm_moves_iff eΩ _)⟩

/-! ### A system satisfying the six with a transient three-cycle reference -/

/-- Three possibilities, three marks; registration a three-cycle at replay 0, the identity
afterwards. -/
abbrev cycleSys : System := ⟨Fin 3, Fin 3, fun x l t => if t = 0 then l = finRotate 3 x else l = x⟩

theorem P_cycleSys : P cycleSys := by
  refine Q_imp_P _ ⟨1, id, fun t ht x l => ?_, fun _ _ h => h,
    ⟨List.finRange 3, fun x => List.mem_finRange x⟩, ⟨0, 1, by decide⟩⟩
  show (if t = 0 then l = finRotate 3 x else l = x) ↔ l = x
  simp [show t ≠ 0 by omega]

theorem cycleSys_registers_zero : Registers cycleSys 0 (finRotate 3) := fun x l => by
  show (if (0 : ℕ) = 0 then l = finRotate 3 x else l = x) ↔ _
  simp

theorem cycleSys_registers_one : Registers cycleSys 1 id := fun x l => by
  show (if (1 : ℕ) = 0 then l = finRotate 3 x else l = x) ↔ _
  simp

theorem cycleSys_range :
    Set.range (id : Fin 3 → Fin 3) = Set.range (finRotate 3 : Fin 3 → Fin 3) := by
  rw [Set.range_id, (finRotate 3).surjective.range_eq]

/-- **The six allow a lasting reference.** Relative to its replay-0 registration, the settled
registration of `cycleSys` has a three-cycle as relative permutation, and the τ replay has a
state that moves at every step with strictly decreasing burden. -/
theorem transient_reference_lasting {lam : ℝ} (hlam : lam ≠ 0) :
    P cycleSys ∧ Registers cycleSys 0 (finRotate 3) ∧ Registers cycleSys 1 id ∧
      ∃ y : E (Fin 3), ∀ k,
        let σ := coordPerm (Equiv.refl (Fin 3))
          (relPerm (id : Fin 3 → Fin 3) (finRotate 3) injective_id (finRotate 3).injective
            cycleSys_range)
        (replay (tau σ) (tau_skew σ) lam)^[k + 1] y ≠ (replay (tau σ) (tau_skew σ) lam)^[k] y ∧
          ‖(replay (tau σ) (tau_skew σ) lam)^[k + 1] y‖ <
            ‖(replay (tau σ) (tau_skew σ) lam)^[k] y‖ := by
  refine ⟨P_cycleSys, cycleSys_registers_zero, cycleSys_registers_one, ?_⟩
  set g := relPerm (id : Fin 3 → Fin 3) (finRotate 3) injective_id (finRotate 3).injective
    cycleSys_range
  have hg : ∀ x, finRotate 3 (g x) = x := relPerm_spec _ _ _ _ _
  have hg' : ∀ x, g x = (finRotate 3).symm x := fun x => by
    rw [Equiv.eq_symm_apply]; exact hg x
  have hmove : ∃ x, g (g x) ≠ x := ⟨0, by rw [hg', hg']; decide⟩
  obtain ⟨y, hy⟩ := (ToE.LastingDynamics.spine_lasting_iff _ hlam).2
    ((coordPerm_moves_iff (Equiv.refl (Fin 3)) g).2 hmove)
  exact ⟨y, hy⟩

end Relative

end ToE.SpineInterface
