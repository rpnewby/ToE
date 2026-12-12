import Mathlib
import SixConditions
import GeneratorDrops
import NullSeparation

/-!
# NULL and the condition O

Formally, O (`CondO`) says "there are two different possibilities": a distinction exists in the
description. The owner reads O as "something is registered". This file makes the relation
between these readings exact, using the repo's NULL construction (`NullSeparation.withNull`:
the world together with a reference possibility, NULL, that is never registered).

Vocabulary.
* `IsNull s x`: possibility `x` has an empty record at every replay (no mark, ever).
* `record s x`: the set of (mark, replay) pairs `x` carries.
* `Five s`: R, A, C, F and S hold at every replay.
* `Hist s`: the history quotient (x ~ y iff they carry the same marks at every replay).
* `RegDistinction s t`: two possibilities with different records at replay `t` (a *registered*
  distinction, as opposed to `CondO`, a *describable* one).

## O1: the single-point model and NULL
* `point_not_null`, `null_withNull`: the point model's possibility is registered (at every
  replay), while NULL is never registered. So the point model is not NULL.
* `classify_notO_five`: the models of ¬O together with R, A, C, F, S at every replay are exactly
  (i) the systems with no possibility (Λ and reg arbitrary; reg is vacuous), and
  (ii) the systems with exactly one possibility carrying one fixed mark `l0` at every replay and
  nothing else (Λ arbitrary but containing `l0`; unused marks are allowed).
* `classify_iso`: on the registered part (`used`: marks actually carried), every such model is
  isomorphic either to `emptySys` or to `GeneratorDrops.point`.
* `single_null_iff_not_F`: for a one-possibility system, F at all replays rules NULL out; the
  one-possibility system whose possibility is NULL (`nullPoint = withNull emptySys`) satisfies
  R, A, C, S but not F (`nullPoint_profile`). So among one-possibility systems F is exactly what
  separates the point from NULL.
* `hist_subsingleton_of_notO`: the history quotient of any ¬O model has at most one class.

## O2: NULL under generation
* `Conservative g`: `g ∅ = ∅` (no record from no record). Images, preimages, unions of images
  (`⋃ a ∈ S, G a`), unions of conservative operators, compositions, the replay shift and the
  persistence (S-) closure are conservative; so is any linear map on the zero vector
  (`linear_conservative`, covering the linear replay operators of `ReplayEvolution`).
* `null_closed_gen`, `null_closed_iterate`: an unregistered possibility stays unregistered under
  every conservative step and every finite iteration.
* `null_closed_local`: the same for interacting generation (a step may read the whole record
  map) provided it is locally conservative (empty record in, empty record out).
* Converse boundary: `creates_imp_not_conservative` (by definition) and the explicit seeding
  example `seed_registers_null`.

## O3: when O becomes necessary
* `condO_withNull_iff`: O holds for the world with NULL iff there is at least one possibility.
  This is a describable distinction (NULL vs its complement); no registration is needed.
* `regDistinction_withNull_iff`: the world with NULL has a *registered* distinction at `t` iff
  something is registered at `t`. With F at `t` this holds as soon as Ω is nonempty
  (`O3_main`), and the distinction is a separation (`NullSeparation.separates_withNull_iff`).
* `emptySys_profile`, `nonempty_not_derivable`, `condO_withNull_not_derivable`: the empty system
  satisfies R, A, C, F, S at every replay and ¬O, and its world-with-NULL still has ¬O. So
  "there is at least one possibility" is not derivable from the other five conditions, even with
  the NULL construction.
* `point_O_contrast`: the point model has ¬O but its world-with-NULL has O, separation and a
  registered distinction at every replay.
* `condO_iff_hist_nontrivial`: under R and F at one replay, O is equivalent to the history
  quotient having two classes; `shared_condO_hist_trivial` shows R/F cannot be dropped.

Verdict. O, read on the world with NULL, reduces exactly to existence (Nonempty Ω); read as a
registered distinction, it reduces to "something is registered", which F turns into existence.
Existence itself is not derivable from R, A, C, F, S (countermodel `emptySys`). O for the
world itself (two possibilities of Ω) is strictly stronger and not implied by existence
(countermodel `point`). Open: nothing in this file decides whether a world must exist; that is
the irreducible residue, and it is a premise, not a theorem.
-/

namespace ToE.NullAndO

open ToE.SixConditions ToE.GeneratorDrops ToE.NullSeparation

/-! ## NULL -/

/-- The record of a possibility: every (mark, replay) pair it carries. -/
def record (s : System) (x : s.Ω) : Set (s.Λ × Nat) := {p | s.reg x p.1 p.2}

/-- NULL: a possibility whose record is empty at every replay. -/
def IsNull (s : System) (x : s.Ω) : Prop := ∀ l t, ¬ s.reg x l t

theorem isNull_iff_record_empty (s : System) (x : s.Ω) : IsNull s x ↔ record s x = ∅ := by
  constructor
  · intro h
    ext ⟨l, t⟩
    simp only [record, Set.mem_empty_iff_false, iff_false]
    exact h l t
  · intro h l t hr
    have : (l, t) ∈ record s x := hr
    rw [h] at this
    exact this

theorem traceless_iff (s : System) : Traceless s ↔ ∃ x, IsNull s x := Iff.rfl

/-- NULL in `withNull` is NULL in this sense. -/
theorem null_withNull (s : System) : IsNull (withNull s) none := fun _ _ h => h

theorem some_withNull_isNull_iff (s : System) (x : s.Ω) :
    IsNull (withNull s) (some x) ↔ IsNull s x := Iff.rfl

/-! ## O1: the point model is not NULL -/

theorem point_registered : ∀ (x : point.Ω) (l : point.Λ) (t : Nat), point.reg x l t :=
  fun _ _ _ => trivial

theorem point_not_null (x : point.Ω) : ¬ IsNull point x := fun h => h () 0 trivial

theorem not_condO_iff (s : System) : ¬ CondO s ↔ Subsingleton s.Ω := by
  constructor
  · intro h
    exact ⟨fun a b => by
      by_contra hab
      exact h ⟨a, b, hab⟩⟩
  · rintro ⟨h⟩ ⟨a, b, hab⟩
    exact hab (h a b)

/-- R, A, C, F and S at every replay. -/
def Five (s : System) : Prop :=
  Always (RAt s) ∧ Always (AAt s) ∧ Always (CAt s) ∧ Always (FAt s) ∧ Always (SAt s)

/-- One possibility, carrying one fixed mark `l0` at every replay and nothing else. -/
def PointLike (s : System) : Prop :=
  ∃ (x0 : s.Ω) (l0 : s.Λ), (∀ x, x = x0) ∧ ∀ x l t, s.reg x l t ↔ l = l0

theorem five_of_isEmpty (s : System) (h : IsEmpty s.Ω) : Five s :=
  ⟨fun _ x => (h.false x).elim, fun _ => ⟨[], fun x => (h.false x).elim⟩,
    fun _ x => (h.false x).elim, fun _ x => (h.false x).elim, fun _ x => (h.false x).elim⟩

/-- **Classification of ¬O with the other five.** -/
theorem classify_notO_five (s : System) :
    (¬ CondO s ∧ Five s) ↔ (IsEmpty s.Ω ∨ PointLike s) := by
  constructor
  · rintro ⟨hO, _, _, hC, hF, hS⟩
    rcases isEmpty_or_nonempty s.Ω with h | ⟨⟨x0⟩⟩
    · exact Or.inl h
    · right
      have hsub := (not_condO_iff s).1 hO
      obtain ⟨l0, hl0⟩ := hF 0 x0
      have hall : ∀ t, s.reg x0 l0 t := by
        intro t
        induction t with
        | zero => exact hl0
        | succ t ih => exact hS t x0 l0 ih
      refine ⟨x0, l0, fun x => Subsingleton.elim x x0, fun x l t => ?_⟩
      rw [Subsingleton.elim x x0]
      exact ⟨fun h => hC t x0 l l0 h (hall t), fun h => h ▸ hall t⟩
  · rintro (h | ⟨x0, l0, hx, hreg⟩)
    · exact ⟨fun ⟨a, _, _⟩ => (h.false a).elim, five_of_isEmpty s h⟩
    · refine ⟨fun ⟨a, b, hab⟩ => hab ((hx a).trans (hx b).symm),
        fun _ x y _ _ _ => (hx x).trans (hx y).symm,
        fun t => ⟨[l0], fun x l h => by rw [(hreg x l t).1 h]; simp⟩,
        fun t x l m hl hm => ((hreg x l t).1 hl).trans ((hreg x m t).1 hm).symm,
        fun t x => ⟨l0, (hreg x l0 t).2 rfl⟩,
        fun t x l h => (hreg x l (t + 1)).2 ((hreg x l t).1 h)⟩

/-- Isomorphism of registration systems. -/
structure Iso (s s' : System) where
  eΩ : s.Ω ≃ s'.Ω
  eΛ : s.Λ ≃ s'.Λ
  reg_iff : ∀ x l t, s.reg x l t ↔ s'.reg (eΩ x) (eΛ l) t

/-- The registered part of a system: only marks that are carried somewhere, sometime. -/
abbrev used (s : System) : System where
  Ω := s.Ω
  Λ := {l : s.Λ // ∃ x t, s.reg x l t}
  reg x l t := s.reg x l.1 t

/-- The empty system: no possibility, no mark. -/
abbrev emptySys : System where
  Ω := Empty
  Λ := Empty
  reg _ _ _ := False

/-- **Up to isomorphism of the registered part there are exactly two ¬O models.** -/
theorem classify_iso (s : System) (h : ¬ CondO s ∧ Five s) :
    Nonempty (Iso (used s) emptySys) ∨ Nonempty (Iso (used s) point) := by
  rcases (classify_notO_five s).1 h with he | ⟨x0, l0, hx, hreg⟩
  · left
    have := he
    have : IsEmpty (used s).Λ := ⟨fun ⟨_, x, _⟩ => he.false x⟩
    exact ⟨⟨Equiv.equivEmpty _, Equiv.equivEmpty _, fun x => (he.false x).elim⟩⟩
  · right
    have hl : ∀ l : (used s).Λ, l = ⟨l0, x0, 0, (hreg x0 l0 0).2 rfl⟩ := by
      rintro ⟨l, x, t, hr⟩
      exact Subtype.ext ((hreg x l t).1 hr)
    exact ⟨⟨⟨fun _ => (), fun _ => x0, fun x => (hx x).symm, fun _ => rfl⟩,
      ⟨fun _ => (), fun _ => ⟨l0, x0, 0, (hreg x0 l0 0).2 rfl⟩, fun l => (hl l).symm,
        fun _ => rfl⟩,
      fun x l t => ⟨fun _ => trivial, fun _ => (hreg x l.1 t).2 (by rw [hl l])⟩⟩⟩

/-- F at every replay excludes NULL; a NULL possibility excludes F at every replay. (In a
one-possibility system this says: the possibility is the point or NULL according as F holds.) -/
theorem single_null_iff_not_F (s : System) (x0 : s.Ω) :
    (Always (FAt s) → ¬ IsNull s x0) ∧ (IsNull s x0 → ∀ t, ¬ FAt s t) := by
  refine ⟨fun hF hN => ?_, fun hN t hF => ?_⟩
  · obtain ⟨l, hl⟩ := hF 0 x0
    exact hN l 0 hl
  · obtain ⟨l, hl⟩ := hF x0
    exact hN l t hl

/-- The world with NULL never satisfies F: NULL carries no mark. -/
theorem not_FAt_withNull (s : System) (t : Nat) : ¬ FAt (withNull s) t := fun h => by
  obtain ⟨_, hl⟩ := h none
  exact hl

theorem RAt_withNull (s : System) (t : Nat) (h : RAt s t) : RAt (withNull s) t := by
  rintro (_ | x) (_ | y) l hx hy
  · rfl
  · exact hx.elim
  · exact (hy : False).elim
  · exact congrArg some (h x y l hx hy)

theorem CAt_withNull (s : System) (t : Nat) (h : CAt s t) : CAt (withNull s) t := by
  rintro (_ | x) l m hl hm
  · exact (hl : False).elim
  · exact h x l m hl hm

theorem SAt_withNull (s : System) (t : Nat) (h : SAt s t) : SAt (withNull s) t := by
  rintro (_ | x) l hl
  · exact hl
  · exact h x l hl

theorem AAt_withNull (s : System) (t : Nat) (h : AAt s t) : AAt (withNull s) t := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, ?_⟩
  rintro (_ | x) l hl
  · exact (hl : False).elim
  · exact hL x l hl

/-- The one-possibility system whose possibility is NULL. -/
abbrev nullPoint : System := withNull emptySys

theorem nullPoint_profile :
    ¬ CondO nullPoint ∧ IsNull nullPoint none ∧ Always (RAt nullPoint) ∧
      Always (AAt nullPoint) ∧ Always (CAt nullPoint) ∧ Always (SAt nullPoint) ∧
      ∀ t, ¬ FAt nullPoint t := by
  obtain ⟨hR, hA, hC, _, hS⟩ := five_of_isEmpty emptySys inferInstance
  refine ⟨?_, null_withNull _, fun t => RAt_withNull _ t (hR t),
    fun t => AAt_withNull _ t (hA t), fun t => CAt_withNull _ t (hC t),
    fun t => SAt_withNull _ t (hS t), not_FAt_withNull _⟩
  rintro ⟨a, b, hab⟩
  rcases a with _ | a
  · rcases b with _ | b
    · exact hab rfl
    · exact b.elim
  · exact a.elim

/-! ## History quotient -/

/-- Same record at every replay. -/
def histSetoid (s : System) : Setoid s.Ω where
  r x y := ∀ l t, s.reg x l t ↔ s.reg y l t
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h l t => (h l t).symm,
    fun h1 h2 l t => (h1 l t).trans (h2 l t)⟩

abbrev Hist (s : System) : Type := Quotient (histSetoid s)

theorem hist_subsingleton_of_notO (s : System) (h : ¬ CondO s) : Subsingleton (Hist s) := by
  have := (not_condO_iff s).1 h
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun x y => ?_⟩
  rw [Subsingleton.elim x y]

theorem condO_of_hist_nontrivial (s : System) (h : ∃ a b : Hist s, a ≠ b) : CondO s := by
  obtain ⟨a, b, hab⟩ := h
  revert hab
  refine Quotient.inductionOn₂ a b fun x y hxy => ⟨x, y, fun e => hxy ?_⟩
  rw [e]

theorem hist_nontrivial_of_condO (s : System) (hO : CondO s) (t : Nat) (hR : RAt s t)
    (hF : FAt s t) : ∃ a b : Hist s, a ≠ b := by
  obtain ⟨x, y, hxy⟩ := hO
  refine ⟨Quotient.mk (histSetoid s) x, Quotient.mk (histSetoid s) y, fun e => hxy ?_⟩
  have h2 : ∀ l t, s.reg x l t ↔ s.reg y l t := Quotient.exact e
  exact separates_of_R_F s t hR hF x y (fun l => h2 l t)

/-- Under R and F at one replay, O is nontrivial distinguishability by history. -/
theorem condO_iff_hist_nontrivial (s : System) (t : Nat) (hR : RAt s t) (hF : FAt s t) :
    CondO s ↔ ∃ a b : Hist s, a ≠ b :=
  ⟨fun hO => hist_nontrivial_of_condO s hO t hR hF, condO_of_hist_nontrivial s⟩

/-- Without R the equivalence fails: two possibilities, one history class. -/
theorem shared_condO_hist_trivial : CondO shared ∧ Subsingleton (Hist shared) := by
  refine ⟨drop_R.1, ⟨fun a b => Quotient.inductionOn₂ a b fun x y => ?_⟩⟩
  exact Quotient.sound (fun _ _ => Iff.rfl)

/-! ## O2: NULL under generation -/

section Generation

variable {α β γ : Type}

/-- A generation step is conservative if it creates no record from no record. -/
def Conservative (g : Set α → Set β) : Prop := g ∅ = ∅

theorem conservative_image (f : α → β) : Conservative (Set.image f) := Set.image_empty f

theorem conservative_preimage (f : β → α) : Conservative (Set.preimage f : Set α → Set β) :=
  Set.preimage_empty

/-- Generation from existing records: each record element generates a set. -/
theorem conservative_biUnion (G : α → Set β) : Conservative (fun S => ⋃ a ∈ S, G a) := by
  simp [Conservative]

theorem conservative_iUnion {ι : Type} (g : ι → Set α → Set β) (h : ∀ i, Conservative (g i)) :
    Conservative (fun S => ⋃ i, g i S) := by
  simp only [Conservative] at *
  simp [h]

theorem conservative_comp (g : Set α → Set β) (k : Set β → Set γ) (hg : Conservative g)
    (hk : Conservative k) : Conservative (k ∘ g) := by
  simp only [Conservative, Function.comp] at *
  rw [hg, hk]

/-- Anything that only outputs what is generated by elements of its input is conservative. -/
theorem conservative_of_subset_biUnion (g : Set α → Set β) (G : α → Set β)
    (h : ∀ S, g S ⊆ ⋃ a ∈ S, G a) : Conservative g := by
  have := h ∅
  simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty] at this
  exact Set.subset_empty_iff.1 this

theorem conservative_iterate (g : Set α → Set α) (hg : Conservative g) (n : Nat) :
    g^[n] ∅ = ∅ :=
  Function.iterate_fixed hg n

/-- Creating a record from no record is, by definition, non-conservative. -/
theorem creates_imp_not_conservative (g : Set α → Set β) (h : (g ∅).Nonempty) :
    ¬ Conservative g := fun hg => by
  rw [Conservative] at hg
  rw [hg] at h
  exact Set.not_nonempty_empty h

/-- Replay shift: the record one replay later. -/
def shift {Λ : Type} : Set (Λ × Nat) → Set (Λ × Nat) :=
  Set.preimage (fun p => (p.1, p.2 + 1))

/-- Persistence closure: a mark carried at t is carried at every later replay. -/
def persist {Λ : Type} (S : Set (Λ × Nat)) : Set (Λ × Nat) :=
  ⋃ k : Nat, (fun p : Λ × Nat => (p.1, p.2 + k)) '' S

theorem conservative_shift {Λ : Type} : Conservative (shift : Set (Λ × Nat) → Set (Λ × Nat)) :=
  conservative_preimage _

theorem conservative_persist {Λ : Type} :
    Conservative (persist : Set (Λ × Nat) → Set (Λ × Nat)) :=
  conservative_iUnion _ (fun _ => conservative_image _)

/-- Linear replay operators (as in `ReplayEvolution`) keep the zero state: every power of a
linear map sends 0 to 0. -/
theorem linear_conservative {R E : Type} [Semiring R] [AddCommMonoid E] [Module R E]
    (T : E →ₗ[R] E) (n : Nat) : (T ^ n) 0 = 0 := map_zero _

/-- One generation step applied to every possibility's record. -/
abbrev genSys (s : System) (g : Set (s.Λ × Nat) → Set (s.Λ × Nat)) : System where
  Ω := s.Ω
  Λ := s.Λ
  reg x l t := (l, t) ∈ g (record s x)

theorem record_genSys (s : System) (g : Set (s.Λ × Nat) → Set (s.Λ × Nat)) (x : s.Ω) :
    record (genSys s g) x = g (record s x) := rfl

/-- **NULL is closed under conservative generation.** -/
theorem null_closed_gen (s : System) (g : Set (s.Λ × Nat) → Set (s.Λ × Nat))
    (hg : Conservative g) (x : s.Ω) (hx : IsNull s x) : IsNull (genSys s g) x := by
  rw [isNull_iff_record_empty, record_genSys, (isNull_iff_record_empty s x).1 hx]
  exact hg

/-- ... and under any finite iteration of it. -/
theorem null_closed_iterate (s : System) (g : Set (s.Λ × Nat) → Set (s.Λ × Nat))
    (hg : Conservative g) (x : s.Ω) (hx : IsNull s x) (n : Nat) : g^[n] (record s x) = ∅ := by
  rw [(isNull_iff_record_empty s x).1 hx]
  exact conservative_iterate g hg n

/-- Interacting generation: a step may read the whole record map. It is locally conservative
if a possibility with an empty record still has an empty record afterwards. -/
def LocallyConservative {Ω : Type} (G : (Ω → Set α) → Ω → Set α) : Prop :=
  ∀ r x, r x = ∅ → G r x = ∅

theorem null_closed_local {Ω : Type} (G : (Ω → Set α) → Ω → Set α)
    (hG : LocallyConservative G) (r : Ω → Set α) (x : Ω) (hx : r x = ∅) (n : Nat) :
    (G^[n] r) x = ∅ := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hG _ x ih

/-- A generation that registers a possibility that was NULL is not conservative. -/
theorem registers_null_not_conservative (s : System) (g : Set (s.Λ × Nat) → Set (s.Λ × Nat))
    (x : s.Ω) (hx : IsNull s x) (hreg : ¬ IsNull (genSys s g) x) : ¬ Conservative g :=
  fun hg => hreg (null_closed_gen s g hg x hx)

/-- Seeding: add a fixed record element. -/
def seed (p : α) (S : Set α) : Set α := insert p S

theorem seed_not_conservative (p : α) : ¬ Conservative (seed p) :=
  creates_imp_not_conservative _ ⟨p, Set.mem_insert p ∅⟩

/-- Seeding registers NULL: in the point model with NULL, NULL acquires a record. -/
theorem seed_registers_null :
    IsNull (withNull point) none ∧
      ¬ IsNull (genSys (withNull point) (seed ((), 0))) none :=
  ⟨null_withNull _, fun h => h () 0 (Set.mem_insert _ _)⟩

end Generation

/-! ## O3: when O becomes necessary -/

/-- **O for the world with NULL is existence.** -/
theorem condO_withNull_iff (s : System) : CondO (withNull s) ↔ Nonempty s.Ω := by
  constructor
  · rintro ⟨a, b, hab⟩
    rcases a with _ | x
    · rcases b with _ | y
      · exact absurd rfl hab
      · exact ⟨y⟩
    · exact ⟨x⟩
  · rintro ⟨x⟩
    exact ⟨some x, none, Option.some_ne_none x⟩

theorem condO_withNull_of_condO (s : System) (h : CondO s) : CondO (withNull s) := by
  obtain ⟨a, _, _⟩ := h
  exact (condO_withNull_iff s).2 ⟨a⟩

/-- Two possibilities with different records at replay `t`. -/
def RegDistinctAt (s : System) (t : Nat) (a b : s.Ω) : Prop := ¬ ∀ l, s.reg a l t ↔ s.reg b l t

/-- A registered distinction at replay `t`. -/
def RegDistinction (s : System) (t : Nat) : Prop := ∃ a b, RegDistinctAt s t a b

theorem condO_of_regDistinction (s : System) (t : Nat) (h : RegDistinction s t) : CondO s := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, fun e => h (by rw [e]; exact fun _ => Iff.rfl)⟩

theorem registered_of_regDistinction (s : System) (t : Nat) (h : RegDistinction s t) :
    ∃ x l, s.reg x l t := by
  obtain ⟨a, b, h⟩ := h
  by_contra hn
  push Not at hn
  exact h (fun l => ⟨fun ha => (hn a l ha).elim, fun hb => (hn b l hb).elim⟩)

/-- A possibility is registered-distinct from NULL at `t` iff it carries a mark at `t`. -/
theorem regDistinctAt_null_iff (s : System) (x : s.Ω) (t : Nat) :
    RegDistinctAt (withNull s) t (some x) none ↔ ∃ l, s.reg x l t := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact h (fun l => ⟨fun hl => hn l hl, fun hl => (hl : False).elim⟩)
  · rintro ⟨l, hl⟩ h
    exact ((h l).1 hl : False)

/-- **The world with NULL has a registered distinction at `t` iff something is registered at
`t`.** -/
theorem regDistinction_withNull_iff (s : System) (t : Nat) :
    RegDistinction (withNull s) t ↔ ∃ x l, s.reg x l t := by
  constructor
  · intro h
    obtain ⟨o, l, hl⟩ := registered_of_regDistinction _ t h
    rcases o with _ | x
    · exact (hl : False).elim
    · exact ⟨x, l, hl⟩
  · rintro ⟨x, l, hl⟩
    exact ⟨some x, none, (regDistinctAt_null_iff s x t).2 ⟨l, hl⟩⟩

/-- Under F at `t`, existence and "something is registered at `t`" coincide. -/
theorem nonempty_iff_registered_of_F (s : System) (t : Nat) (hF : FAt s t) :
    Nonempty s.Ω ↔ ∃ x l, s.reg x l t := by
  constructor
  · rintro ⟨x⟩
    obtain ⟨l, hl⟩ := hF x
    exact ⟨x, l, hl⟩
  · rintro ⟨x, _, _⟩
    exact ⟨x⟩

/-- **Main O3 theorem.** For a system satisfying the five conditions at every replay, existence
of a possibility gives, for the world with NULL: O, separation, and a registered distinction at
every replay. Conversely O for the world with NULL gives existence. -/
theorem O3_main (s : System) (h5 : Five s) :
    (Nonempty s.Ω → CondO (withNull s) ∧ ∀ t, Separates (withNull s) t ∧
        RegDistinction (withNull s) t) ∧
      (CondO (withNull s) → Nonempty s.Ω) := by
  obtain ⟨hR, _, _, hF, _⟩ := h5
  refine ⟨fun hne => ⟨(condO_withNull_iff s).2 hne, fun t => ⟨?_, ?_⟩⟩,
    (condO_withNull_iff s).1⟩
  · exact (separates_withNull_iff s t).2 ⟨separates_of_R_F s t (hR t) (hF t), hF t⟩
  · exact (regDistinction_withNull_iff s t).2 ((nonempty_iff_registered_of_F s t (hF t)).1 hne)

/-- The empty system: the five conditions at every replay, ¬O, and still ¬O with NULL added
(its world-with-NULL is `nullPoint`, one unregistered possibility, F failing). -/
theorem emptySys_profile :
    Five emptySys ∧ ¬ CondO emptySys ∧ ¬ Nonempty emptySys.Ω ∧ ¬ CondO (withNull emptySys) ∧
      (∀ t, ¬ FAt (withNull emptySys) t) ∧ ∀ t, ¬ RegDistinction (withNull emptySys) t := by
  refine ⟨five_of_isEmpty _ inferInstance, fun ⟨a, _, _⟩ => a.elim, fun ⟨a⟩ => a.elim,
    fun h => ?_, not_FAt_withNull _, fun t h => ?_⟩
  · obtain ⟨a⟩ := (condO_withNull_iff _).1 h
    exact a.elim
  · obtain ⟨x, _, _⟩ := (regDistinction_withNull_iff _ t).1 h
    exact x.elim

/-- Existence is not derivable from R, A, C, F, S. -/
theorem nonempty_not_derivable : ¬ ∀ s : System, Five s → Nonempty s.Ω :=
  fun h => emptySys_profile.2.2.1 (h _ emptySys_profile.1)

/-- Nor is O for the world with NULL. -/
theorem condO_withNull_not_derivable : ¬ ∀ s : System, Five s → CondO (withNull s) :=
  fun h => emptySys_profile.2.2.2.1 (h _ emptySys_profile.1)

/-- The point model: ¬O for itself, but O, separation and a registered distinction at every
replay once NULL is added. So existence does not give O for Ω itself. -/
theorem point_O_contrast :
    Nonempty point.Ω ∧ ¬ CondO point ∧ CondO (withNull point) ∧
      ∀ t, Separates (withNull point) t ∧ RegDistinction (withNull point) t := by
  have h5 : Five point := by
    obtain ⟨_, hR, hA, hC, hF, hS, _⟩ := drop_O
    exact ⟨hR, hA, hC, hF, hS⟩
  obtain ⟨h1, _⟩ := O3_main point h5
  obtain ⟨hO, hsep⟩ := h1 ⟨()⟩
  exact ⟨⟨()⟩, drop_O.1, hO, hsep⟩

/-- Existence does not imply O for the world itself. -/
theorem condO_not_of_nonempty : ¬ ∀ s : System, Five s → Nonempty s.Ω → CondO s := fun h =>
  point_O_contrast.2.1 (h point (by
    obtain ⟨_, hR, hA, hC, hF, hS, _⟩ := drop_O
    exact ⟨hR, hA, hC, hF, hS⟩) ⟨()⟩)

end ToE.NullAndO
