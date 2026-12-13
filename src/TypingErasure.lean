import Mathlib
import FramePremise
import DegenerateGenerator
import ScaleSpaces

/-!
# Does any regime erase the role typing? (L14)

`DegenerateGenerator` showed that SU(5) is a symmetry only of the untyped carrier: with the L4
typing (support {O, A}, dynamical {R, C, F}) the symmetry of admissible dynamics is
S(U(3) × U(2)), and with a single type class (`untyped_no_charge`) no traceless charge is
conserved and all of U(5) is admissible. So SU(5) unification would be physical in this
framework exactly in a regime where the typing collapses to one class. This file decides when
that happens.

## The typing as a function of the arena

A role is support when its condition is invariant under the arena relation (`typeOf`), and
dynamical otherwise.

* `trivial_arena_all_support`: if the arena relates a snapshot only to itself (no
  re-presentation moves anything), every role is support: one class.
* `support_antitone`: a coarser arena relation can only remove roles from the support.
* `O_support_any`: O does not mention the registration, so it is support under every arena
  relation on a fixed frame; `no_arena_all_dynamical`: the opposite collapse (every role
  dynamical) is impossible on any frame. `A_support_finite`: on a finite mark set A is support
  under every relation, while the total relation on ℕ marks moves A (`total_arena_moves_A`).
* `total_arena_bool`: even the total arena (every snapshot related to every other) on the
  two-point frame gives exactly the L4 typing: the relation that moves everything movable still
  leaves 3 + 2.
* `realises_moves_nothing`, `realises_typing`: the re-presentations of `FramePremise` (realising
  sub-frames) change no condition, and a world keeps the L4 typing on every realising sub-frame.

## The marks arena, frame by frame and snapshot by snapshot

`localTyping r` types each role by invariance on the marks-arena class of `r` (all snapshots with
the marks in use of `r`); `marksTyping Ω Λ` is the typing of `ArenaTyping` on the frame
(Ω, Λ), invariance over every class.

* `local_collapse_iff`: the local typing is a single class exactly when ¬ (O ∧ some mark in use):
  at most one possibility, or nothing registered.
* `global_collapse_iff`: the frame typing is a single class exactly when ¬ (O ∧ Λ nonempty).
* `collapse_no_world`, `world_no_collapse`: a collapse never occurs at a snapshot satisfying O
  and F; `world_standard`, `local_standard`: at any snapshot satisfying O, C and two marks in use
  (in particular any satisfying O, R, C, F) the typing is exactly the L4 typing `tRole`.
  `global_standard`: on any frame with two possibilities and two marks it is `tRole`.
* `local_one_mark`: with exactly one mark in use (and O) the typing is `tSwap`, support
  {O, A, C}, dynamical {R, F}: still two classes of sizes 3 and 2, never one.
* Witnesses: `point_collapse` (Ω = Unit, the point: all support), `bool_standard` (Bool × Bool:
  the L4 typing), `oneMark_swap` (Bool × Unit: `tSwap`).

## Scale

For scale data (`ScaleSpaces.ScaleData`) the frame does not depend on the scale, so the frame
typing is scale-independent (`scale_global_standard`). The local typing at scale t:
* `scale_never_collapses`: with O, R and F are dynamical at every scale, so no scale, coarse or
  fine, erases the typing;
* `scale_fine_standard`: from some scale on, the typing is exactly `tRole` at every finer scale;
* `scale_coarse_one_mark`, `coarse_witness`: at a coarse scale where one mark is in use the typing
  is `tSwap`; a concrete scale datum on Bool has `tSwap` at scale 0 and `tRole` from scale 1 on.
So the typing does change with scale, but only by moving C, and only between two 3 + 2 typings.

## Consequences for the carrier

* `collapsed_symmetry`: under a collapsed typing every skew-Hermitian generator is admissible, no
  nonzero traceless charge is conserved, and every matrix (in particular all of SU(5)) is
  type-preserving: SU(5) is the symmetry there.
* `standard_charge`: wherever the typing is `tRole` the traceless conserved charges are exactly
  the multiples of hypercharge (`role_conserved_traceless_iff`); `standard_not_all_admissible`:
  some skew-Hermitian generator is not admissible.

## Verdict on L14

(b), relative to the framework's arenas and scales. The typing collapses exactly where O fails
(at most one possibility, the point) or nothing is registered (no mark in use, or no marks), that
is exactly on frames and snapshots that host no registration satisfying O and F. In every regime
the framework admits as a world (O and F hold, at every scale of every scale datum, on every
realising re-presentation) R and F are dynamical and O is support, so the typing has two classes;
it is 3 + 2 L4 typing at every fine scale and `tSwap` (also 3 + 2) at a coarse single-mark scale.
The opposite collapse (all dynamical) is impossible because no arena relation on a frame moves
O. Hence SU(5) is the symmetry only of the degenerate point/NULL regime, where there are no
distinctions to unify; it is not the symmetry of any regime with a world, and there is no regime
above which the 3 + 2 typing "emerges". SU(5) unification is not physical in this framework
unless an arena is admitted that relates snapshots on frames of different size (moving O),
which the realising re-presentations of `FramePremise` exclude by definition.
-/

namespace ToE.TypingErasure

open ToE.SixConditions ToE.ArenaTyping ToE.FramePremise ToE.DegenerateGenerator Matrix

/-! ## 1. Typing as a function of the arena relation -/

section Generic

variable {Snap R : Type*}

theorem typeOf_support_iff (E : Snap → Snap → Prop) (cond : R → Snap → Prop) (k : R) :
    typeOf E cond k = .support ↔ ArenaInvariant E (cond k) := by
  unfold typeOf
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => (by cases e), fun h' => absurd h' h⟩

theorem typeOf_dynamical_iff (E : Snap → Snap → Prop) (cond : R → Snap → Prop) (k : R) :
    typeOf E cond k = .dynamical ↔ ¬ ArenaInvariant E (cond k) := by
  unfold typeOf
  split_ifs with h
  · exact ⟨fun e => (by cases e), fun h' => absurd h h'⟩
  · exact ⟨fun _ => h, fun _ => rfl⟩

/-- If the arena relates each snapshot only to itself, every role is support: one class. -/
theorem trivial_arena_all_support (E : Snap → Snap → Prop) (hE : ∀ s s', E s s' → s = s')
    (cond : R → Snap → Prop) (k : R) : typeOf E cond k = .support :=
  (typeOf_support_iff E cond k).2 fun s s' h => by rw [hE s s' h]

/-- A finer arena relation has at least the support of a coarser one. -/
theorem support_antitone (E E' : Snap → Snap → Prop) (hEE : ∀ s s', E s s' → E' s s')
    (cond : R → Snap → Prop) (k : R) (h : typeOf E' cond k = .support) :
    typeOf E cond k = .support :=
  (typeOf_support_iff E cond k).2 fun s s' hs => (typeOf_support_iff E' cond k).1 h s s' (hEE s s' hs)

end Generic

/-! ## 2. The five snapshot conditions on a frame -/

section Frame

variable {Ω Λ : Type}

/-- The five snapshot conditions in role order O, R, A, C, F. -/
def roleCond (Ω Λ : Type) : Fin 5 → (Ω → Λ → Prop) → Prop :=
  ![fun _ => snapO Ω, snapR, snapA, snapC, snapF]

/-- O is support under every arena relation on a fixed frame. -/
theorem O_support_any (E : (Ω → Λ → Prop) → (Ω → Λ → Prop) → Prop) :
    typeOf E (roleCond Ω Λ) 0 = .support :=
  (typeOf_support_iff _ _ _).2 fun _ _ _ => Iff.rfl

theorem snapA_of_finite [Finite Λ] (r : Ω → Λ → Prop) : snapA r :=
  (A_iff_usedMarks_finite r).2 (Set.toFinite _)

/-- On a finite mark set A is support under every arena relation. -/
theorem A_support_finite [Finite Λ] (E : (Ω → Λ → Prop) → (Ω → Λ → Prop) → Prop) :
    typeOf E (roleCond Ω Λ) 2 = .support :=
  (typeOf_support_iff _ _ _).2 fun r r' _ => iff_of_true (snapA_of_finite r) (snapA_of_finite r')

/-- No arena relation on a frame makes every role dynamical: O never moves. -/
theorem no_arena_all_dynamical (E : (Ω → Λ → Prop) → (Ω → Λ → Prop) → Prop) :
    ¬ ∀ k, typeOf E (roleCond Ω Λ) k = .dynamical := fun h => by
  have h0 := h 0
  rw [O_support_any] at h0
  cases h0

/-- The total relation on ℕ-marked snapshots moves A. -/
theorem total_arena_moves_A :
    ¬ ArenaInvariant (fun _ _ => True) (snapA : (ℕ → ℕ → Prop) → Prop) := by
  intro h
  have h1 : snapA (fun (_ : ℕ) (_ : ℕ) => False) := ⟨[], fun _ _ hl => hl.elim⟩
  have h2 : ¬ snapA (fun (x : ℕ) (l : ℕ) => l = x) := by
    rintro ⟨L, hL⟩
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset L.toFinset
    exact hn (List.mem_toFinset.2 (hL n n rfl))
  exact h2 ((h _ _ trivial).1 h1)

/-- The total arena on the two-point frame: the relation that moves everything movable gives
exactly the L4 typing. -/
theorem total_arena_bool :
    typeOf (fun _ _ : Bool → Bool → Prop => True) (roleCond Bool Bool) = tRole := by
  have hR : typeOf (fun _ _ : Bool → Bool → Prop => True) (roleCond Bool Bool) 1 = .dynamical := by
    rw [typeOf_dynamical_iff]
    intro h
    obtain ⟨r', -, h1, h2⟩ := R_not_arena
    exact h2 ((h idSnap r' trivial).1 h1)
  have hC : typeOf (fun _ _ : Bool → Bool → Prop => True) (roleCond Bool Bool) 3 = .dynamical := by
    rw [typeOf_dynamical_iff]
    intro h
    obtain ⟨r', -, h1, h2⟩ := C_not_arena
    exact h2 ((h idSnap r' trivial).1 h1)
  have hF : typeOf (fun _ _ : Bool → Bool → Prop => True) (roleCond Bool Bool) 4 = .dynamical := by
    rw [typeOf_dynamical_iff]
    intro h
    obtain ⟨r', -, h1, h2⟩ := F_not_arena
    exact h2 ((h idSnap r' trivial).1 h1)
  have hO := O_support_any (Ω := Bool) (Λ := Bool) (fun _ _ => True)
  have hA := A_support_finite (Ω := Bool) (Λ := Bool) (fun _ _ => True)
  funext k
  fin_cases k
  · exact hO.trans (by decide)
  · exact hR.trans (by decide)
  · exact hA.trans (by decide)
  · exact hC.trans (by decide)
  · exact hF.trans (by decide)

/-! ## 3. The marks arena, snapshot by snapshot -/

/-- Invariance on the marks-arena class of `r`. -/
def LocalInv (r : Ω → Λ → Prop) (c : (Ω → Λ → Prop) → Prop) : Prop :=
  ∀ r', sameMarks r r' → (c r ↔ c r')

theorem arenaInvariant_iff_local (c : (Ω → Λ → Prop) → Prop) :
    ArenaInvariant sameMarks c ↔ ∀ r : Ω → Λ → Prop, LocalInv r c := Iff.rfl

open Classical in
/-- The typing on the marks-arena class of `r`. -/
noncomputable def localTyping (r : Ω → Λ → Prop) (k : Fin 5) : RoleType :=
  if LocalInv r (roleCond Ω Λ k) then .support else .dynamical

theorem localTyping_support_iff (r : Ω → Λ → Prop) (k : Fin 5) :
    localTyping r k = .support ↔ LocalInv r (roleCond Ω Λ k) := by
  unfold localTyping
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => (by cases e), fun h' => absurd h' h⟩

theorem localTyping_dynamical_iff (r : Ω → Λ → Prop) (k : Fin 5) :
    localTyping r k = .dynamical ↔ ¬ LocalInv r (roleCond Ω Λ k) := by
  unfold localTyping
  split_ifs with h
  · exact ⟨fun e => (by cases e), fun h' => absurd h h'⟩
  · exact ⟨fun _ => h, fun _ => rfl⟩

/-- A typing is collapsed when it has a single class. -/
def Collapsed (t : Fin 5 → RoleType) : Prop := ∀ i j, t i = t j

/-- The typing with support {O, A, C} and dynamical {R, F}. -/
def tSwap : Fin 5 → RoleType := ![.support, .dynamical, .support, .support, .dynamical]

theorem tSwap_sizes :
    (Finset.univ.filter (fun i => tSwap i = .support)).card = 3 ∧
    (Finset.univ.filter (fun i => tSwap i = .dynamical)).card = 2 := by decide

theorem not_collapsed_tRole : ¬ Collapsed tRole := fun h => by
  have := h 0 1
  revert this; decide

theorem not_collapsed_tSwap : ¬ Collapsed tSwap := fun h => by
  have := h 0 1
  revert this; decide

variable (r : Ω → Λ → Prop)

theorem sameMarks_refl : sameMarks r r := fun _ => Iff.rfl

theorem not_localInv_of {c : (Ω → Λ → Prop) → Prop} (r₁ r₂ : Ω → Λ → Prop)
    (h₁ : sameMarks r r₁) (h₂ : sameMarks r r₂) (hc₁ : c r₁) (hc₂ : ¬ c r₂) :
    ¬ LocalInv r c := fun h => hc₂ ((h r₂ h₂).1 ((h r₁ h₁).2 hc₁))

theorem localInv_of_usedMarks {c : (Ω → Λ → Prop) → Prop}
    (hc : ∀ q, usedMarks q = usedMarks r → (c q ↔ c r)) : LocalInv r c := fun r' h =>
  (hc r' ((sameMarks_iff_usedMarks r r').1 h).symm).symm

/-- Possibility `x₀` carries every mark in use. -/
def allOn (x₀ : Ω) : Ω → Λ → Prop := fun x l => x = x₀ ∧ l ∈ usedMarks r

/-- Every possibility carries every mark in use. -/
def everyOn : Ω → Λ → Prop := fun _ l => l ∈ usedMarks r

theorem sameMarks_allOn (x₀ : Ω) : sameMarks r (allOn r x₀) := fun _ =>
  ⟨fun h => ⟨x₀, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩

theorem sameMarks_everyOn : sameMarks r (everyOn r) := fun _ =>
  ⟨fun ⟨x, hx⟩ => ⟨x, x, hx⟩, fun ⟨_, h⟩ => h⟩

theorem allOn_R (x₀ : Ω) : snapR (allOn r x₀) := fun _ _ _ hx hy => hx.1.trans hy.1.symm

theorem allOn_not_C (x₀ : Ω) (l m : Λ) (hl : l ∈ usedMarks r) (hm : m ∈ usedMarks r)
    (hlm : l ≠ m) : ¬ snapC (allOn r x₀) := fun h => hlm (h x₀ l m ⟨rfl, hl⟩ ⟨rfl, hm⟩)

theorem allOn_not_F (x₀ x₁ : Ω) (hne : x₁ ≠ x₀) : ¬ snapF (allOn r x₀) := fun h => by
  obtain ⟨_, hl⟩ := h x₁
  exact hne hl.1

theorem everyOn_F (hM : (usedMarks r).Nonempty) : snapF (everyOn r) := fun _ => hM

theorem everyOn_not_R (a b : Ω) (hab : a ≠ b) (hM : (usedMarks r).Nonempty) :
    ¬ snapR (everyOn r) := fun h => hab (h a b hM.some hM.some_mem hM.some_mem)

/-- R is dynamical at `r` when there are two possibilities and a mark in use. -/
theorem R_local_dyn (hO : snapO Ω) (hM : (usedMarks r).Nonempty) : ¬ LocalInv r snapR := by
  obtain ⟨a, b, hab⟩ := hO
  exact not_localInv_of r _ _ (sameMarks_allOn r a) (sameMarks_everyOn r) (allOn_R r a)
    (everyOn_not_R r a b hab hM)

/-- F is dynamical at `r` when there are two possibilities and a mark in use. -/
theorem F_local_dyn (hO : snapO Ω) (hM : (usedMarks r).Nonempty) : ¬ LocalInv r snapF := by
  obtain ⟨a, b, hab⟩ := hO
  exact not_localInv_of r _ _ (sameMarks_everyOn r) (sameMarks_allOn r a) (everyOn_F r hM)
    (allOn_not_F r a b (Ne.symm hab))

/-- C is dynamical at `r` when `r` satisfies C with two distinct marks in use. -/
theorem C_local_dyn (hC : snapC r) (l m : Λ) (hl : l ∈ usedMarks r) (hm : m ∈ usedMarks r)
    (hlm : l ≠ m) : ¬ LocalInv r snapC := by
  obtain ⟨x₀, -⟩ := id hl
  exact not_localInv_of r _ _ (sameMarks_refl r) (sameMarks_allOn r x₀) hC
    (allOn_not_C r x₀ l m hl hm hlm)

/-- C is support at `r` when at most one mark is in use. -/
theorem C_local_inv_subsingleton (h : (usedMarks r).Subsingleton) : LocalInv r snapC :=
  localInv_of_usedMarks r fun q hq =>
    have key : ∀ p : Ω → Λ → Prop, usedMarks p = usedMarks r → snapC p := fun _ hp x l m hl hm =>
      h (hp ▸ ⟨x, hl⟩ : l ∈ usedMarks r) (hp ▸ ⟨x, hm⟩ : m ∈ usedMarks r)
    iff_of_true (key q hq) (key r rfl)

/-- Without O, R, C and F are functions of the marks in use. -/
theorem R_of_not_O (hO : ¬ snapO Ω) (q : Ω → Λ → Prop) : snapR q := fun x y _ _ _ => by
  by_contra h
  exact hO ⟨x, y, h⟩

theorem C_iff_of_not_O (hO : ¬ snapO Ω) (q : Ω → Λ → Prop) :
    snapC q ↔ (usedMarks q).Subsingleton := by
  constructor
  · rintro h l ⟨x, hx⟩ m ⟨y, hy⟩
    have hxy : x = y := by
      by_contra e
      exact hO ⟨x, y, e⟩
    subst hxy
    exact h x l m hx hy
  · intro h x l m hl hm
    exact h ⟨x, hl⟩ ⟨x, hm⟩

theorem F_iff_of_not_O (hO : ¬ snapO Ω) (q : Ω → Λ → Prop) :
    snapF q ↔ (IsEmpty Ω ∨ (usedMarks q).Nonempty) := by
  constructor
  · intro h
    by_cases hn : Nonempty Ω
    · obtain ⟨x⟩ := hn
      obtain ⟨l, hl⟩ := h x
      exact Or.inr ⟨l, x, hl⟩
    · exact Or.inl (not_nonempty_iff.1 hn)
  · rintro (h | ⟨l, y, hy⟩) x
    · exact isEmptyElim x
    · have hxy : x = y := by
        by_contra e
        exact hO ⟨x, y, e⟩
      exact ⟨l, hxy ▸ hy⟩

/-- With no mark in use, R, C and F are fixed on the class. -/
theorem F_iff_of_empty (q : Ω → Λ → Prop) (hq : usedMarks q = ∅) : snapF q ↔ IsEmpty Ω := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    obtain ⟨l, hl⟩ := h x
    have : l ∈ usedMarks q := ⟨x, hl⟩
    rw [hq] at this
    exact this
  · intro h x
    exact isEmptyElim x

theorem R_of_empty (q : Ω → Λ → Prop) (hq : usedMarks q = ∅) : snapR q := fun x _ l hx _ => by
  have : l ∈ usedMarks q := ⟨x, hx⟩
  rw [hq] at this
  exact this.elim

theorem C_of_empty (q : Ω → Λ → Prop) (hq : usedMarks q = ∅) : snapC q := fun x l _ hl _ => by
  have : l ∈ usedMarks q := ⟨x, hl⟩
  rw [hq] at this
  exact this.elim

theorem localTyping_O : localTyping r 0 = .support :=
  (localTyping_support_iff r 0).2 fun _ _ => Iff.rfl

theorem localTyping_A : localTyping r 2 = .support :=
  (localTyping_support_iff r 2).2 fun r' h => A_arena r r' h

/-- All five roles are support at `r` when O fails or no mark is in use. -/
theorem all_support_of (h : ¬ (snapO Ω ∧ (usedMarks r).Nonempty)) (k : Fin 5) :
    localTyping r k = .support := by
  rw [localTyping_support_iff]
  by_cases hO : snapO Ω
  · have hM : usedMarks r = ∅ := Set.not_nonempty_iff_eq_empty.1 fun hM => h ⟨hO, hM⟩
    refine localInv_of_usedMarks r fun q hq => ?_
    have hq' : usedMarks q = ∅ := hq.trans hM
    fin_cases k
    · exact Iff.rfl
    · exact iff_of_true (R_of_empty q hq') (R_of_empty r hM)
    · exact A_arena q r ((sameMarks_iff_usedMarks q r).2 hq)
    · exact iff_of_true (C_of_empty q hq') (C_of_empty r hM)
    · exact (F_iff_of_empty q hq').trans (F_iff_of_empty r hM).symm
  · refine localInv_of_usedMarks r fun q hq => ?_
    fin_cases k
    · exact Iff.rfl
    · exact iff_of_true (R_of_not_O hO q) (R_of_not_O hO r)
    · exact A_arena q r ((sameMarks_iff_usedMarks q r).2 hq)
    · exact (C_iff_of_not_O hO q).trans (hq ▸ (C_iff_of_not_O hO r).symm)
    · exact (F_iff_of_not_O hO q).trans (hq ▸ (F_iff_of_not_O hO r).symm)

/-- **Local collapse.** The typing at `r` is a single class exactly when O fails or no mark is
in use. -/
theorem local_collapse_iff :
    Collapsed (localTyping r) ↔ ¬ (snapO Ω ∧ (usedMarks r).Nonempty) := by
  constructor
  · rintro hc ⟨hO, hM⟩
    have h1 := (localTyping_dynamical_iff r 1).2 (R_local_dyn r hO hM)
    have := hc 0 1
    rw [localTyping_O, h1] at this
    cases this
  · intro h i j
    rw [all_support_of r h i, all_support_of r h j]

/-- A collapse never occurs at a snapshot satisfying O and F. -/
theorem world_no_collapse (hO : snapO Ω) (hF : snapF r) : ¬ Collapsed (localTyping r) := by
  rw [local_collapse_iff, not_not]
  obtain ⟨a, -, -⟩ := id hO
  obtain ⟨l, hl⟩ := hF a
  exact ⟨hO, l, a, hl⟩

theorem collapse_no_world (h : Collapsed (localTyping r)) : ¬ (snapO Ω ∧ snapF r) :=
  fun ⟨hO, hF⟩ => world_no_collapse r hO hF h

/-- With O, C and two marks in use, the typing at `r` is exactly the L4 typing. -/
theorem local_standard (hO : snapO Ω) (hC : snapC r) (l m : Λ) (hl : l ∈ usedMarks r)
    (hm : m ∈ usedMarks r) (hlm : l ≠ m) : localTyping r = tRole := by
  have h1 := (localTyping_dynamical_iff r 1).2 (R_local_dyn r hO ⟨l, hl⟩)
  have h3 := (localTyping_dynamical_iff r 3).2 (C_local_dyn r hC l m hl hm hlm)
  have h4 := (localTyping_dynamical_iff r 4).2 (F_local_dyn r hO ⟨l, hl⟩)
  have h0 := localTyping_O r
  have h2 := localTyping_A r
  funext k
  fin_cases k
  · exact h0.trans (by decide)
  · exact h1.trans (by decide)
  · exact h2.trans (by decide)
  · exact h3.trans (by decide)
  · exact h4.trans (by decide)

/-- Every snapshot satisfying O, R, C and F carries exactly the L4 typing. -/
theorem world_standard (hO : snapO Ω) (hR : snapR r) (hC : snapC r) (hF : snapF r) :
    localTyping r = tRole := by
  obtain ⟨a, b, hab⟩ := hO
  obtain ⟨la, ha⟩ := hF a
  obtain ⟨lb, hb⟩ := hF b
  refine local_standard r ⟨a, b, hab⟩ hC la lb ⟨a, ha⟩ ⟨b, hb⟩ fun e => hab ?_
  exact hR a b la ha (e ▸ hb)

/-- With O and exactly one mark in use the typing is `tSwap`: support {O, A, C}, dynamical
{R, F}. -/
theorem local_one_mark (hO : snapO Ω) (hM : (usedMarks r).Nonempty)
    (hs : (usedMarks r).Subsingleton) : localTyping r = tSwap := by
  have h1 := (localTyping_dynamical_iff r 1).2 (R_local_dyn r hO hM)
  have h3 := (localTyping_support_iff r 3).2 (C_local_inv_subsingleton r hs)
  have h4 := (localTyping_dynamical_iff r 4).2 (F_local_dyn r hO hM)
  have h0 := localTyping_O r
  have h2 := localTyping_A r
  funext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-! ## 4. The marks arena on a frame -/

/-- The typing of `ArenaTyping` on the frame (Ω, Λ). -/
noncomputable def marksTyping (Ω Λ : Type) : Fin 5 → RoleType :=
  typeOf (sameMarks : (Ω → Λ → Prop) → (Ω → Λ → Prop) → Prop) (roleCond Ω Λ)

theorem marksTyping_support_iff (k : Fin 5) :
    marksTyping Ω Λ k = .support ↔ ∀ r : Ω → Λ → Prop, localTyping r k = .support := by
  rw [marksTyping, typeOf_support_iff, arenaInvariant_iff_local]
  exact forall_congr' fun r => (localTyping_support_iff r k).symm

theorem marksTyping_O : marksTyping Ω Λ 0 = .support := O_support_any _

theorem marksTyping_A : marksTyping Ω Λ 2 = .support :=
  (marksTyping_support_iff 2).2 fun r => localTyping_A r

theorem marksTyping_dyn_of (r : Ω → Λ → Prop) (k : Fin 5) (h : localTyping r k = .dynamical) :
    marksTyping Ω Λ k = .dynamical := by
  cases hk : marksTyping Ω Λ k
  · rw [(marksTyping_support_iff k).1 hk r] at h
    cases h
  · rfl

/-- If some snapshot carries the L4 typing, so does the frame. -/
theorem marksTyping_eq_of (r : Ω → Λ → Prop) (h : localTyping r = tRole) :
    marksTyping Ω Λ = tRole := by
  have hd : ∀ k, tRole k = .dynamical → marksTyping Ω Λ k = .dynamical := fun k hk =>
    marksTyping_dyn_of r k (by rw [h]; exact hk)
  funext k
  fin_cases k
  · exact marksTyping_O.trans (by decide)
  · exact (hd 1 (by decide)).trans (by decide)
  · exact marksTyping_A.trans (by decide)
  · exact (hd 3 (by decide)).trans (by decide)
  · exact (hd 4 (by decide)).trans (by decide)

/-- **Frame collapse.** The frame typing is a single class exactly when O fails or there are no
marks. -/
theorem global_collapse_iff : Collapsed (marksTyping Ω Λ) ↔ ¬ (snapO Ω ∧ Nonempty Λ) := by
  constructor
  · rintro hc ⟨hO, ⟨l⟩⟩
    obtain ⟨a, b, hab⟩ := hO
    have hM : (usedMarks (fun (_ : Ω) (l' : Λ) => l' = l)).Nonempty := ⟨l, a, rfl⟩
    have h1 := marksTyping_dyn_of _ 1
      ((localTyping_dynamical_iff _ 1).2 (R_local_dyn _ ⟨a, b, hab⟩ hM))
    have := hc 0 1
    rw [marksTyping_O, h1] at this
    cases this
  · intro h
    have hs : ∀ k, marksTyping Ω Λ k = .support := fun k =>
      (marksTyping_support_iff k).2 fun r => all_support_of r
        (fun ⟨hO, l, _⟩ => h ⟨hO, ⟨l⟩⟩) k
    intro i j
    rw [hs i, hs j]

/-- On a frame with two possibilities and two marks the typing is the L4 typing. -/
theorem global_standard (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m) : marksTyping Ω Λ = tRole := by
  obtain ⟨a, b, hab⟩ := hO
  let r : Ω → Λ → Prop := fun x n => (x = a ∧ n = l) ∨ (x = b ∧ n = m)
  have hC : snapC r := by
    rintro x n n' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · rfl
    · exact absurd h1 hab
    · exact absurd h1 (Ne.symm hab)
    · rfl
  exact marksTyping_eq_of r (local_standard r ⟨a, b, hab⟩ hC l m ⟨a, Or.inl ⟨rfl, rfl⟩⟩
    ⟨b, Or.inr ⟨rfl, rfl⟩⟩ hlm)

end Frame

/-! ## 5. Witnesses on small frames -/

/-- The point: one possibility. Every role is support. -/
theorem point_collapse : Collapsed (marksTyping Unit Bool) :=
  global_collapse_iff.2 fun ⟨⟨a, b, h⟩, _⟩ => h (Subsingleton.elim a b)

/-- No marks at all: every role is support. -/
theorem no_marks_collapse : Collapsed (marksTyping Bool Empty) :=
  global_collapse_iff.2 fun ⟨_, ⟨l⟩⟩ => l.elim

/-- Two possibilities, two marks: the L4 typing. -/
theorem bool_standard : marksTyping Bool Bool = tRole :=
  global_standard ⟨false, true, by decide⟩ false true (by decide)

/-- Three possibilities, three marks: the L4 typing. -/
theorem fin3_standard : marksTyping (Fin 3) (Fin 3) = tRole :=
  global_standard ⟨0, 1, by decide⟩ 0 1 (by decide)

/-- Two possibilities, one mark in use: `tSwap`. -/
theorem oneMark_swap : localTyping (fun (_ : Bool) (_ : Unit) => True) = tSwap :=
  local_one_mark _ ⟨false, true, by decide⟩ ⟨(), false, trivial⟩
    fun _ _ _ _ => Subsingleton.elim _ _

/-! ## 6. Re-presentations of `FramePremise` -/

section Realise

variable {Ω Λ : Type} (r : Ω → Λ → Prop) (S : Set Ω) (T : Set Λ)

/-- A realising re-presentation changes no condition: invariance under re-presentation alone
would type every role as support; the typing is carried by the arena, not by the
re-presentations. -/
theorem realises_moves_nothing (h : Realises r S T) (k : Fin 5) :
    roleCond Ω Λ k r ↔ roleCond S T k (res r S T) := by
  obtain ⟨-, -, hO, hR, hA, hC, hF⟩ := h
  fin_cases k
  · exact hO
  · exact hR
  · exact hA
  · exact hC
  · exact hF

/-- A world keeps the L4 typing on every realising re-presentation. -/
theorem realises_typing (h : Realises r S T) (hO : snapO Ω) (hR : snapR r) (hC : snapC r)
    (hF : snapF r) : localTyping r = tRole ∧ localTyping (res r S T) = tRole := by
  obtain ⟨-, -, hO', hR', -, hC', hF'⟩ := h
  exact ⟨world_standard r hO hR hC hF,
    world_standard _ (hO'.1 hO) (hR'.1 hR) (hC'.1 hC) (hF'.1 hF)⟩

end Realise

/-! ## 7. Scale -/

section Scale

open ToE.ScaleSpaces

variable {X L : Type} (D : ScaleData X L)

/-- The snapshot of scale data at scale `t`. -/
def scaleSnap (t : ℕ) : X → L → Prop := fun x l => l = D.m t x

theorem scaleSnap_C (t : ℕ) : snapC (scaleSnap D t) := fun _ _ _ hl hm => hl.trans hm.symm

theorem scaleSnap_F (t : ℕ) : snapF (scaleSnap D t) := fun x => ⟨D.m t x, rfl⟩

/-- Once two points are told apart at a scale they stay apart at every finer scale. -/
theorem split_persists (x y : X) (t : ℕ) (h : D.m t x ≠ D.m t y) :
    ∀ s, t ≤ s → D.m s x ≠ D.m s y := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact h
  | succ s _ ih =>
    intro e
    apply ih
    rw [D.refine s x, D.refine s y, e]

/-- No scale erases the typing: with O, R and F are dynamical at every scale. -/
theorem scale_never_collapses (hO : snapO X) (t : ℕ) :
    ¬ Collapsed (localTyping (scaleSnap D t)) ∧
    localTyping (scaleSnap D t) 1 = .dynamical ∧ localTyping (scaleSnap D t) 4 = .dynamical := by
  obtain ⟨a, b, hab⟩ := hO
  have hM : (usedMarks (scaleSnap D t)).Nonempty := ⟨D.m t a, a, rfl⟩
  exact ⟨world_no_collapse _ ⟨a, b, hab⟩ (scaleSnap_F D t),
    (localTyping_dynamical_iff _ 1).2 (R_local_dyn _ ⟨a, b, hab⟩ hM),
    (localTyping_dynamical_iff _ 4).2 (F_local_dyn _ ⟨a, b, hab⟩ hM)⟩

/-- The fine limit: from some scale on, the typing is exactly the L4 typing. -/
theorem scale_fine_standard (hO : snapO X) :
    ∃ t₀, ∀ t, t₀ ≤ t → localTyping (scaleSnap D t) = tRole := by
  obtain ⟨a, b, hab⟩ := hO
  have : ∃ t, D.m t a ≠ D.m t b := by
    by_contra h
    exact hab (D.sep a b fun t => by_contra fun e => h ⟨t, e⟩)
  obtain ⟨t₀, ht₀⟩ := this
  refine ⟨t₀, fun t ht => ?_⟩
  exact local_standard _ ⟨a, b, hab⟩ (scaleSnap_C D t) _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    (split_persists D a b t₀ ht₀ t ht)

/-- The frame typing does not depend on the scale and is the L4 typing. -/
theorem scale_global_standard (D : ScaleData X L) (hO : snapO X) : marksTyping X L = tRole := by
  obtain ⟨t₀, h⟩ := scale_fine_standard D hO
  exact marksTyping_eq_of _ (h t₀ le_rfl)

/-- At a coarse scale where all points share one mark, the typing is `tSwap`. -/
theorem scale_coarse_one_mark (hO : snapO X) (t : ℕ) (h : ∀ x y, D.m t x = D.m t y) :
    localTyping (scaleSnap D t) = tSwap := by
  obtain ⟨a, b, hab⟩ := hO
  refine local_one_mark _ ⟨a, b, hab⟩ ⟨D.m t a, a, rfl⟩ ?_
  rintro l ⟨x, rfl⟩ m ⟨y, rfl⟩
  exact h x y

/-- Scale data on Bool with one mark at scale 0 and two from scale 1 on. -/
def coarseData : ScaleData Bool ℕ where
  m t x := if t = 0 then 0 else if x then 1 else 0
  fin _ := Set.finite_range _
  r t n := if t = 0 then 0 else n
  refine t x := by cases t <;> simp
  sep x y h := by
    have h1 := h 1
    clear h
    cases x <;> cases y <;> simp at h1 ⊢

/-- The typing changes with scale, between two 3 + 2 typings: `tSwap` at scale 0, the L4
typing from scale 1 on. -/
theorem coarse_witness :
    localTyping (scaleSnap coarseData 0) = tSwap ∧
    ∀ t, 1 ≤ t → localTyping (scaleSnap coarseData t) = tRole := by
  refine ⟨scale_coarse_one_mark _ ⟨false, true, by decide⟩ 0 fun _ _ => rfl, fun t ht => ?_⟩
  refine local_standard _ ⟨false, true, by decide⟩ (scaleSnap_C _ t) _ _ ⟨false, rfl⟩
    ⟨true, rfl⟩ ?_
  have : t ≠ 0 := by omega
  simp [coarseData, this]

end Scale

/-! ## 8. Consequences for the carrier -/

section Carrier

theorem collapsed_const (t : Fin 5 → RoleType) (h : Collapsed t) : t = fun _ => t 0 :=
  funext fun i => h i 0

/-- **Collapsed typing.** Every skew-Hermitian generator is admissible, no nonzero traceless
charge is conserved, and every matrix, in particular every element of SU(5), is
type-preserving. -/
theorem collapsed_symmetry (t : Fin 5 → RoleType) (h : Collapsed t) :
    (∀ τ : Matrix (Fin 5) (Fin 5) ℂ, Admissible t τ ↔ τᴴ = -τ) ∧
    (∀ X : Matrix (Fin 5) (Fin 5) ℂ, Conserved t X → X.trace = 0 → X = 0) ∧
    (∀ U ∈ specialUnitaryGroup (Fin 5) ℂ, PresType t U) := by
  have hp : ∀ M : Matrix (Fin 5) (Fin 5) ℂ, PresType t M := fun _ i j hij =>
    absurd (h i j) hij
  refine ⟨fun τ => ⟨fun hτ => hτ.1, fun hτ => ⟨hτ, hp τ⟩⟩, fun X hX htr => ?_,
    fun U _ => hp U⟩
  obtain ⟨c, rfl⟩ := (conserved_iff t X).1 hX
  rw [collapsed_const t h] at htr ⊢
  rw [trace_diagonal, Fin.sum_univ_five] at htr
  have h0 : c (t 0) = 0 := by linear_combination (1/5 : ℂ) * htr
  ext a b
  simp [diagonal_apply, h0]

/-- Wherever the typing is the L4 typing, the traceless conserved charges are exactly the
multiples of hypercharge. -/
theorem standard_charge {Ω Λ : Type} (r : Ω → Λ → Prop) (h : localTyping r = tRole)
    (X : Matrix (Fin 5) (Fin 5) ℂ) :
    (Conserved (localTyping r) X ∧ X.trace = 0) ↔ ∃ s : ℂ, X = s • diagonal yRole := by
  rw [h]
  exact role_conserved_traceless_iff X

/-- Under the L4 typing some skew-Hermitian generator (mixing O and R) is not admissible. -/
theorem standard_not_all_admissible :
    ∃ τ : Matrix (Fin 5) (Fin 5) ℂ, τᴴ = -τ ∧ ¬ Admissible tRole τ := by
  refine ⟨single 0 1 1 - single 1 0 1, ?_, fun h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  · have := h.2 0 1 (by decide)
    simp at this

end Carrier

/-! ## 9. Verdict -/

/-- **L14: no regime with a world erases the typing.** The typing collapses to one class exactly
on frames without O or without marks (and, snapshot by snapshot, exactly where O fails or no
mark is in use), which host no registration satisfying O and F; no arena relation makes every
role dynamical; every world, on every realising re-presentation, carries the L4 typing; at every
scale of every scale datum with O the typing has two classes and is the L4 typing at every fine
scale; and under a collapsed typing all of SU(5) is type-preserving, while under the L4 typing
it is not. -/
theorem L14_verdict :
    (∀ {Ω Λ : Type}, Collapsed (marksTyping Ω Λ) ↔ ¬ (snapO Ω ∧ Nonempty Λ)) ∧
    (∀ {Ω Λ : Type} (r : Ω → Λ → Prop),
      Collapsed (localTyping r) ↔ ¬ (snapO Ω ∧ (usedMarks r).Nonempty)) ∧
    (∀ {Ω Λ : Type} (r : Ω → Λ → Prop), snapO Ω → snapF r → ¬ Collapsed (localTyping r)) ∧
    (∀ {Ω Λ : Type} (E : (Ω → Λ → Prop) → (Ω → Λ → Prop) → Prop),
      ¬ ∀ k, typeOf E (roleCond Ω Λ) k = .dynamical) ∧
    (∀ {Ω Λ : Type} (r : Ω → Λ → Prop) (S : Set Ω) (T : Set Λ), Realises r S T →
      snapO Ω → snapR r → snapC r → snapF r →
      localTyping r = tRole ∧ localTyping (res r S T) = tRole) ∧
    (∀ {X L : Type} (D : ToE.ScaleSpaces.ScaleData X L), snapO X →
      (∀ t, ¬ Collapsed (localTyping (scaleSnap D t))) ∧
      ∃ t₀, ∀ t, t₀ ≤ t → localTyping (scaleSnap D t) = tRole) ∧
    (∀ t : Fin 5 → RoleType, Collapsed t → ∀ U ∈ specialUnitaryGroup (Fin 5) ℂ, PresType t U) ∧
    ¬ Collapsed tRole ∧ ¬ Collapsed tSwap :=
  ⟨global_collapse_iff, local_collapse_iff, world_no_collapse, no_arena_all_dynamical,
    fun r S T h hO hR hC hF => realises_typing r S T h hO hR hC hF,
    fun D hO => ⟨fun t => (scale_never_collapses D hO t).1, scale_fine_standard D hO⟩,
    fun t h => (collapsed_symmetry t h).2.2, not_collapsed_tRole, not_collapsed_tSwap⟩

end ToE.TypingErasure
