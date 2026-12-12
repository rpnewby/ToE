import Mathlib
import RoleTyping
import NullSeparation
import ReentryDerived
import NewLaws

/-!
# Which arena types the snapshot roles?

Law L4 splits the five snapshot roles by an arena criterion. With the marks-in-use arena
(`sameMarks`) the split is support {O, A}, dynamical {R, C, F} (3 + 2); with the symmetric arena
(`sameArena`: marks in use and possibilities in use) F joins the support (1 + 3 + 2). This file
tests which arena follows from `NullSeparation` (F is separation from NULL) and
`ReentryDerived` (unused marks are invisible).

What is proved, at the level of a snapshot `r : Ω → Λ → Prop`:

* `F_is_null_separation`, `sep_nullExt_iff`: F says exactly that every possibility is separated
  from NULL (the unregistered reference point); separation over the world plus NULL is
  separation together with F. `withNull_snapshot` ties this to `NullSeparation.withNull`.
* `sameArena_iff_marks_and_null_pattern`: the symmetric arena is the marks arena plus the
  NULL-separation pattern of the possibilities. So the symmetric arena freezes part of a
  separation pattern, and `F_arena_symmetric` is that freezing.
* `sameMarks_iff_transpose_null_pattern`, `R_iff_C_transpose`: but by duality the marks arena
  is also a NULL-separation pattern, that of the marks (a mark is in use exactly when its column
  differs from the empty column). Freezing "some NULL pattern" does not tell the two apart, and
  neither does adding NULL to both worlds (`null_test_does_not_discriminate`). Nor does "a
  registration can fail it": A can fail (`A_can_fail`) yet is frozen by the marks arena.
* The asymmetry that does tell them apart is visibility:
  - `restrictMarks_R/C/F/A`: deleting unused marks leaves R, C, F, A (and trivially O) unchanged,
    and the result has every mark in use (`restrictMarks_coF`). The mark-side NULL pattern is
    invisible to every condition (the snapshot form of `ReentryDerived`).
  - `restrictPoss_R/C/A`, `restrictPoss_F`, `restrictPoss_visible`: deleting unregistered
    possibilities leaves R, C, A unchanged but makes F true, so it is visible exactly to F
    whenever F fails. The possibility-side NULL pattern is what F reads:
    `F_iff_usedPoss_univ`.
  - `A_iff_usedMarks_finite`: A is a property of the reduced frame (finitely many marks in use).
* `visibility_asymmetry` collects these; `typing_under_frame_premise` states the result.

Verdict. Neither arena is forced by the readout criteria alone: each arena freezes a
NULL-separation pattern, one per side, and the two are exchanged by transposition. The 3 + 2
typing (`sameMarks`) is forced under one further premise, the frame premise: the arena may
freeze only frame data, that is, data whose deletion no condition can see. Under that premise
the marks in use qualify (their complement is invisible) and the possibilities in use do not
(their complement is exactly what F sees), so the arena is `sameMarks` and the typing is
support {O, A}, dynamical {R, C, F}. The frame premise itself is not derived here; it is the
remaining premise of L4, now stated as a single explicit principle.
-/

namespace ToE.ArenaTyping

open ToE.SixConditions

variable {Ω Λ : Type}

/-- The snapshot with NULL added: a possibility that carries no mark. -/
def nullExt (r : Ω → Λ → Prop) : Option Ω → Λ → Prop
  | none, _ => False
  | some x, l => r x l

/-- Separation of a snapshot: distinct possibilities leave distinct records. -/
def snapSep (r : Ω → Λ → Prop) : Prop := ∀ x y, (∀ l, r x l ↔ r y l) → x = y

/-- `x` is separated from NULL: its record differs from NULL's record. -/
def sepNull (r : Ω → Λ → Prop) (x : Ω) : Prop :=
  ¬ ∀ l, (nullExt r (some x) l ↔ nullExt r none l)

theorem sepNull_iff (r : Ω → Λ → Prop) (x : Ω) : sepNull r x ↔ ∃ l, r x l := by
  simp [sepNull, nullExt]

/-- F is separation of every possibility from NULL. -/
theorem F_is_null_separation (r : Ω → Λ → Prop) : snapF r ↔ ∀ x, sepNull r x :=
  ⟨fun h x => (sepNull_iff r x).2 (h x), fun h x => (sepNull_iff r x).1 (h x)⟩

/-- Separation over the world plus NULL is separation together with F. -/
theorem sep_nullExt_iff (r : Ω → Λ → Prop) : snapSep (nullExt r) ↔ snapSep r ∧ snapF r := by
  constructor
  · intro h
    refine ⟨fun x y hxy => Option.some_injective _ (h (some x) (some y) hxy), fun x => ?_⟩
    by_contra hx
    exact Option.some_ne_none _
      (h (some x) none (fun l => ⟨fun hl => hx ⟨l, hl⟩, fun hl => False.elim hl⟩))
  · rintro ⟨hS, hF⟩ x y h
    rcases x with _ | x <;> rcases y with _ | y
    · rfl
    · obtain ⟨l, hl⟩ := hF y
      exact False.elim ((h l).2 hl)
    · obtain ⟨l, hl⟩ := hF x
      exact False.elim ((h l).1 hl)
    · exact congrArg some (hS x y h)

/-- `nullExt` is the snapshot of `NullSeparation.withNull`. -/
theorem withNull_snapshot (s : System) (t : Nat) (o : Option s.Ω) (l : s.Λ) :
    (ToE.NullSeparation.withNull s).reg o l t ↔ nullExt (fun x l => s.reg x l t) o l := by
  cases o <;> exact Iff.rfl

/-- Marks in use and possibilities in use. -/
def usedMarks (r : Ω → Λ → Prop) : Set Λ := {l | ∃ x, r x l}
def usedPoss (r : Ω → Λ → Prop) : Set Ω := {x | ∃ l, r x l}

theorem sameMarks_iff_usedMarks (r r' : Ω → Λ → Prop) :
    sameMarks r r' ↔ usedMarks r = usedMarks r' := by
  rw [Set.ext_iff]
  exact Iff.rfl

/-- The symmetric arena is the marks arena plus the NULL-separation pattern of the
possibilities. -/
theorem sameArena_iff_marks_and_null_pattern (r r' : Ω → Λ → Prop) :
    sameArena r r' ↔ sameMarks r r' ∧ ∀ x, (sepNull r x ↔ sepNull r' x) := by
  simp only [sameArena, sepNull_iff]

/-- The transpose snapshot: marks as rows, possibilities as columns. -/
def tr (r : Ω → Λ → Prop) : Λ → Ω → Prop := fun l x => r x l

/-- Dually, the marks arena is the NULL-separation pattern of the marks. -/
theorem sameMarks_iff_transpose_null_pattern (r r' : Ω → Λ → Prop) :
    sameMarks r r' ↔ ∀ l, (sepNull (tr r) l ↔ sepNull (tr r') l) := by
  simp only [sameMarks, sepNull_iff, tr]

/-- Transposition exchanges R and C. -/
theorem R_iff_C_transpose (r : Ω → Λ → Prop) : snapR r ↔ snapC (tr r) :=
  ⟨fun h l x y hx hy => h x y l hx hy, fun h x y l hx hy => h l x y hx hy⟩

/-- Adding NULL to both worlds changes neither arena relation. -/
theorem null_test_does_not_discriminate (r r' : Ω → Λ → Prop) :
    (sameMarks (nullExt r) (nullExt r') ↔ sameMarks r r') ∧
    (sameArena (nullExt r) (nullExt r') ↔ sameArena r r') := by
  have hm : ∀ q : Ω → Λ → Prop, ∀ l, (∃ o, nullExt q o l) ↔ ∃ x, q x l := by
    intro q l
    constructor
    · rintro ⟨_ | x, hx⟩
      · exact False.elim hx
      · exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨some x, hx⟩
  have hM : sameMarks (nullExt r) (nullExt r') ↔ sameMarks r r' := by
    simp only [sameMarks, hm]
  refine ⟨hM, ?_⟩
  unfold sameArena
  rw [hM]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun x => h2 (some x)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun o => ?_⟩
    rcases o with _ | x
    · exact ⟨fun ⟨_, h⟩ => False.elim h, fun ⟨_, h⟩ => False.elim h⟩
    · exact h2 x

/-- A registration can fail A, yet A is frozen by the marks arena (`A_arena`): "can fail" does
not by itself make a condition dynamical. -/
theorem A_can_fail : ∃ r : ℕ → ℕ → Prop, ¬ snapA r := by
  refine ⟨fun x l => l = x, ?_⟩
  rintro ⟨L, hL⟩
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset L.toFinset
  exact hn (List.mem_toFinset.2 (hL n n rfl))

/-! ## Deleting unused marks is invisible -/

/-- The snapshot restricted to the marks in use. -/
def restrictMarks (r : Ω → Λ → Prop) : Ω → usedMarks r → Prop := fun x l => r x l.1

variable (r : Ω → Λ → Prop)

theorem restrictMarks_R : snapR (restrictMarks r) ↔ snapR r := by
  constructor
  · intro h x y l hx hy
    exact h x y ⟨l, x, hx⟩ hx hy
  · intro h x y l hx hy
    exact h x y l.1 hx hy

theorem restrictMarks_C : snapC (restrictMarks r) ↔ snapC r := by
  constructor
  · intro h x l m hl hm
    exact congrArg Subtype.val (h x ⟨l, x, hl⟩ ⟨m, x, hm⟩ hl hm)
  · intro h x l m hl hm
    exact Subtype.ext (h x l.1 m.1 hl hm)

theorem restrictMarks_F : snapF (restrictMarks r) ↔ snapF r := by
  constructor
  · intro h x
    obtain ⟨l, hl⟩ := h x
    exact ⟨l.1, hl⟩
  · intro h x
    obtain ⟨l, hl⟩ := h x
    exact ⟨⟨l, x, hl⟩, hl⟩

theorem restrictMarks_A : snapA (restrictMarks r) ↔ snapA r := by
  classical
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L.map Subtype.val, fun x l hl => List.mem_map.2 ⟨⟨l, x, hl⟩, hL x _ hl, rfl⟩⟩
  · rintro ⟨L, hL⟩
    refine ⟨L.filterMap (fun l => if h : l ∈ usedMarks r then some ⟨l, h⟩ else none),
      fun x l hl => List.mem_filterMap.2 ⟨l.1, hL x l.1 hl, by simp [l.2]⟩⟩

/-- After deleting unused marks, every mark is in use: the transposed F holds. -/
theorem restrictMarks_coF : snapF (tr (restrictMarks r)) := by
  rintro ⟨l, x, hx⟩
  exact ⟨x, hx⟩

/-! ## Deleting unregistered possibilities is visible to F, and only to F -/

/-- The snapshot restricted to the possibilities in use. -/
def restrictPoss : usedPoss r → Λ → Prop := fun x l => r x.1 l

theorem restrictPoss_R : snapR (restrictPoss r) ↔ snapR r := by
  constructor
  · intro h x y l hx hy
    exact congrArg Subtype.val (h ⟨x, l, hx⟩ ⟨y, l, hy⟩ l hx hy)
  · intro h x y l hx hy
    exact Subtype.ext (h x.1 y.1 l hx hy)

theorem restrictPoss_C : snapC (restrictPoss r) ↔ snapC r := by
  constructor
  · intro h x l m hl hm
    exact h ⟨x, l, hl⟩ l m hl hm
  · intro h x l m hl hm
    exact h x.1 l m hl hm

theorem restrictPoss_A : snapA (restrictPoss r) ↔ snapA r := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, fun x l hl => hL ⟨x, l, hl⟩ l hl⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, fun x l hl => hL x.1 l hl⟩

theorem restrictPoss_F : snapF (restrictPoss r) := fun x => x.2

/-- Deleting unregistered possibilities preserves F exactly when F already holds. -/
theorem restrictPoss_F_invisible_iff : (snapF (restrictPoss r) ↔ snapF r) ↔ snapF r :=
  ⟨fun h => h.1 (restrictPoss_F r), fun h => ⟨fun _ => h, fun _ => restrictPoss_F r⟩⟩

theorem restrictPoss_visible :
    ∃ r : Bool → Bool → Prop, ¬ snapF r ∧ snapF (restrictPoss r) := by
  refine ⟨fun x _ => x = false, fun h => ?_, restrictPoss_F _⟩
  obtain ⟨l, hl⟩ := h true
  exact Bool.true_eq_false_eq_False hl

/-- F reads exactly the possibilities in use. -/
theorem F_iff_usedPoss_univ : snapF r ↔ usedPoss r = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  exact Iff.rfl

/-- A is a property of the reduced frame: finitely many marks in use. -/
theorem A_iff_usedMarks_finite : snapA r ↔ (usedMarks r).Finite := by
  constructor
  · rintro ⟨L, hL⟩
    exact L.finite_toSet.subset (fun l ⟨x, hx⟩ => hL x l hx)
  · intro hfin
    exact ⟨hfin.toFinset.toList,
      fun x l hl => Finset.mem_toList.2 ((Set.Finite.mem_toFinset hfin).2 ⟨x, hl⟩)⟩

/-- The visibility asymmetry. Deleting what the marks arena leaves out (unused marks) is
invisible to R, C, F, A; deleting what the symmetric arena adds (unregistered possibilities) is
invisible to R, C, A but not to F, whenever F fails. -/
theorem visibility_asymmetry :
    (∀ {Ω Λ : Type} (r : Ω → Λ → Prop),
      (snapR (restrictMarks r) ↔ snapR r) ∧ (snapC (restrictMarks r) ↔ snapC r) ∧
      (snapF (restrictMarks r) ↔ snapF r) ∧ (snapA (restrictMarks r) ↔ snapA r)) ∧
    (∀ {Ω Λ : Type} (r : Ω → Λ → Prop),
      (snapR (restrictPoss r) ↔ snapR r) ∧ (snapC (restrictPoss r) ↔ snapC r) ∧
      (snapA (restrictPoss r) ↔ snapA r) ∧ ((snapF (restrictPoss r) ↔ snapF r) ↔ snapF r)) ∧
    (∃ r : Bool → Bool → Prop, ¬ snapF r ∧ snapF (restrictPoss r)) :=
  ⟨fun r => ⟨restrictMarks_R r, restrictMarks_C r, restrictMarks_F r, restrictMarks_A r⟩,
    fun r => ⟨restrictPoss_R r, restrictPoss_C r, restrictPoss_A r,
      restrictPoss_F_invisible_iff r⟩,
    restrictPoss_visible⟩

/-- The typing under the frame premise. The symmetric arena is the marks arena plus the
possibility-side NULL pattern, which is F's content and whose deletion F sees; the marks arena's
complement is invisible. An arena that freezes only frame data is therefore the marks arena, and
the L4 typing is support {O, A}, dynamical {R, C, F}. -/
theorem typing_under_frame_premise :
    (∀ {Ω Λ : Type} (r r' : Ω → Λ → Prop),
      sameArena r r' ↔ sameMarks r r' ∧ ∀ x, (sepNull r x ↔ sepNull r' x)) ∧
    (∀ {Ω Λ : Type} (r : Ω → Λ → Prop), snapF r ↔ ∀ x, sepNull r x) ∧
    (∃ r : Bool → Bool → Prop, ¬ snapF r ∧ snapF (restrictPoss r)) ∧
    (∀ {Ω Λ : Type} (r : Ω → Λ → Prop),
      (snapR (restrictMarks r) ↔ snapR r) ∧ (snapC (restrictMarks r) ↔ snapC r) ∧
      (snapF (restrictMarks r) ↔ snapF r) ∧ (snapA (restrictMarks r) ↔ snapA r)) ∧
    ToE.NewLaws.supportRoles.card = 2 ∧ ToE.NewLaws.dynamicalRoles.card = 3 ∧
    (∀ {Ω Λ : Type} (r r' : Ω → Λ → Prop), sameMarks r r' → (snapA r ↔ snapA r')) ∧
    (∃ r' : Bool → Bool → Prop, sameMarks idSnap r' ∧ snapF idSnap ∧ ¬ snapF r') :=
  ⟨sameArena_iff_marks_and_null_pattern, F_is_null_separation, restrictPoss_visible,
    visibility_asymmetry.1, by decide, by decide, fun r r' h => A_arena r r' h, F_not_arena⟩

end ToE.ArenaTyping
