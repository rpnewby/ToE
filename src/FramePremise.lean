import Mathlib
import ArenaTyping

/-!
# Can the frame premise of L4 be derived?

`ArenaTyping` showed that the 3 + 2 typing of the snapshot roles (support {O, A}, dynamical
{R, C, F}) follows from the marks arena `sameMarks`, and the 1 + 3 + 2 typing from the symmetric
arena `sameArena`, and that `sameMarks` is singled out by a *frame premise*: an arena may freeze
only data whose change no condition can see. This file tests three routes to deriving that
premise.

Setting. A *sub-frame* of a snapshot `r : Ω → Λ → Prop` is a pair `S ⊆ Ω`, `T ⊆ Λ` that keeps
every registration (`usedPoss r ⊆ S`, `usedMarks r ⊆ T`). The sub-frame *realises* `r`
(`Realises`) when the restricted snapshot `res r S T` has the same value of every one of the five
snapshot conditions O, R, A, C, F. A realising sub-frame is a re-presentation of the same
registration that no condition can tell apart from the original.

Route 1, non-circularity, fails. Each arena decides its own extra support condition in exactly
the same way: A is "finitely many marks in use" and F is "every possibility in use"
(`circularity_does_not_discriminate`). If freezing what a condition reads is circular for F under
the symmetric arena, it is equally circular for A under the marks arena.

Route 2(i), invariance under condition-invisible re-presentation, fails. Both arena relations
commute with every restriction to a sub-frame (`sameMarks_res`, `sameArena_res`): the data each
freezes (marks in use; possibilities in use) is carried unchanged through every re-presentation.
Moreover the claim "deleting unregistered possibilities is visible to F" holds only for deleting
*all* of them: deleting all but one is invisible to every condition (`witness_realises`). So the
possibilities in use are exactly the meet of realising possibility frames
(`witness_meet`), just as the marks in use are the meet of realising mark frames. An "invariant
data" reading of the arena therefore admits the symmetric arena: 1 + 3 + 2 is consistent with
it.

Route 2(ii), attainment, succeeds. The two sides differ in one respect only: on the mark side the
meet of realising frames is itself realising (`least_mark_frame`); on the possibility side it is
not, and when two or more possibilities are unregistered there is no least realising frame at all
(`no_least_poss_frame`, `no_least_example`). Requiring the arena to be a canonical realising
sub-frame (one fixed by every symmetry of the registration, `PossSymm`, `MarkSymm`) leaves
exactly one choice: all possibilities and the marks in use (`canonical_frame`,
`symmetric_poss_frame`). Equality of that canonical frame is `sameMarks`
(`canonical_arena_iff_sameMarks`), and the symmetric arena's possibility frame realises the
registration only when F already holds (`usedPoss_realises_iff`).

Verdict (`typing_from_attainment`). The frame premise is not derivable from the condition set and
the invisibility results alone (routes 1 and 2(i) do not discriminate, and the meet reading makes
1 + 3 + 2 admissible). It is equivalent, for these two candidates, to the *attainment* premise:
the arena is a sub-frame on which the registration can be re-presented with every condition
unchanged, chosen canonically (invariant under the registration's symmetries). Under attainment
the arena is forced to be (Ω, marks in use), hence `sameMarks`, hence support {O, A} and dynamical
{R, C, F}. Attainment is a reading of what an arena is (a frame the registration lives on), not a
consequence of the conditions; it remains the premise of L4, now in a sharper form.
-/

namespace ToE.FramePremise

open ToE.SixConditions ToE.ArenaTyping

variable {Ω Λ : Type}

/-! ## Sub-frames and realisation -/

/-- The snapshot restricted to a sub-frame. -/
def res (r : Ω → Λ → Prop) (S : Set Ω) (T : Set Λ) : S → T → Prop := fun x l => r x.1 l.1

/-- Two snapshots, possibly on different frames, have the same value of all five conditions. -/
def sameProfile {Ω Λ Ω' Λ' : Type} (r : Ω → Λ → Prop) (r' : Ω' → Λ' → Prop) : Prop :=
  (snapO Ω ↔ snapO Ω') ∧ (snapR r ↔ snapR r') ∧ (snapA r ↔ snapA r') ∧
  (snapC r ↔ snapC r') ∧ (snapF r ↔ snapF r')

/-- A sub-frame realises a snapshot: it keeps every registration and no condition notices the
restriction. -/
def Realises (r : Ω → Λ → Prop) (S : Set Ω) (T : Set Λ) : Prop :=
  usedPoss r ⊆ S ∧ usedMarks r ⊆ T ∧ sameProfile r (res r S T)

variable (r : Ω → Λ → Prop) (S : Set Ω) (T : Set Λ)

theorem res_R (hS : usedPoss r ⊆ S) (hT : usedMarks r ⊆ T) :
    snapR (res r S T) ↔ snapR r := by
  constructor
  · intro h x y l hx hy
    exact congrArg Subtype.val
      (h ⟨x, hS ⟨l, hx⟩⟩ ⟨y, hS ⟨l, hy⟩⟩ ⟨l, hT ⟨x, hx⟩⟩ hx hy)
  · intro h x y l hx hy
    exact Subtype.ext (h x.1 y.1 l.1 hx hy)

theorem res_C (hS : usedPoss r ⊆ S) (hT : usedMarks r ⊆ T) :
    snapC (res r S T) ↔ snapC r := by
  constructor
  · intro h x l m hl hm
    exact congrArg Subtype.val
      (h ⟨x, hS ⟨l, hl⟩⟩ ⟨l, hT ⟨x, hl⟩⟩ ⟨m, hT ⟨x, hm⟩⟩ hl hm)
  · intro h x l m hl hm
    exact Subtype.ext (h x.1 l.1 m.1 hl hm)

theorem res_A (hS : usedPoss r ⊆ S) (hT : usedMarks r ⊆ T) :
    snapA (res r S T) ↔ snapA r := by
  classical
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L.map Subtype.val, fun x l hl =>
      List.mem_map.2 ⟨⟨l, hT ⟨x, hl⟩⟩, hL ⟨x, hS ⟨l, hl⟩⟩ _ hl, rfl⟩⟩
  · rintro ⟨L, hL⟩
    exact ⟨L.filterMap (fun l => if h : l ∈ T then some ⟨l, h⟩ else none),
      fun x l hl => List.mem_filterMap.2 ⟨l.1, hL x.1 l.1 hl, by simp [l.2]⟩⟩

theorem res_F_iff (hT : usedMarks r ⊆ T) : snapF (res r S T) ↔ S ⊆ usedPoss r := by
  constructor
  · intro h x hx
    obtain ⟨l, hl⟩ := h ⟨x, hx⟩
    exact ⟨l.1, hl⟩
  · intro h x
    obtain ⟨l, hl⟩ := h x.2
    exact ⟨⟨l, hT ⟨x.1, hl⟩⟩, hl⟩

theorem snapO_sub : snapO S → snapO Ω :=
  fun ⟨a, b, h⟩ => ⟨a.1, b.1, fun e => h (Subtype.ext e)⟩

theorem snapO_univ : snapO (Set.univ : Set Ω) ↔ snapO Ω :=
  ⟨snapO_sub _, fun ⟨a, b, h⟩ =>
    ⟨⟨a, Set.mem_univ a⟩, ⟨b, Set.mem_univ b⟩, fun e => h (congrArg Subtype.val e)⟩⟩

/-- Realisation in terms of the frame: R, C, A never notice a sub-frame; only O (number of
possibilities) and F (some possibility left unregistered) can. -/
theorem realises_iff : Realises r S T ↔
    usedPoss r ⊆ S ∧ usedMarks r ⊆ T ∧ (snapO Ω ↔ snapO S) ∧ (snapF r ↔ S ⊆ usedPoss r) := by
  constructor
  · rintro ⟨hS, hT, hO, -, -, -, hF⟩
    exact ⟨hS, hT, hO, hF.trans (res_F_iff r S T hT)⟩
  · rintro ⟨hS, hT, hO, hF⟩
    exact ⟨hS, hT, hO, (res_R r S T hS hT).symm, (res_A r S T hS hT).symm,
      (res_C r S T hS hT).symm, hF.trans (res_F_iff r S T hT).symm⟩

/-! ## Route 1: circularity is symmetric -/

/-- Each arena decides its extra support condition by construction, in the same way: A is a
property of the marks in use, F of the possibilities in use. -/
theorem circularity_does_not_discriminate :
    (snapA r ↔ (usedMarks r).Finite) ∧ (snapF r ↔ usedPoss r = Set.univ) ∧
    (∀ r' : Ω → Λ → Prop, sameMarks r r' → (snapA r ↔ snapA r')) ∧
    (∀ r' : Ω → Λ → Prop, sameArena r r' → (snapF r ↔ snapF r')) :=
  ⟨A_iff_usedMarks_finite r, F_iff_usedPoss_univ r, fun r' h => A_arena r r' h,
    fun r' h => F_arena_symmetric r r' h⟩

/-! ## Route 2(i): both arenas are invariant under re-presentation -/

theorem sameMarks_res (r' : Ω → Λ → Prop) (hS : usedPoss r ⊆ S) (hS' : usedPoss r' ⊆ S)
    (hT : usedMarks r ⊆ T) (hT' : usedMarks r' ⊆ T) :
    sameMarks (res r S T) (res r' S T) ↔ sameMarks r r' := by
  simp only [sameMarks, res]
  constructor
  · intro h l
    by_cases hl : l ∈ T
    · have hl' := h ⟨l, hl⟩
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨y, hy⟩ := hl'.1 ⟨⟨x, hS ⟨l, hx⟩⟩, hx⟩
        exact ⟨y.1, hy⟩
      · rintro ⟨x, hx⟩
        obtain ⟨y, hy⟩ := hl'.2 ⟨⟨x, hS' ⟨l, hx⟩⟩, hx⟩
        exact ⟨y.1, hy⟩
    · exact ⟨fun ⟨x, hx⟩ => absurd (hT ⟨x, hx⟩) hl, fun ⟨x, hx⟩ => absurd (hT' ⟨x, hx⟩) hl⟩
  · intro h l
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := (h l.1).1 ⟨x.1, hx⟩
      exact ⟨⟨y, hS' ⟨l.1, hy⟩⟩, hy⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := (h l.1).2 ⟨x.1, hx⟩
      exact ⟨⟨y, hS ⟨l.1, hy⟩⟩, hy⟩

theorem possPattern_res (r' : Ω → Λ → Prop) (hS : usedPoss r ⊆ S) (hS' : usedPoss r' ⊆ S)
    (hT : usedMarks r ⊆ T) (hT' : usedMarks r' ⊆ T) :
    (∀ x : S, (∃ l : T, res r S T x l) ↔ ∃ l : T, res r' S T x l) ↔
      ∀ x, (∃ l, r x l) ↔ ∃ l, r' x l := by
  simp only [res]
  constructor
  · intro h x
    by_cases hx : x ∈ S
    · have hx' := h ⟨x, hx⟩
      constructor
      · rintro ⟨l, hl⟩
        obtain ⟨m, hm⟩ := hx'.1 ⟨⟨l, hT ⟨x, hl⟩⟩, hl⟩
        exact ⟨m.1, hm⟩
      · rintro ⟨l, hl⟩
        obtain ⟨m, hm⟩ := hx'.2 ⟨⟨l, hT' ⟨x, hl⟩⟩, hl⟩
        exact ⟨m.1, hm⟩
    · exact ⟨fun ⟨l, hl⟩ => absurd (hS ⟨l, hl⟩) hx, fun ⟨l, hl⟩ => absurd (hS' ⟨l, hl⟩) hx⟩
  · intro h x
    constructor
    · rintro ⟨l, hl⟩
      obtain ⟨m, hm⟩ := (h x.1).1 ⟨l.1, hl⟩
      exact ⟨⟨m, hT' ⟨x.1, hm⟩⟩, hm⟩
    · rintro ⟨l, hl⟩
      obtain ⟨m, hm⟩ := (h x.1).2 ⟨l.1, hl⟩
      exact ⟨⟨m, hT ⟨x.1, hm⟩⟩, hm⟩

/-- The symmetric arena commutes with every sub-frame restriction, just as the marks arena does:
"freezes only data carried through every re-presentation" does not exclude it. -/
theorem sameArena_res (r' : Ω → Λ → Prop) (hS : usedPoss r ⊆ S) (hS' : usedPoss r' ⊆ S)
    (hT : usedMarks r ⊆ T) (hT' : usedMarks r' ⊆ T) :
    sameArena (res r S T) (res r' S T) ↔ sameArena r r' :=
  and_congr (sameMarks_res r S T r' hS hS' hT hT') (possPattern_res r S T r' hS hS' hT hT')

/-- Deleting all unregistered possibilities but one is invisible to every condition (given one
registered possibility, so that O is kept). -/
theorem witness_realises (w x₀ : Ω) (hw : w ∉ usedPoss r) (hx : x₀ ∈ usedPoss r)
    (hT : usedMarks r ⊆ T) : Realises r (insert w (usedPoss r)) T := by
  rw [realises_iff]
  refine ⟨Set.subset_insert _ _, hT, ⟨fun _ => ⟨⟨w, Set.mem_insert _ _⟩,
    ⟨x₀, Set.mem_insert_of_mem _ hx⟩, fun e => hw ?_⟩, snapO_sub _⟩,
    ⟨fun h => absurd (h w) hw, fun h => absurd (h (Set.mem_insert _ _)) hw⟩⟩
  rw [show w = x₀ from congrArg Subtype.val e]
  exact hx

/-- The meet of two witness frames is the set of possibilities in use: the symmetric arena's
possibility frame is the meet of realising frames, as the marks in use are on the mark side. -/
theorem witness_meet (w₁ w₂ : Ω) (hne : w₁ ≠ w₂) :
    insert w₁ (usedPoss r) ∩ insert w₂ (usedPoss r) = usedPoss r := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨h | h, h' | h'⟩
    · exact absurd (h.symm.trans h') hne
    · exact h'
    · exact h
    · exact h
  · intro h
    exact ⟨Or.inr h, Or.inr h⟩

/-! ## Route 2(ii): attainment -/

/-- Mark side: the marks in use form a realising frame contained in every realising frame. -/
theorem least_mark_frame :
    Realises r Set.univ (usedMarks r) ∧ ∀ S T, Realises r S T → usedMarks r ⊆ T := by
  refine ⟨(realises_iff r _ _).2 ⟨Set.subset_univ _, subset_rfl, snapO_univ.symm,
    ⟨fun h x _ => h x, fun h x => h (Set.mem_univ x)⟩⟩, fun _ _ h => h.2.1⟩

/-- The symmetric arena's possibility frame realises the registration only when F holds. -/
theorem usedPoss_realises_iff (hT : usedMarks r ⊆ T) :
    Realises r (usedPoss r) T ↔ snapF r := by
  constructor
  · intro h
    exact ((realises_iff r _ T).1 h).2.2.2.2 subset_rfl
  · intro hF
    have hU : usedPoss r = Set.univ := (F_iff_usedPoss_univ r).1 hF
    rw [realises_iff]
    refine ⟨subset_rfl, hT, ?_, ⟨fun _ => subset_rfl, fun _ => hF⟩⟩
    rw [hU]
    exact snapO_univ.symm

/-- Possibility side: with two unregistered possibilities and one registered, there is no least
realising frame. -/
theorem no_least_poss_frame (w₁ w₂ x₀ : Ω) (hne : w₁ ≠ w₂) (h₁ : w₁ ∉ usedPoss r)
    (h₂ : w₂ ∉ usedPoss r) (hx : x₀ ∈ usedPoss r) (hT : usedMarks r ⊆ T) :
    ¬ ∃ S, Realises r S T ∧ ∀ S', Realises r S' T → S ⊆ S' := by
  rintro ⟨S, hS, hmin⟩
  have s₁ := hmin _ (witness_realises r T w₁ x₀ h₁ hx hT)
  have s₂ := hmin _ (witness_realises r T w₂ x₀ h₂ hx hT)
  have hSU : S ⊆ usedPoss r := by
    intro x hxS
    rcases Set.mem_insert_iff.1 (s₁ hxS) with h | h
    · rcases Set.mem_insert_iff.1 (s₂ hxS) with h' | h'
      · exact absurd (h.symm.trans h') hne
      · exact h'
    · exact h
  exact h₁ (((realises_iff r S T).1 hS).2.2.2.2 hSU w₁)

/-- A concrete instance: three possibilities, one registered. -/
theorem no_least_example :
    ¬ ∃ S, Realises (fun (x : Fin 3) (_ : Unit) => x = 0) S Set.univ ∧
      ∀ S', Realises (fun (x : Fin 3) (_ : Unit) => x = 0) S' Set.univ → S ⊆ S' :=
  no_least_poss_frame _ _ 1 2 0 (by decide)
    (fun ⟨_, h⟩ => absurd h (show ¬ ((1 : Fin 3) = 0) by decide))
    (fun ⟨_, h⟩ => absurd h (show ¬ ((2 : Fin 3) = 0) by decide)) ⟨(), rfl⟩ (Set.subset_univ _)

/-- A possibility frame is canonical when every symmetry of the registration preserves it. -/
def PossSymm (S : Set Ω) : Prop :=
  ∀ σ : Equiv.Perm Ω, (∀ x l, r (σ x) l ↔ r x l) → ∀ x, σ x ∈ S ↔ x ∈ S

/-- A mark frame is canonical when every symmetry of the registration preserves it. -/
def MarkSymm (T : Set Λ) : Prop :=
  ∀ σ : Equiv.Perm Λ, (∀ x l, r x (σ l) ↔ r x l) → ∀ l, σ l ∈ T ↔ l ∈ T

theorem swap_preserves [DecidableEq Ω] (v x : Ω) (hv : ∀ l, ¬ r v l) (hx : ∀ l, ¬ r x l) :
    ∀ y l, r (Equiv.swap v x y) l ↔ r y l := by
  intro y l
  rw [Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · subst h₁
    exact ⟨fun h => absurd h (hx l), fun h => absurd h (hv l)⟩
  · subst h₂
    exact ⟨fun h => absurd h (hv l), fun h => absurd h (hx l)⟩
  · exact Iff.rfl

/-- The only canonical realising possibility frame is all of Ω. -/
theorem symmetric_poss_frame (hR : Realises r S T) (hσ : PossSymm r S) : S = Set.univ := by
  classical
  obtain ⟨hS, -, -, hF⟩ := (realises_iff r S T).1 hR
  by_cases hf : snapF r
  · exact Set.eq_univ_of_forall fun x => hS (hf x)
  · obtain ⟨v, hvS, hvU⟩ := Set.not_subset.1 (fun h => hf (hF.2 h))
    refine Set.eq_univ_of_forall fun x => ?_
    by_cases hxU : x ∈ usedPoss r
    · exact hS hxU
    · have hv : ∀ l, ¬ r v l := fun l h => hvU ⟨l, h⟩
      have hx : ∀ l, ¬ r x l := fun l h => hxU ⟨l, h⟩
      have key := (hσ (Equiv.swap v x) (swap_preserves r v x hv hx) v).2 hvS
      rwa [Equiv.swap_apply_left] at key

theorem usedMarks_symm : MarkSymm r (usedMarks r) := fun _ hσ l =>
  ⟨fun ⟨x, hx⟩ => ⟨x, (hσ x l).1 hx⟩, fun ⟨x, hx⟩ => ⟨x, (hσ x l).2 hx⟩⟩

/-- The canonical frame: (all possibilities, marks in use) realises the registration, is fixed by
every symmetry, and every canonical realising frame has all possibilities and contains the marks
in use. -/
theorem canonical_frame :
    (Realises r Set.univ (usedMarks r) ∧ PossSymm r Set.univ ∧ MarkSymm r (usedMarks r)) ∧
    ∀ S T, Realises r S T → PossSymm r S → S = Set.univ ∧ usedMarks r ⊆ T :=
  ⟨⟨(least_mark_frame r).1, fun _ _ x => ⟨fun _ => Set.mem_univ x, fun _ => Set.mem_univ _⟩,
    usedMarks_symm r⟩, fun S T hR hσ => ⟨symmetric_poss_frame r S T hR hσ, hR.2.1⟩⟩

/-- Comparing registrations by their canonical frame is the marks arena. -/
theorem canonical_arena_iff_sameMarks (r' : Ω → Λ → Prop) :
    ((Set.univ : Set Ω), usedMarks r) = ((Set.univ : Set Ω), usedMarks r') ↔ sameMarks r r' := by
  rw [sameMarks_iff_usedMarks, Prod.mk.injEq]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-! ## Verdict -/

/-- The typing from attainment. Routes 1 and 2(i) do not discriminate the arenas (each decides its
support condition by construction; each commutes with re-presentation). Attainment does: the
canonical realising frame is (Ω, marks in use), whose equality is `sameMarks`; the symmetric
arena's possibility frame realises only when F holds; and the resulting typing is support
{O, A}, dynamical {R, C, F}. -/
theorem typing_from_attainment :
    (∀ {Ω Λ : Type} (r r' : Ω → Λ → Prop) (S : Set Ω) (T : Set Λ),
      usedPoss r ⊆ S → usedPoss r' ⊆ S → usedMarks r ⊆ T → usedMarks r' ⊆ T →
      ((sameMarks (res r S T) (res r' S T) ↔ sameMarks r r') ∧
        (sameArena (res r S T) (res r' S T) ↔ sameArena r r'))) ∧
    (∀ {Ω Λ : Type} (r : Ω → Λ → Prop) (S : Set Ω) (T : Set Λ),
      Realises r S T → PossSymm r S → S = Set.univ ∧ usedMarks r ⊆ T) ∧
    (∀ {Ω Λ : Type} (r : Ω → Λ → Prop), Realises r Set.univ (usedMarks r) ∧
      PossSymm r Set.univ ∧ MarkSymm r (usedMarks r)) ∧
    (∀ {Ω Λ : Type} (r : Ω → Λ → Prop),
      Realises r (usedPoss r) (usedMarks r) ↔ snapF r) ∧
    (∀ {Ω Λ : Type} (r r' : Ω → Λ → Prop),
      ((Set.univ : Set Ω), usedMarks r) = ((Set.univ : Set Ω), usedMarks r') ↔
        sameMarks r r') ∧
    ToE.NewLaws.supportRoles.card = 2 ∧ ToE.NewLaws.dynamicalRoles.card = 3 ∧
    (∀ {Ω Λ : Type} (r r' : Ω → Λ → Prop), sameMarks r r' → (snapA r ↔ snapA r')) ∧
    (∃ r' : Bool → Bool → Prop, sameMarks idSnap r' ∧ snapR idSnap ∧ ¬ snapR r') ∧
    (∃ r' : Bool → Bool → Prop, sameMarks idSnap r' ∧ snapC idSnap ∧ ¬ snapC r') ∧
    (∃ r' : Bool → Bool → Prop, sameMarks idSnap r' ∧ snapF idSnap ∧ ¬ snapF r') :=
  ⟨fun r r' S T hS hS' hT hT' =>
      ⟨sameMarks_res r S T r' hS hS' hT hT', sameArena_res r S T r' hS hS' hT hT'⟩,
    fun r S T hR hσ => (canonical_frame r).2 S T hR hσ,
    fun r => (canonical_frame r).1,
    fun r => usedPoss_realises_iff r _ subset_rfl,
    fun r r' => canonical_arena_iff_sameMarks r r',
    by decide, by decide, fun r r' h => A_arena r r' h, R_not_arena, C_not_arena, F_not_arena⟩

end ToE.FramePremise
