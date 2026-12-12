import SixConditions

/-!
# The 3 + 2 + 1 role split, from two invariants of the conditions (RTP_ROLE_SPLIT)

The role typing (dynamical R, F, C; support O, A; selector S) was recorded on 7 December 2026 as a
definition by ruling. This file derives it from two properties every condition either has or lacks,
both defined without reference to the split.

* Single-replay: the condition's truth at replay t is fixed by the registration at replay t alone.
* Image-determined: the condition's truth at replay t is fixed by which marks are in use at t
  (the image of the registration), not by which possibility carries which mark.

Results.
* `single_replay_R`, `_A`, `_C`, `_F`, `_O`: five conditions are single-replay.
* `S_not_single_replay`: persistence is not; it is the only condition that relates two replays.
* `image_determined_O`, `image_determined_A`: O and A depend only on the marks in use.
* `R_not_image_determined`, `C_not_image_determined`, `F_not_image_determined`: R, C and F do not;
  each witness keeps the possibilities and the marks in use fixed and changes only the pairing.
* `structure_iff_embedding`: R, C and F together say exactly that the registration at t is the graph
  of an injective map κ from possibilities to marks.
* `role_split`: the two invariants partition the six conditions into {S} (relates replays),
  {O, A} (single-replay, image-determined) and {R, C, F} (single-replay, not image-determined).

Scope. The split is forced once the two invariants are taken as the typing criteria: the selector is
what relates replays, the support is what is fixed by the marks in use, and the structure is what fixes
the pairing, that is κ itself. That these are the right criteria for "dynamical / support / selector"
is the reading of the role names; the partition they induce is a theorem. Only core Lean is used.
-/

namespace ToE.RoleSplit

open ToE.SixConditions

/-- A condition, as a predicate on a system at a replay. -/
abbrev Cond := System → Nat → Prop

def condO : Cond := fun s _ => CondO s
def condR : Cond := fun s t => RAt s t
def condA : Cond := fun s t => AAt s t
def condC : Cond := fun s t => CAt s t
def condF : Cond := fun s t => FAt s t
def condS : Cond := fun s t => SAt s t

/-- Truth at replay t is fixed by the registration at replay t. -/
def SingleReplay (P : Cond) : Prop :=
  ∀ (Ω Λ : Type) (r r' : Ω → Λ → Nat → Prop) (t : Nat),
    (∀ x l, r x l t ↔ r' x l t) → (P ⟨Ω, Λ, r⟩ t ↔ P ⟨Ω, Λ, r'⟩ t)

/-- Truth at replay t is fixed by the set of marks in use at t. -/
def ImageDetermined (P : Cond) : Prop :=
  ∀ (Ω Λ : Type) (r r' : Ω → Λ → Nat → Prop) (t : Nat),
    (∀ l, (∃ x, r x l t) ↔ (∃ x, r' x l t)) → (P ⟨Ω, Λ, r⟩ t ↔ P ⟨Ω, Λ, r'⟩ t)

theorem single_replay_O : SingleReplay condO := fun _ _ _ _ _ _ => Iff.rfl

theorem single_replay_R : SingleReplay condR := by
  intro Ω Λ r r' t h
  constructor
  · intro hR x y l hx hy; exact hR x y l ((h x l).2 hx) ((h y l).2 hy)
  · intro hR x y l hx hy; exact hR x y l ((h x l).1 hx) ((h y l).1 hy)

theorem single_replay_A : SingleReplay condA := by
  intro Ω Λ r r' t h
  constructor
  · rintro ⟨L, hL⟩; exact ⟨L, fun x l hx => hL x l ((h x l).2 hx)⟩
  · rintro ⟨L, hL⟩; exact ⟨L, fun x l hx => hL x l ((h x l).1 hx)⟩

theorem single_replay_C : SingleReplay condC := by
  intro Ω Λ r r' t h
  constructor
  · intro hC x l m hl hm; exact hC x l m ((h x l).2 hl) ((h x m).2 hm)
  · intro hC x l m hl hm; exact hC x l m ((h x l).1 hl) ((h x m).1 hm)

theorem single_replay_F : SingleReplay condF := by
  intro Ω Λ r r' t h
  constructor
  · intro hF x; obtain ⟨l, hl⟩ := hF x; exact ⟨l, (h x l).1 hl⟩
  · intro hF x; obtain ⟨l, hl⟩ := hF x; exact ⟨l, (h x l).2 hl⟩

/-- Persistence relates two replays: two registrations agreeing at replay 0 differ on S at 0. -/
theorem S_not_single_replay : ¬ SingleReplay condS := by
  intro h
  have key := h Unit Unit (fun _ _ t => t = 0) (fun _ _ _ => True) 0 (fun _ _ => by simp)
  have hS : condS ⟨Unit, Unit, fun _ _ _ => True⟩ 0 := fun _ _ _ => trivial
  have := key.2 hS () () rfl
  exact absurd this (by decide)

theorem image_determined_O : ImageDetermined condO := fun _ _ _ _ _ _ => Iff.rfl

theorem image_determined_A : ImageDetermined condA := by
  intro Ω Λ r r' t h
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, fun x l hx => ?_⟩
    obtain ⟨y, hy⟩ := (h l).2 ⟨x, hx⟩
    exact hL y l hy
  · rintro ⟨L, hL⟩
    refine ⟨L, fun x l hx => ?_⟩
    obtain ⟨y, hy⟩ := (h l).1 ⟨x, hx⟩
    exact hL y l hy

/-- Both possibilities carry `false` (R fails); only `false` carries it (R holds). Same marks in use. -/
theorem R_not_image_determined : ¬ ImageDetermined condR := by
  intro h
  have key := h Bool Bool (fun _ l _ => l = false) (fun x l _ => x = false ∧ l = false) 0
    (fun l => ⟨fun ⟨_, hl⟩ => ⟨false, rfl, hl⟩, fun ⟨_, _, hl⟩ => ⟨false, hl⟩⟩)
  have hR' : condR ⟨Bool, Bool, fun x l _ => x = false ∧ l = false⟩ 0 :=
    fun x y _ hx hy => hx.1.trans hy.1.symm
  have := (key.2 hR') true false false rfl rfl
  exact absurd this (by decide)

/-- `false` carries both marks (C fails); each possibility carries its own mark (C holds). -/
theorem C_not_image_determined : ¬ ImageDetermined condC := by
  intro h
  have key := h Bool Bool (fun x _ _ => x = false) (fun x l _ => l = x) 0
    (fun l => ⟨fun _ => ⟨l, rfl⟩, fun _ => ⟨false, rfl⟩⟩)
  have hC' : condC ⟨Bool, Bool, fun x l _ => l = x⟩ 0 := fun _ _ _ hl hm => hl.trans hm.symm
  have := (key.2 hC') false true false rfl rfl
  exact absurd this (by decide)

/-- Every possibility carries `false` (F holds); only `false` does (F fails). Same marks in use. -/
theorem F_not_image_determined : ¬ ImageDetermined condF := by
  intro h
  have key := h Bool Bool (fun _ l _ => l = false) (fun x l _ => x = false ∧ l = false) 0
    (fun l => ⟨fun ⟨_, hl⟩ => ⟨false, rfl, hl⟩, fun ⟨_, _, hl⟩ => ⟨false, hl⟩⟩)
  have hF : condF ⟨Bool, Bool, fun _ l _ => l = false⟩ 0 := fun _ => ⟨false, rfl⟩
  obtain ⟨l, hl⟩ := (key.1 hF) true
  exact absurd hl.1 (by decide)

/-- R, C and F at a replay say exactly that the registration is the graph of an injective map. -/
theorem structure_iff_embedding (s : System) (t : Nat) :
    (RAt s t ∧ CAt s t ∧ FAt s t) ↔
      ∃ κ : s.Ω → s.Λ, (∀ a b, κ a = κ b → a = b) ∧ ∀ x l, s.reg x l t ↔ κ x = l := by
  constructor
  · rintro ⟨hR, hC, hF⟩
    refine ⟨fun x => Classical.choose (hF x), ?_, ?_⟩
    · intro a b hab
      have ha := Classical.choose_spec (hF a)
      have hb := Classical.choose_spec (hF b)
      have hab' : Classical.choose (hF a) = Classical.choose (hF b) := hab
      rw [hab'] at ha
      exact hR a b _ ha hb
    · intro x l
      constructor
      · intro hx; exact (hC x _ _ (Classical.choose_spec (hF x)) hx)
      · intro hx; rw [← hx]; exact Classical.choose_spec (hF x)
  · rintro ⟨κ, hinj, hκ⟩
    refine ⟨fun x y l hx hy => hinj x y (((hκ x l).1 hx).trans ((hκ y l).1 hy).symm), ?_, ?_⟩
    · intro x l m hl hm; exact ((hκ x l).1 hl).symm.trans ((hκ x m).1 hm)
    · intro x; exact ⟨κ x, (hκ x _).2 rfl⟩

/-- The partition: {S} relates replays; {O, A} are fixed by the marks in use; {R, C, F} are
single-replay and fix the pairing. -/
theorem role_split :
    ¬ SingleReplay condS ∧
    (SingleReplay condO ∧ ImageDetermined condO) ∧
    (SingleReplay condA ∧ ImageDetermined condA) ∧
    (SingleReplay condR ∧ ¬ ImageDetermined condR) ∧
    (SingleReplay condC ∧ ¬ ImageDetermined condC) ∧
    (SingleReplay condF ∧ ¬ ImageDetermined condF) :=
  ⟨S_not_single_replay, ⟨single_replay_O, image_determined_O⟩, ⟨single_replay_A, image_determined_A⟩,
    ⟨single_replay_R, R_not_image_determined⟩, ⟨single_replay_C, C_not_image_determined⟩,
    ⟨single_replay_F, F_not_image_determined⟩⟩

end ToE.RoleSplit
