import SixConditions

/-!
# Typing the six conditions by readout criteria: the typing depends on the arena

Criteria, fixed before any condition is typed (the fix asked for by the 7 December review):
* **Snapshot criterion.** A condition is a carrier role if at each replay it is determined by
  the snapshot of the registration at that replay, the relation `reg · · t` on Ω × Λ.
  Otherwise it governs across replays (the selector).
* **Arena criterion.** Among snapshot conditions, a condition is support if it depends on the
  snapshot only through its arena: the possibilities Ω and the set of marks in use. Otherwise
  it depends on the incidence pattern (which possibility carries which mark) and is dynamical.

Results:
* O, R, A, C, F are snapshot conditions (`*At` are literally functions of the snapshot).
* `S_not_snapshot`: two systems with identical snapshots at replay 0 differ on S at replay 0.
* `O_arena`, `A_arena`: O and A are invariant under any change of snapshot keeping the marks
  in use.
* `R_not_arena`, `C_not_arena`, `F_not_arena`: each changes under a change of snapshot that
  keeps the marks in use.
With that arena the typing is selector {S}, support {O, A}, dynamical {R, C, F}, the
owner-ruled typing. But the arena counts marks in use and not possibilities in use:
* `F_arena_symmetric`: with the symmetric arena (marks in use and possibilities in use), F
  becomes arena-determined, while `R_not_arena_symmetric`, `C_not_arena_symmetric` show R and C
  stay dynamical. The symmetric criterion gives support {O, A, F}, dynamical {R, C}: the 1 + 3 + 2
  typing the 7 December review found most literal.
So readout criteria do not determine the 3 + 2 split: the two natural arenas give different
typings (blind review, 10 Dec 2026). The 3 + 2 typing remains a premise. O does not mention the
registration at all, so its arena status is trivial.
-/

namespace ToE.SixConditions

/-- Snapshot-level conditions, as functions of a relation on Ω × Λ. -/
def snapR {Ω Λ : Type} (r : Ω → Λ → Prop) : Prop := ∀ x y l, r x l → r y l → x = y
def snapA {Ω Λ : Type} (r : Ω → Λ → Prop) : Prop := ∃ L : List Λ, ∀ x l, r x l → l ∈ L
def snapC {Ω Λ : Type} (r : Ω → Λ → Prop) : Prop := ∀ x l m, r x l → r x m → l = m
def snapF {Ω Λ : Type} (r : Ω → Λ → Prop) : Prop := ∀ x, ∃ l, r x l
def snapO (Ω : Type) : Prop := ∃ a b : Ω, a ≠ b

theorem snapshot_conditions (s : System) (t : Nat) :
    (RAt s t ↔ snapR (fun x l => s.reg x l t)) ∧ (AAt s t ↔ snapA (fun x l => s.reg x l t)) ∧
    (CAt s t ↔ snapC (fun x l => s.reg x l t)) ∧ (FAt s t ↔ snapF (fun x l => s.reg x l t)) ∧
    (CondO s ↔ snapO s.Ω) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- S is not a function of the snapshot: equal snapshots at replay 0, different S at replay 0. -/
abbrev keep : System := ⟨Bool, Bool, fun x l _ => l = x⟩
abbrev drop : System := ⟨Bool, Bool, fun x l t => t = 0 ∧ l = x⟩

theorem S_not_snapshot :
    (∀ x l, keep.reg x l 0 ↔ drop.reg x l 0) ∧ SAt keep 0 ∧ ¬ SAt drop 0 := by
  refine ⟨fun x l => by simp, fun _ _ h => h, fun h => ?_⟩
  have := h true true (by simp)
  simp at this

/-- Two snapshots have the same arena when the same marks are in use. -/
def sameMarks {Ω Λ : Type} (r r' : Ω → Λ → Prop) : Prop :=
  ∀ l, (∃ x, r x l) ↔ (∃ x, r' x l)

theorem A_arena {Ω Λ : Type} (r r' : Ω → Λ → Prop) (h : sameMarks r r') :
    snapA r ↔ snapA r' := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, fun x l hx => ?_⟩
    obtain ⟨y, hy⟩ := (h l).2 ⟨x, hx⟩
    exact hL y l hy
  · rintro ⟨L, hL⟩
    refine ⟨L, fun x l hx => ?_⟩
    obtain ⟨y, hy⟩ := (h l).1 ⟨x, hx⟩
    exact hL y l hy

/-- The identity snapshot on two possibilities and two marks. -/
def idSnap : Bool → Bool → Prop := fun x l => l = x

theorem R_not_arena :
    ∃ r' : Bool → Bool → Prop, sameMarks idSnap r' ∧ snapR idSnap ∧ ¬ snapR r' := by
  refine ⟨fun x l => l = false ∨ (x = true ∧ l = true), ?_, ?_, ?_⟩
  · intro l; cases l <;> simp [idSnap]
  · intro x y l hx hy; simp [idSnap] at hx hy; rw [← hx, ← hy]
  · intro h; exact Bool.false_ne_true (h false true false (by simp) (by simp))

theorem C_not_arena :
    ∃ r' : Bool → Bool → Prop, sameMarks idSnap r' ∧ snapC idSnap ∧ ¬ snapC r' := by
  refine ⟨fun x l => x = false, ?_, ?_, ?_⟩
  · intro l; cases l <;> simp [idSnap]
  · intro x l m hl hm; simp [idSnap] at hl hm; rw [hl, hm]
  · intro h; exact Bool.false_ne_true (h false false true rfl rfl)

theorem F_not_arena :
    ∃ r' : Bool → Bool → Prop, sameMarks idSnap r' ∧ snapF idSnap ∧ ¬ snapF r' := by
  refine ⟨fun x _ => x = false, ?_, fun x => ⟨x, rfl⟩, ?_⟩
  · intro l; cases l <;> simp [idSnap]
  · intro h; obtain ⟨l, hl⟩ := h true; simp at hl

/-- The symmetric arena: same marks in use and same possibilities in use. -/
def sameArena {Ω Λ : Type} (r r' : Ω → Λ → Prop) : Prop :=
  sameMarks r r' ∧ ∀ x, (∃ l, r x l) ↔ (∃ l, r' x l)

theorem F_arena_symmetric {Ω Λ : Type} (r r' : Ω → Λ → Prop) (h : sameArena r r') :
    snapF r ↔ snapF r' :=
  ⟨fun hF x => (h.2 x).1 (hF x), fun hF x => (h.2 x).2 (hF x)⟩

theorem R_not_arena_symmetric :
    ∃ r' : Bool → Bool → Prop, sameArena idSnap r' ∧ snapR idSnap ∧ ¬ snapR r' := by
  refine ⟨fun x l => l = false ∨ (x = true ∧ l = true), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro l; cases l <;> simp [idSnap]
  · intro x; cases x <;> simp [idSnap]
  · intro x y l hx hy; simp [idSnap] at hx hy; rw [← hx, ← hy]
  · intro h; exact Bool.false_ne_true (h false true false (by simp) (by simp))

theorem C_not_arena_symmetric :
    ∃ r' : Bool → Bool → Prop, sameArena idSnap r' ∧ snapC idSnap ∧ ¬ snapC r' := by
  refine ⟨fun x l => x = false ∨ l = true, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro l; cases l <;> simp [idSnap]
  · intro x; cases x <;> simp [idSnap]
  · intro x l m hl hm; simp [idSnap] at hl hm; rw [hl, hm]
  · intro h; exact Bool.false_ne_true (h false false true (by simp) (by simp))

end ToE.SixConditions
