import Mathlib
import SixConditions

/-!
# Which patterns of the five single-replay conditions can occur

`RoleSplit` shows five conditions are single-replay: O, R, A, C, F. The carrier law L1 asks
for five modes. This file settles exactly which truth patterns of (O, R, A, C, F) occur at a
single replay.

* Couplings, valid in every system: with at most one possibility, R holds (`notO_R`); C forces A
  (`notO_C_A`); and failing F forces A and C (`notO_notF`).
* `realisable_iff`: a pattern occurs exactly when it satisfies those couplings. Every allowed
  pattern is built explicitly, from disjoint sums of one-defect systems.
* `card_allowed`: 20 of the 32 patterns occur.
* `each_fails_alone`: each of the five can fail while the other four hold.

So the five are independent one at a time, which gives exactly five modes if a mode is a
condition that can fail on its own. They are not jointly free: a carrier whose 2^5 states are
all realisable patterns is refuted (20 < 32).
-/

namespace ToE.CarrierPatterns

open ToE.SixConditions

/-! ## Couplings -/

theorem notO_R (s : System) (hO : ¬ CondO s) (t : Nat) : RAt s t := by
  intro x y l _ _
  by_contra h
  exact hO ⟨x, y, h⟩

theorem notO_C_A (s : System) (hO : ¬ CondO s) (t : Nat) (hC : CAt s t) : AAt s t := by
  by_cases h : ∃ x l, s.reg x l t
  · obtain ⟨x, l, hl⟩ := h
    refine ⟨[l], fun y m hm => ?_⟩
    have hxy : y = x := by
      by_contra hne
      exact hO ⟨y, x, hne⟩
    subst hxy
    simp [hC y m l hm hl]
  · exact ⟨[], fun x l hl => (h ⟨x, l, hl⟩).elim⟩

theorem notO_notF (s : System) (hO : ¬ CondO s) (t : Nat) (hF : ¬ FAt s t) :
    AAt s t ∧ CAt s t := by
  have hnone : ∀ x l, ¬ s.reg x l t := by
    intro x l hl
    apply hF
    intro y
    have hxy : y = x := by
      by_contra hne
      exact hO ⟨y, x, hne⟩
    exact ⟨l, hxy ▸ hl⟩
  exact ⟨⟨[], fun x l hl => (hnone x l hl).elim⟩, fun x l m hl _ => (hnone x l hl).elim⟩

/-! ## Disjoint sums -/

/-- Two systems side by side, with no registration across them. -/
def sum (s₁ s₂ : System) : System where
  Ω := s₁.Ω ⊕ s₂.Ω
  Λ := s₁.Λ ⊕ s₂.Λ
  reg := fun x l t => match x, l with
    | .inl a, .inl b => s₁.reg a b t
    | .inr a, .inr b => s₂.reg a b t
    | _, _ => False

variable (s₁ s₂ : System) (t : Nat)

theorem sum_R : RAt (sum s₁ s₂) t ↔ RAt s₁ t ∧ RAt s₂ t := by
  constructor
  · intro h
    exact ⟨fun x y l hx hy => Sum.inl_injective (h (.inl x) (.inl y) (.inl l) hx hy),
      fun x y l hx hy => Sum.inr_injective (h (.inr x) (.inr y) (.inr l) hx hy)⟩
  · rintro ⟨h₁, h₂⟩ x y l hx hy
    rcases x with x | x <;> rcases y with y | y <;> rcases l with l | l <;>
      simp only [sum] at hx hy <;> first | exact hx.elim | exact hy.elim | skip
    · exact congrArg _ (h₁ x y l hx hy)
    · exact congrArg _ (h₂ x y l hx hy)

theorem sum_C : CAt (sum s₁ s₂) t ↔ CAt s₁ t ∧ CAt s₂ t := by
  constructor
  · intro h
    exact ⟨fun x l m hl hm => Sum.inl_injective (h (.inl x) (.inl l) (.inl m) hl hm),
      fun x l m hl hm => Sum.inr_injective (h (.inr x) (.inr l) (.inr m) hl hm)⟩
  · rintro ⟨h₁, h₂⟩ x l m hl hm
    rcases x with x | x <;> rcases l with l | l <;> rcases m with m | m <;>
      simp only [sum] at hl hm <;> first | exact hl.elim | exact hm.elim | skip
    · exact congrArg _ (h₁ x l m hl hm)
    · exact congrArg _ (h₂ x l m hl hm)

theorem sum_F : FAt (sum s₁ s₂) t ↔ FAt s₁ t ∧ FAt s₂ t := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun x => ?_⟩
    · obtain ⟨l, hl⟩ := h (.inl x)
      rcases l with l | l
      · exact ⟨l, hl⟩
      · exact hl.elim
    · obtain ⟨l, hl⟩ := h (.inr x)
      rcases l with l | l
      · exact hl.elim
      · exact ⟨l, hl⟩
  · rintro ⟨h₁, h₂⟩ x
    rcases x with x | x
    · obtain ⟨l, hl⟩ := h₁ x; exact ⟨.inl l, hl⟩
    · obtain ⟨l, hl⟩ := h₂ x; exact ⟨.inr l, hl⟩

theorem sum_A : AAt (sum s₁ s₂) t ↔ AAt s₁ t ∧ AAt s₂ t := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨⟨L.filterMap Sum.getLeft?, fun x l hl => ?_⟩, ⟨L.filterMap Sum.getRight?, fun x l hl => ?_⟩⟩
    · exact List.mem_filterMap.2 ⟨.inl l, hL (.inl x) (.inl l) hl, rfl⟩
    · exact List.mem_filterMap.2 ⟨.inr l, hL (.inr x) (.inr l) hl, rfl⟩
  · rintro ⟨⟨L₁, h₁⟩, ⟨L₂, h₂⟩⟩
    refine ⟨L₁.map .inl ++ L₂.map .inr, fun x l hl => ?_⟩
    rcases x with x | x <;> rcases l with l | l <;> simp only [sum] at hl <;>
      first
        | exact List.mem_append_left _ (List.mem_map_of_mem (h₁ x l hl))
        | exact List.mem_append_right _ (List.mem_map_of_mem (h₂ x l hl))

/-! ## Building blocks -/

/-- Two possibilities, two marks, one each: all five hold. -/
abbrev base : System := ⟨Bool, Bool, fun x l _ => x = l⟩
/-- Nothing at all: every universal condition holds. -/
abbrev empty : System := ⟨Empty, Empty, fun _ _ _ => False⟩
/-- Two possibilities share one mark: only R fails. -/
abbrev dR : System := ⟨Bool, Unit, fun _ _ _ => True⟩
/-- Infinitely many possibilities, each with its own mark: only A fails. -/
abbrev dA : System := ⟨ℕ, ℕ, fun x l _ => x = l⟩
/-- One possibility with two marks: only C fails (O also fails alone). -/
abbrev dC : System := ⟨Unit, Bool, fun _ _ _ => True⟩
/-- One possibility with no mark: only F fails (O also fails alone). -/
abbrev dF : System := ⟨Unit, Empty, fun _ _ _ => False⟩
/-- One possibility, one mark. -/
abbrev single : System := ⟨Unit, Unit, fun _ _ _ => True⟩
/-- One possibility registering infinitely many marks. -/
abbrev dAC : System := ⟨Unit, ℕ, fun _ _ _ => True⟩

/-- A defect included or not. -/
def opt (b : Bool) (d : System) : System := cond b empty d

theorem empty_R : RAt empty t := fun x => x.elim
theorem empty_C : CAt empty t := fun x => x.elim
theorem empty_F : FAt empty t := fun x => x.elim
theorem empty_A : AAt empty t := ⟨[], fun x => x.elim⟩

theorem opt_R (b : Bool) (d : System) : RAt (opt b d) t ↔ b = true ∨ RAt d t := by
  cases b <;> simp [opt, empty_R]
theorem opt_C (b : Bool) (d : System) : CAt (opt b d) t ↔ b = true ∨ CAt d t := by
  cases b <;> simp [opt, empty_C]
theorem opt_F (b : Bool) (d : System) : FAt (opt b d) t ↔ b = true ∨ FAt d t := by
  cases b <;> simp [opt, empty_F]
theorem opt_A (b : Bool) (d : System) : AAt (opt b d) t ↔ b = true ∨ AAt d t := by
  cases b <;> simp [opt, empty_A]

theorem nat_not_A {Ω : Type} (reg : Ω → ℕ → Nat → Prop) (h : ∀ n, ∃ x, reg x n t) :
    ¬ AAt ⟨Ω, ℕ, reg⟩ t := by
  rintro ⟨L, hL⟩
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset L.toFinset
  obtain ⟨x, hx⟩ := h n
  exact hn (List.mem_toFinset.2 (hL x n hx))

theorem base_R : RAt base t := fun x y l hx hy => hx.trans hy.symm
theorem base_C : CAt base t := fun x l m hl hm => hl.symm.trans hm
theorem base_F : FAt base t := fun x => ⟨x, rfl⟩
theorem base_A : AAt base t := ⟨[false, true], fun _ l _ => by cases l <;> simp⟩
theorem base_O : CondO base := ⟨false, true, by decide⟩

theorem dR_R : ¬ RAt dR t := fun h => absurd (h false true () trivial trivial) (by decide)
theorem dR_C : CAt dR t := fun _ _ _ _ _ => rfl
theorem dR_F : FAt dR t := fun _ => ⟨(), trivial⟩
theorem dR_A : AAt dR t := ⟨[()], fun _ _ _ => by simp⟩

theorem dA_R : RAt dA t := fun x y l hx hy => hx.trans hy.symm
theorem dA_C : CAt dA t := fun x l m hl hm => hl.symm.trans hm
theorem dA_F : FAt dA t := fun x => ⟨x, rfl⟩
theorem dA_A : ¬ AAt dA t := nat_not_A t _ (fun n => ⟨n, rfl⟩)

theorem dC_R : RAt dC t := fun _ _ _ _ _ => rfl
theorem dC_C : ¬ CAt dC t := fun h => absurd (h () false true trivial trivial) (by decide)
theorem dC_F : FAt dC t := fun _ => ⟨false, trivial⟩
theorem dC_A : AAt dC t := ⟨[false, true], fun _ l _ => by cases l <;> simp⟩

theorem dF_R : RAt dF t := fun _ _ l => l.elim
theorem dF_C : CAt dF t := fun _ l => l.elim
theorem dF_F : ¬ FAt dF t := fun h => (h ()).elim fun l _ => l.elim
theorem dF_A : AAt dF t := ⟨[], fun _ l => l.elim⟩

theorem unit_notO {Λ : Type} (reg : Unit → Λ → Nat → Prop) : ¬ CondO ⟨Unit, Λ, reg⟩ :=
  fun ⟨a, b, h⟩ => h rfl

theorem single_R : RAt single t := fun _ _ _ _ _ => rfl
theorem dAC_R : RAt dAC t := fun _ _ _ _ _ => rfl
theorem single_C : CAt single t := fun _ _ _ _ _ => rfl
theorem single_F : FAt single t := fun _ => ⟨(), trivial⟩
theorem single_A : AAt single t := ⟨[()], fun _ _ _ => by simp⟩

theorem dAC_C : ¬ CAt dAC t := fun h => absurd (h () 0 1 trivial trivial) (by decide)
theorem dAC_F : FAt dAC t := fun _ => ⟨0, trivial⟩
theorem dAC_A : ¬ AAt dAC t := nat_not_A t _ (fun _ => ⟨(), trivial⟩)

/-! ## The classification -/

/-- The patterns the couplings allow. -/
def allowed (o r a c f : Bool) : Bool :=
  o || (r && (if f then (a || !c) else (a && c)))

/-- The system for an allowed pattern with O true. -/
def withO (r a c f : Bool) : System :=
  sum base (sum (opt r dR) (sum (opt a dA) (sum (opt c dC) (opt f dF))))

theorem withO_spec (r a c f : Bool) :
    CondO (withO r a c f) ∧ (RAt (withO r a c f) t ↔ r = true) ∧
      (AAt (withO r a c f) t ↔ a = true) ∧ (CAt (withO r a c f) t ↔ c = true) ∧
      (FAt (withO r a c f) t ↔ f = true) := by
  refine ⟨⟨.inl false, .inl true, fun h => Bool.false_ne_true (Sum.inl_injective h)⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [withO, sum_R, sum_A, sum_C, sum_F, opt_R, opt_A, opt_C, opt_F,
      base_R, base_A, base_C, base_F, dR_R, dR_A, dR_C, dR_F, dA_R, dA_A, dA_C, dA_F,
      dC_R, dC_A, dC_C, dC_F, dF_R, dF_A, dF_C, dF_F, or_true, or_false, true_and, and_true]

/-- A pattern of the five occurs at a single replay exactly when the couplings allow it. -/
theorem realisable_iff (o r a c f : Bool) :
    (∃ s : System, (CondO s ↔ o = true) ∧ (RAt s 0 ↔ r = true) ∧ (AAt s 0 ↔ a = true) ∧
      (CAt s 0 ↔ c = true) ∧ (FAt s 0 ↔ f = true)) ↔ allowed o r a c f = true := by
  constructor
  · rintro ⟨s, ho, hr, ha, hc, hf⟩
    cases o
    · have hO : ¬ CondO s := fun h => by simpa using ho.1 h
      have hR := notO_R s hO 0
      have hCA := notO_C_A s hO 0
      have hFAC := notO_notF s hO 0
      cases r <;> cases a <;> cases c <;> cases f <;>
        simp_all [allowed]
    · simp [allowed]
  · intro h
    cases o
    · cases r <;> cases a <;> cases c <;> cases f <;> simp [allowed] at h <;>
      first
      | exact ⟨dF, by simpa using unit_notO _, by simpa using dF_R 0, by simpa using dF_A 0,
          by simpa using dF_C 0, by simpa using dF_F 0⟩
      | exact ⟨dAC, by simpa using unit_notO _, by simpa using dAC_R 0, by simpa using dAC_A 0,
          by simpa using dAC_C 0, by simpa using dAC_F 0⟩
      | exact ⟨dC, by simpa using unit_notO _, by simpa using dC_R 0, by simpa using dC_A 0,
          by simpa using dC_C 0, by simpa using dC_F 0⟩
      | exact ⟨single, by simpa using unit_notO _, by simpa using single_R 0,
          by simpa using single_A 0, by simpa using single_C 0, by simpa using single_F 0⟩
    · obtain ⟨hO, hr, ha, hc, hf⟩ := withO_spec 0 r a c f
      exact ⟨withO r a c f, by simpa using hO, hr, ha, hc, hf⟩

/-- Exactly 20 of the 32 patterns occur. -/
theorem card_allowed :
    (Finset.univ.filter (fun p : Bool × Bool × Bool × Bool × Bool =>
      allowed p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = true)).card = 20 := by decide

/-- Each of the five can fail while the other four hold. -/
theorem each_fails_alone :
    allowed false true true true true ∧ allowed true false true true true ∧
      allowed true true false true true ∧ allowed true true true false true ∧
      allowed true true true true false := by decide

end ToE.CarrierPatterns
