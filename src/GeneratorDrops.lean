import Mathlib
import SixConditions

/-!
# What each condition generates: the drop-one classification

GM's GEN1C record proves the six-role basis minimal relative to its source class and target,
and refutes absolute irreducibility. Minimality says each condition is needed *for the target*;
it does not say what a generator without one of them produces. This file answers that for
each condition: a system satisfying the other five but not that one, and what its generated
structure lacks.

Outcome properties, defined without the six conditions:
* `Settles`: from some replay on, the record no longer changes (a fixed structure);
* `Separates t`: distinct possibilities leave distinct records at t;
* `Counted t`: each possibility carries exactly one mark at t (a count function κ);
* `Traceless`: some possibility is never recorded.

Positive results: R with F gives separation (`separates_of_R_F`); C with F gives a count
(`counted_of_C_F`).

Drop-one results. Each witness satisfies the other five conditions at every replay (F at
every replay too, except where F is the one dropped):
* without S, the record never settles (`drop_S`): no fixed structure at all;
* without R, the record does not separate possibilities (`drop_R`);
* without C, there is no count (`drop_C`);
* without F, a possibility is never recorded (`drop_F`);
* without A, the structure still settles, separates and counts, but is unbounded (`drop_A`);
* without O, everything holds but there is only one possibility (`drop_O`).

So the conditions fall into kinds. S is needed for any structure to settle. R and C give a
faithful count. F gives a complete record. O gives nontriviality. A only bounds the size: its
loss leaves a coherent, faithful, counted structure that is unbounded, which is the setting
`TauCircle` requires for a continuous U(1).
-/

namespace ToE.GeneratorDrops

open ToE.SixConditions

variable (s : System)

def Settles : Prop := ∃ N, ∀ n, N ≤ n → ∀ x l, s.reg x l n ↔ s.reg x l N
def Separates (t : Nat) : Prop := ∀ x y : s.Ω, (∀ l, s.reg x l t ↔ s.reg y l t) → x = y
def Counted (t : Nat) : Prop := ∃ κ : s.Ω → s.Λ, ∀ x l, s.reg x l t ↔ l = κ x
def Traceless : Prop := ∃ x : s.Ω, ∀ l t, ¬ s.reg x l t

theorem separates_of_R_F (t : Nat) (hR : RAt s t) (hF : FAt s t) : Separates s t := by
  intro x y h
  obtain ⟨l, hl⟩ := hF x
  exact hR x y l hl ((h l).1 hl)

theorem counted_of_C_F (t : Nat) (hC : CAt s t) (hF : FAt s t) : Counted s t := by
  choose κ hκ using hF
  exact ⟨κ, fun x l => ⟨fun h => hC x l (κ x) h (hκ x), fun h => h ▸ hκ x⟩⟩

/-! ## Without S: a swapping record never settles -/

abbrev swap : System where
  Ω := Bool
  Λ := Bool
  reg x l t := l = xor x (decide (t % 2 = 1))

theorem drop_S :
    CondO swap ∧ Always (RAt swap) ∧ Always (AAt swap) ∧ Always (CAt swap) ∧
      Always (FAt swap) ∧ ¬ SAt swap 0 ∧ ¬ Settles swap := by
  refine ⟨⟨true, false, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x y l hx hy
    simp only at hx hy
    rw [hx] at hy
    cases x <;> cases y <;> simp_all
  · intro t; exact ⟨[false, true], fun x l _ => by cases l <;> simp⟩
  · intro t x l m hl hm; simp only at hl hm; rw [hl, hm]
  · intro t x; exact ⟨_, rfl⟩
  · intro h; have := h false false (by simp); simp at this
  · rintro ⟨N, hN⟩
    have h := (hN (N + 1) (Nat.le_succ N) false (xor false (decide ((N + 1) % 2 = 1)))).1 rfl
    simp only at h
    rcases Nat.mod_two_eq_zero_or_one N with h0 | h1
    · have : (N + 1) % 2 = 1 := by omega
      simp [h0, this] at h
    · have : (N + 1) % 2 = 0 := by omega
      simp [h1, this] at h

/-! ## Without R: two possibilities, one mark -/

abbrev shared : System where
  Ω := Bool
  Λ := Unit
  reg _ _ _ := True

theorem drop_R :
    CondO shared ∧ Always (AAt shared) ∧ Always (CAt shared) ∧ Always (FAt shared) ∧
      Always (SAt shared) ∧ ¬ RAt shared 0 ∧ Settles shared ∧ ∀ t, ¬ Separates shared t := by
  refine ⟨⟨true, false, by decide⟩, fun t => ⟨[()], fun _ l _ => by simp⟩,
    fun t _ _ _ _ _ => rfl, fun t x => ⟨(), trivial⟩, fun t _ _ _ => trivial, ?_,
    ⟨0, fun _ _ _ _ => Iff.rfl⟩, ?_⟩
  · intro h; exact Bool.noConfusion (h true false () trivial trivial)
  · intro t h; exact Bool.noConfusion (h true false (fun _ => Iff.rfl))

/-! ## Without C: each possibility carries two marks -/

abbrev double : System where
  Ω := Bool
  Λ := Bool × Bool
  reg x l _ := l.1 = x

theorem drop_C :
    CondO double ∧ Always (RAt double) ∧ Always (AAt double) ∧ Always (FAt double) ∧
      Always (SAt double) ∧ ¬ CAt double 0 ∧ Settles double ∧ ∀ t, ¬ Counted double t := by
  refine ⟨⟨true, false, by decide⟩, ?_, ?_, fun t x => ⟨(x, false), rfl⟩, fun t _ _ h => h,
    ?_, ⟨0, fun _ _ _ _ => Iff.rfl⟩, ?_⟩
  · intro t x y l hx hy; simp only at hx hy; rw [← hx, ← hy]
  · intro t
    exact ⟨[(false, false), (false, true), (true, false), (true, true)],
      fun x l _ => by rcases l with ⟨a, b⟩; cases a <;> cases b <;> simp⟩
  · intro h
    have := h true (true, false) (true, true) rfl rfl
    simp at this
  · rintro t ⟨κ, hκ⟩
    have h1 := (hκ true (true, false)).1 rfl
    have h2 := (hκ true (true, true)).1 rfl
    rw [← h2] at h1
    simp at h1

/-! ## Without F: one possibility is never recorded -/

abbrev incomplete : System where
  Ω := Bool
  Λ := Unit
  reg x _ _ := x = false

theorem drop_F :
    CondO incomplete ∧ Always (RAt incomplete) ∧ Always (AAt incomplete) ∧ Always (CAt incomplete) ∧
      Always (SAt incomplete) ∧ (∀ t, ¬ FAt incomplete t) ∧ Settles incomplete ∧ Traceless incomplete := by
  refine ⟨⟨true, false, by decide⟩, ?_, fun t => ⟨[()], fun _ l _ => by simp⟩,
    fun t _ _ _ _ _ => rfl, fun t _ _ h => h, ?_, ⟨0, fun _ _ _ _ => Iff.rfl⟩,
    ⟨true, fun _ _ h => Bool.noConfusion h⟩⟩
  · intro t x y l hx hy; simp only at hx hy; rw [hx, hy]
  · intro t h
    obtain ⟨_, h⟩ := h true
    exact Bool.noConfusion h

/-! ## Without A: a settled, separated, counted, unbounded structure -/

abbrev unbounded : System where
  Ω := Nat
  Λ := Nat
  reg x l _ := l = x

theorem drop_A :
    CondO unbounded ∧ Always (RAt unbounded) ∧ Always (CAt unbounded) ∧ Always (FAt unbounded) ∧
      Always (SAt unbounded) ∧ (∀ t, ¬ AAt unbounded t) ∧ Settles unbounded ∧
      (∀ t, Separates unbounded t) ∧ (∀ t, Counted unbounded t) := by
  refine ⟨⟨0, 1, by decide⟩, ?_, ?_, fun t x => ⟨x, rfl⟩, fun t _ _ h => h, ?_,
    ⟨0, fun _ _ _ _ => Iff.rfl⟩, ?_, fun t => ⟨id, fun _ _ => Iff.rfl⟩⟩
  · intro t x y l hx hy; simp only at hx hy; rw [← hx, ← hy]
  · intro t x l m hl hm; simp only at hl hm; rw [hl, hm]
  · rintro t ⟨L, hL⟩
    have h := hL (L.sum + 1) (L.sum + 1) rfl
    have h2 : L.sum + 1 ≤ L.sum := List.le_sum_of_mem h
    exact Nat.not_succ_le_self _ h2
  · intro t x y h; exact (h x).1 rfl

/-! ## Without O: a single possibility -/

abbrev point : System where
  Ω := Unit
  Λ := Unit
  reg _ _ _ := True

theorem drop_O :
    ¬ CondO point ∧ Always (RAt point) ∧ Always (AAt point) ∧ Always (CAt point) ∧
      Always (FAt point) ∧ Always (SAt point) ∧ Settles point ∧ (∀ t, Counted point t) := by
  refine ⟨?_, fun t _ _ _ _ _ => rfl, fun t => ⟨[()], fun _ l _ => by simp⟩,
    fun t _ _ _ _ _ => rfl, fun t _ => ⟨(), trivial⟩, fun t _ _ _ => trivial,
    ⟨0, fun _ _ _ _ => Iff.rfl⟩, fun t => ⟨fun _ => (), fun _ _ => by simp⟩⟩
  rintro ⟨a, b, h⟩
  exact h rfl

end ToE.GeneratorDrops
