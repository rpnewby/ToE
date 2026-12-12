import Mathlib
import ReplayFixed

/-!
# Re-entry derived at completion

`TauReentry` takes re-entry ρ : Λ → Ω as an explicit hypothesis, and shows a spare mark rules
it out (`no_reentry_if_spare_marks`). Here it is derived.

* A mark that no registration ever uses is invisible to every condition. `restrict` keeps only
  the issued marks; it has exactly the same registrations (`restrict_reg`, `restrict_lift`) and
  satisfies each of the six conditions exactly when the original does (`restrict_O` …
  `restrict_S`).
* `reentry_at_completion`: with persistence, single-valued and separating registration, at a
  completion replay N, κ is a bijection from possibilities onto issued marks. So re-entry exists:
  ρ = κ⁻¹, with ρ ∘ κ = id and κ ∘ ρ = id (`reentry_exists`). It is the only left inverse
  (`reentry_unique`), and possibilities and issued marks are equinumerous (`card_eq_at_completion`).

Consequence for τ: the canonical re-entry gives ρ ∘ κ = id, so κ self-action through it is
trivial. A nontrivial τ needs a second identification of marks with possibilities, independent
of κ (as in `SpineJoin`, where both are indexed by the same set).
-/

namespace ToE.ReentryDerived

open ToE.SixConditions ToE.ReplayFixed

/-- The marks some registration uses at some replay. -/
def issued (s : System) : Set s.Λ := {l | ∃ x t, s.reg x l t}

/-- The system restricted to issued marks. -/
def restrict (s : System) : System := ⟨s.Ω, issued s, fun x l t => s.reg x l.1 t⟩

theorem restrict_reg (s : System) (x : s.Ω) (l : issued s) (t : Nat) :
    (restrict s).reg x l t ↔ s.reg x l.1 t := Iff.rfl

theorem restrict_lift (s : System) {x : s.Ω} {l : s.Λ} {t : Nat} (h : s.reg x l t) :
    ∃ l' : issued s, l'.1 = l ∧ (restrict s).reg x l' t := ⟨⟨l, x, t, h⟩, rfl, h⟩

theorem restrict_O (s : System) : CondO (restrict s) ↔ CondO s := Iff.rfl

theorem restrict_R (s : System) (t : Nat) : RAt (restrict s) t ↔ RAt s t := by
  constructor
  · intro h x y l hx hy
    exact h x y ⟨l, x, t, hx⟩ hx hy
  · intro h x y l hx hy
    exact h x y l.1 hx hy

theorem restrict_C (s : System) (t : Nat) : CAt (restrict s) t ↔ CAt s t := by
  constructor
  · intro h x l m hl hm
    exact congrArg Subtype.val (h x ⟨l, x, t, hl⟩ ⟨m, x, t, hm⟩ hl hm)
  · intro h x l m hl hm
    exact Subtype.ext (h x l.1 m.1 hl hm)

theorem restrict_F (s : System) (t : Nat) : FAt (restrict s) t ↔ FAt s t := by
  constructor
  · intro h x
    obtain ⟨l, hl⟩ := h x
    exact ⟨l.1, hl⟩
  · intro h x
    obtain ⟨l, hl⟩ := h x
    exact ⟨⟨l, x, t, hl⟩, hl⟩

theorem restrict_S (s : System) (t : Nat) : SAt (restrict s) t ↔ SAt s t := by
  constructor
  · intro h x l hl
    exact h x ⟨l, x, t, hl⟩ hl
  · intro h x l hl
    exact h x l.1 hl

theorem restrict_A (s : System) (t : Nat) : AAt (restrict s) t ↔ AAt s t := by
  classical
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L.map Subtype.val, fun x l hl => List.mem_map.2 ⟨⟨l, x, t, hl⟩, hL x _ hl, rfl⟩⟩
  · rintro ⟨L, hL⟩
    refine ⟨L.filterMap (fun l => if h : l ∈ issued s then some ⟨l, h⟩ else none),
      fun x (l : issued s) hl => List.mem_filterMap.2 ⟨l.1, hL x l.1 hl, by rw [dif_pos l.2]⟩⟩

/-- At a completion replay, κ is a bijection from possibilities onto issued marks. -/
theorem reentry_at_completion (s : System) (hS : Always (SAt s)) (hC : Always (CAt s))
    (hR : Always (RAt s)) (N : Nat) (hF : FAt s N) :
    ∃ κ : s.Ω → issued s, Function.Bijective κ ∧ ∀ x, s.reg x (κ x).1 N := by
  have hF' := hF
  choose l hl using hF'
  refine ⟨fun x => ⟨l x, x, N, hl x⟩, ⟨fun a b hab => ?_, ?_⟩, hl⟩
  · have h : l a = l b := congrArg Subtype.val hab
    exact hR N a b (l a) (hl a) (h ▸ hl b)
  · rintro ⟨m, x, t, hm⟩
    have hN : s.reg x m N := by
      rcases le_total t N with h | h
      · exact state_monotone s hS h (show (x, m) ∈ state s t from hm)
      · have := completion_fixed_point s hS hC N hF t h
        have hmem : (x, m) ∈ state s t := hm
        rw [this] at hmem
        exact hmem
    exact ⟨x, Subtype.ext (hC N x (l x) m (hl x) hN)⟩

/-- Re-entry exists at completion: ρ = κ⁻¹. -/
theorem reentry_exists (s : System) (hS : Always (SAt s)) (hC : Always (CAt s))
    (hR : Always (RAt s)) (N : Nat) (hF : FAt s N) :
    ∃ (κ : s.Ω → issued s) (ρ : issued s → s.Ω),
      (∀ x, ρ (κ x) = x) ∧ (∀ l, κ (ρ l) = l) ∧ ∀ x, s.reg x (κ x).1 N := by
  obtain ⟨κ, hb, hreg⟩ := reentry_at_completion s hS hC hR N hF
  let e := Equiv.ofBijective κ hb
  exact ⟨κ, e.symm, e.symm_apply_apply, e.apply_symm_apply, hreg⟩

/-- A left inverse of a surjective κ is unique. -/
theorem reentry_unique {Ω Λ : Type} (κ : Ω → Λ) (hκ : Function.Surjective κ)
    (ρ ρ' : Λ → Ω) (h : ∀ x, ρ (κ x) = x) (h' : ∀ x, ρ' (κ x) = x) : ρ = ρ' := by
  funext l
  obtain ⟨x, rfl⟩ := hκ l
  rw [h, h']

/-- At completion, possibilities and issued marks are equinumerous. -/
theorem card_eq_at_completion (s : System) (hS : Always (SAt s)) (hC : Always (CAt s))
    (hR : Always (RAt s)) (N : Nat) (hF : FAt s N) : Nat.card s.Ω = Nat.card (issued s) := by
  obtain ⟨κ, hb, -⟩ := reentry_at_completion s hS hC hR N hF
  exact Nat.card_eq_of_bijective κ hb

end ToE.ReentryDerived
