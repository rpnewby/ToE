import SixNoCausalOrder
import BurdenFamily
import NullAndO

/-!
# Causal distinction is the birth order of the history (GEO-1, G03)

`SixNoCausalOrder` shows the six fix no causal order: every asymmetric relation on possibilities
invariant under the eventual self-equivalences of a model is empty. This file finds where a causal
distinction does live: in the history before settling, as the order in which possibilities are
first registered (Δ₀ adding its small changes, `KappaFormation`).

* `BornBy s x t`: `x` has been registered at some replay up to `t`. `Before s x y`: at some
  replay `x` has been registered and `y` has not.
* `before_asymm`, `before_irrefl`, `before_trans`, `before_strictOrder`: `Before` is a strict
  partial order on possibilities, for every system.
* `bornBy_iff_reg`: under persistence S, "born by t" is "registered at t".
* `before_iso`: the order is carried exactly by every isomorphism of histories (`NullAndO.Iso`):
  it is a quantity of the record, not of how possibilities are named.
* `stagger_P`, `stagger_before`: a model of the six in which one possibility is registered a replay
  before the other, so the order is not empty.
* `birth_order_not_eventual`: in that model the order is not preserved by the eventual
  self-equivalences, as `SixNoCausalOrder` requires. The causal distinction survives every
  relabelling of the history and is erased exactly by passing to eventual behaviour.

Reading. A causal order between possibilities exists natively: it is the birth order of the
pre-completion history, fixed by the record and the replay order alone. The six, which constrain
only eventual behaviour, cannot see it. Classification: derivation and separation.
-/

namespace ToE.CausalBirthOrder

open ToE.SixConditions

/-- `x` has been registered at some replay up to `t`. -/
def BornBy (s : System) (x : s.Ω) (t : ℕ) : Prop := ∃ u ≤ t, ∃ l, s.reg x l u

/-- `x` is born strictly before `y`. -/
def Before (s : System) (x y : s.Ω) : Prop := ∃ t, BornBy s x t ∧ ¬ BornBy s y t

variable {s : System}

theorem bornBy_mono {x : s.Ω} {t u : ℕ} (h : t ≤ u) (hb : BornBy s x t) : BornBy s x u := by
  obtain ⟨v, hv, l, hl⟩ := hb
  exact ⟨v, hv.trans h, l, hl⟩

theorem before_asymm {x y : s.Ω} (h1 : Before s x y) (h2 : Before s y x) : False := by
  obtain ⟨t1, hx1, hy1⟩ := h1
  obtain ⟨t2, hy2, hx2⟩ := h2
  rcases le_total t1 t2 with h | h
  · exact hx2 (bornBy_mono h hx1)
  · exact hy1 (bornBy_mono h hy2)

theorem before_irrefl (x : s.Ω) : ¬ Before s x x := fun h => before_asymm h h

theorem before_trans {x y z : s.Ω} (h1 : Before s x y) (h2 : Before s y z) : Before s x z := by
  obtain ⟨t1, hx1, hy1⟩ := h1
  obtain ⟨t2, hy2, hz2⟩ := h2
  rcases le_total t2 t1 with h | h
  · exact absurd (bornBy_mono h hy2) hy1
  · exact ⟨t2, bornBy_mono h hx1, hz2⟩

/-- **Birth order is a strict partial order**, in every system. -/
theorem before_strictOrder (s : System) : IsStrictOrder s.Ω (Before s) where
  irrefl := before_irrefl
  trans := fun _ _ _ => before_trans

/-- Under persistence, "born by `t`" is "registered at `t`". -/
theorem bornBy_iff_reg (hS : Always (SAt s)) (x : s.Ω) (t : ℕ) :
    BornBy s x t ↔ ∃ l, s.reg x l t := by
  constructor
  · rintro ⟨u, hu, l, hl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
    exact ⟨l, ToE.BurdenFamily.persist_many s hS k x l hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨t, le_rfl, l, hl⟩

/-- **Birth order is carried by every isomorphism of histories.** -/
theorem before_iso {s s' : System} (e : ToE.NullAndO.Iso s s') (x y : s.Ω) :
    Before s x y ↔ Before s' (e.eΩ x) (e.eΩ y) := by
  have hb : ∀ z t, BornBy s z t ↔ BornBy s' (e.eΩ z) t := by
    intro z t
    constructor
    · rintro ⟨u, hu, l, hl⟩
      exact ⟨u, hu, e.eΛ l, (e.reg_iff z l u).1 hl⟩
    · rintro ⟨u, hu, l, hl⟩
      refine ⟨u, hu, e.eΛ.symm l, (e.reg_iff z _ u).2 ?_⟩
      rw [Equiv.apply_symm_apply]
      exact hl
  simp only [Before, hb]

/-! ## A model of the six with a nonempty birth order -/

/-- `false` is registered from replay 0, `true` from replay 1. -/
abbrev stagger : System where
  Ω := Bool
  Λ := Bool
  reg x l t := l = x ∧ (x = false ∨ 1 ≤ t)

theorem stagger_P : P stagger := by
  refine ⟨⟨true, false, by decide⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨1, ?_⟩, ⟨0, ?_⟩⟩
  · intro t _ x y l hx hy
    exact hx.1.symm.trans hy.1
  · intro t _
    exact ⟨[true, false], fun x l _ => by cases l <;> simp⟩
  · intro t _ x l m hl hm
    exact hl.1.trans hm.1.symm
  · intro t ht x
    exact ⟨x, rfl, Or.inr ht⟩
  · intro t _ x l h
    exact ⟨h.1, h.2.imp id fun h' => by omega⟩

theorem stagger_before : Before stagger false true := by
  refine ⟨0, ⟨0, le_rfl, false, rfl, Or.inl rfl⟩, ?_⟩
  rintro ⟨u, hu, l, -, h⟩
  rcases h with h | h
  · exact absurd h (by decide)
  · omega

/-- **The causal distinction is native to the history, not to the settled six.** The model
satisfies the six and has a nonempty birth order, which is therefore not preserved by its eventual
self-equivalences. -/
theorem birth_order_not_eventual :
    P stagger ∧ Before stagger false true ∧
      ¬ (∀ N (e : ToE.ConditionLattice.EvIsoAt stagger stagger N N) x y,
          Before stagger x y ↔ Before stagger (e.eΩ x) (e.eΩ y)) := by
  refine ⟨stagger_P, stagger_before, fun hinv => ?_⟩
  exact ToE.SixNoCausalOrder.no_invariant_asymm stagger_P (Before stagger) hinv
    (fun _ _ h h' => before_asymm h h') false true stagger_before

/-- In every model of the six, a nonempty birth order is never fixed by the eventual
self-equivalences. -/
theorem birth_order_invisible_to_six {s : System} (hP : P s) (x y : s.Ω) (h : Before s x y) :
    ¬ (∀ N (e : ToE.ConditionLattice.EvIsoAt s s N N) a b,
        Before s a b ↔ Before s (e.eΩ a) (e.eΩ b)) := fun hinv =>
  ToE.SixNoCausalOrder.no_invariant_asymm hP (Before s) hinv (fun _ _ h h' => before_asymm h h')
    x y h

end ToE.CausalBirthOrder
