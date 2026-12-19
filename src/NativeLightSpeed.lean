import CausalBirthOrder
import SingleRuler

/-!
# c from the native causal order and the single ruler (GEO-5)

`CausalBirthOrder` puts the causal distinction in the birth order of the history. A speed is a
rate of distinctions per replay. This file proves the two native facts about such a rate.

## A limiting speed is a constant exactly under one ruler

Under the bridge a quantity of mass dimension `d` is registered at replay `t` as `g 2^(-d t)`
(`Bridge.couplingReg`), and it persists exactly when `d = 0` (`Bridge.persistence_iff_marginal`).
A speed is a length per time: if lengths carry dimension `dL` and times `dT`, a speed carries
`dL - dT`.
* `speed_persists_iff`: a nonzero speed persists across replays exactly when `dL = dT`, that is
  when space and time carry the same scaling dimension. (A zero speed persists for any dimensions.)
* `speed_constant`: then its registered value is the same number at every replay.
So a limiting speed is a dimensionless constant exactly when there is one ruler (the Single
Ruler law, `SingleRuler`), and it is a conversion between two readings of that ruler, not a free
dimensionful parameter.

## The birth rate is bounded by the small change, not fixed by the six

* `born_count_le`: if at most `b` possibilities are born at the first replay and at most `b` new
  ones at each later replay (the small change Δ₀), then at most `b (t + 1)` are born by replay
  `t`. The birth order advances at most `b` distinctions per replay.
* `born_count_minimal`: if at most one possibility is born per replay, at most `t + 1` are born by
  replay `t`; `stagger_rate` shows the bound is attained. The cap of one birth per replay is an
  assumption: the six do not impose it (a model of the six can have two births at replay 0), so a
  native limiting value of 1 is not derived here. It follows only if the small change Δ₀ is taken
  to be one distinction per replay.

Not shown here: that the birth rate is the propagation speed of physical signals. That needs
space, which the six do not give (`SixNoSpace`), and the metric bridge (GEO-3).
Classification: derivation of the dimension condition, conditional on the bridge's scale
registration; a conditional bound on the birth rate. The unit cap and the physical identification
stay open.
-/

namespace ToE.NativeLightSpeed

open ToE.SixConditions ToE.CausalBirthOrder Classical
open Finset

/-! ## Dimension -/

/-- A speed `v` registered by scale, with length dimension `dL` and time dimension `dT`. -/
abbrev speedReg (v : ℚ) (dL dT : ℤ) : System := ToE.Bridge.couplingReg v (dL - dT)

/-- **A limiting speed persists exactly when space and time share one ruler.** -/
theorem speed_persists_iff (v : ℚ) (hv : v ≠ 0) (dL dT : ℤ) :
    Always (SAt (speedReg v dL dT)) ↔ dL = dT := by
  rw [ToE.Bridge.persistence_iff_marginal v hv (dL - dT), sub_eq_zero]

/-- With one ruler the registered speed is the same number at every replay. -/
theorem speed_constant (v : ℚ) (d : ℤ) (t : ℕ) (w : ℚ) :
    (speedReg v d d).reg () w t ↔ w = v := by
  show w = v * (2 : ℚ) ^ (-((d - d) * (t : ℤ))) ↔ w = v
  simp

/-! ## Native value -/

variable (s : System) [Fintype s.Ω]

/-- The possibilities born by replay `t`. -/
noncomputable def bornSet (t : ℕ) : Finset s.Ω := univ.filter fun x => BornBy s x t

theorem bornSet_mono (t : ℕ) : bornSet s t ⊆ bornSet s (t + 1) := by
  intro x hx
  simp only [bornSet, mem_filter, mem_univ, true_and] at hx ⊢
  exact bornBy_mono (Nat.le_succ t) hx

/-- **The birth order advances at most `b` distinctions per replay.** -/
theorem born_count_le (b : ℕ) (h0 : (bornSet s 0).card ≤ b)
    (hstep : ∀ t, (bornSet s (t + 1) \ bornSet s t).card ≤ b) (t : ℕ) :
    (bornSet s t).card ≤ b * (t + 1) := by
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    calc (bornSet s (t + 1)).card
        ≤ (bornSet s (t + 1) \ bornSet s t).card + (bornSet s t).card :=
          card_le_card_sdiff_add_card
      _ ≤ b + b * (t + 1) := Nat.add_le_add (hstep t) ih
      _ = b * (t + 1 + 1) := by ring

/-- **One distinction per replay.** With the minimal small change the native maximal rate is one
distinction per replay. -/
theorem born_count_minimal (h0 : (bornSet s 0).card ≤ 1)
    (hstep : ∀ t, (bornSet s (t + 1) \ bornSet s t).card ≤ 1) (t : ℕ) :
    (bornSet s t).card ≤ t + 1 := by
  simpa using born_count_le s 1 h0 hstep t

theorem mem_bornSet (t : ℕ) (x : s.Ω) : x ∈ bornSet s t ↔ BornBy s x t := by
  simp [bornSet]

/-- The minimal rate is realised: in the two-possibility model of `CausalBirthOrder` one
possibility is born at each of the first two replays. -/
theorem stagger_rate : (bornSet stagger 0).card = 1 ∧ (bornSet stagger 1).card = 2 := by
  have h0 : bornSet stagger 0 = {false} := by
    ext x
    rw [mem_bornSet, mem_singleton]
    constructor
    · rintro ⟨u, hu, l, -, h⟩
      rcases h with h | h
      · exact h
      · omega
    · rintro rfl
      exact ⟨0, le_rfl, false, rfl, Or.inl rfl⟩
  have h1 : bornSet stagger 1 = univ :=
    eq_univ_of_forall fun x => (mem_bornSet _ _ _).2 ⟨1, le_rfl, x, rfl, Or.inr le_rfl⟩
  rw [h0, h1, card_singleton, card_univ]
  exact ⟨rfl, rfl⟩

end ToE.NativeLightSpeed
