import Mathlib
import FutureQuotient

/-!
# Composition of future-sufficient representations (G02)

`FutureQuotient` and `FutureSufficient` treat one step `f` with one readout `r`: the future
quotient is the coarsest step-compatible refinement of the readout, and it is terminal among
future-sufficient representations. This file asks what happens when several operations act on
the same states and are combined.

A family of operations `F : ι → X → X` acts by words: `run F w` applies the letters of `w` in
order. Two states are *jointly equivalent* when every word gives them the same readout.

## Results

* `jointEquiv_step`, `jointEquiv_readout`, `le_jointEquiv`, `jointEquiv_iff_exists_congr`: joint
  equivalence is the coarsest relation that is a congruence for every operation and refines the
  readout (Myhill–Nerode for several letters).
* `jointEquiv_le_each`: it refines every single operation's future quotient, so it refines their
  meet `meetEquiv`. The meet is all that the separately sufficient quotients know together.
* `JointRep.sufficient`: one representation that intertwines every operation at once is jointly
  sufficient. This is the positive composition result.
* **Composition criterion** `meet_sufficient_iff`: the separately sufficient quotients remain
  sufficient under combined operations (meet = joint) exactly when every operation carries
  meet-equivalent states to states that are future-equivalent for every operation. Equivalently
  (`toFactors_injective_iff`) the canonical map from the joint recipient to the product of the
  separate recipients is injective.
* `sufficient_of_crossCompatible`: a sufficient condition, that every operation preserves every
  other operation's future equivalence.
* **Emergence** `combined_emergence`: on four states, two operations whose separate future
  quotients agree on two states, while a combined word separates them. The canonical map from the
  joint recipient to the product of the separate recipients identifies two joint classes
  (`emergence_not_injective`). Some other injection into that product can still exist: here the
  joint recipient has four classes and the product six.
* `commuting_not_sufficient`: commuting operations do not suffice. On `Fin 3 × Fin 3` the two
  commuting translations give the same counterexample.

Nothing here is physical. "Operation", "readout" and "state" are the bare dynamical data of
`FutureQuotient`.
-/

namespace ToE.Composition

open Function ToE.FutureQuotient

section General

variable {ι X O : Type*} (F : ι → X → X) (r : X → O)

/-- Apply a word of operations, head first. -/
def run : List ι → X → X
  | [], x => x
  | i :: w, x => run w (F i x)

theorem run_nil (x : X) : run F [] x = x := rfl

theorem run_cons (i : ι) (w : List ι) (x : X) : run F (i :: w) x = run F w (F i x) := rfl

/-- A word made of one letter is that operation's iterate. -/
theorem run_replicate (i : ι) (n : ℕ) (x : X) :
    run F (List.replicate n i) x = (F i)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    show run F (List.replicate n i) (F i x) = _
    rw [ih, iterate_succ_apply]

/-- Joint equivalence: no combined word tells the states apart. -/
def jointEquiv (x y : X) : Prop := ∀ w : List ι, r (run F w x) = r (run F w y)

theorem jointEquiv_equivalence : Equivalence (jointEquiv F r) :=
  ⟨fun _ _ => rfl, fun h w => (h w).symm, fun h₁ h₂ w => (h₁ w).trans (h₂ w)⟩

variable {F r}

theorem jointEquiv_step {x y : X} (h : jointEquiv F r x y) (i : ι) :
    jointEquiv F r (F i x) (F i y) := fun w => h (i :: w)

theorem jointEquiv_readout {x y : X} (h : jointEquiv F r x y) : r x = r y := h []

variable (F r)

/-- Myhill–Nerode for several operations: every relation that is a congruence for each operation
and refines the readout lies inside joint equivalence. -/
theorem le_jointEquiv (c : X → X → Prop) (hc : ∀ i x y, c x y → c (F i x) (F i y))
    (hr : ∀ x y, c x y → r x = r y) {x y : X} (h : c x y) : jointEquiv F r x y := by
  intro w
  induction w generalizing x y with
  | nil => exact hr x y h
  | cons i w ih => exact ih (hc i x y h)

theorem jointEquiv_iff_exists_congr (x y : X) :
    jointEquiv F r x y ↔ ∃ c : X → X → Prop, (∀ i a b, c a b → c (F i a) (F i b)) ∧
      (∀ a b, c a b → r a = r b) ∧ c x y :=
  ⟨fun h => ⟨jointEquiv F r, fun _ _ _ hab => jointEquiv_step hab _,
      fun _ _ => jointEquiv_readout, h⟩,
    fun ⟨c, hc, hr, h⟩ => le_jointEquiv F r c hc hr h⟩

variable {F r}

/-- Joint equivalence refines every single operation's future equivalence. -/
theorem jointEquiv_le_each {x y : X} (h : jointEquiv F r x y) (i : ι) :
    futureEquiv (F i) r x y := fun n => by
  rw [← run_replicate, ← run_replicate]
  exact h _

variable (F r)

/-- What the separately sufficient quotients know together: their meet. -/
def meetEquiv (x y : X) : Prop := ∀ i, futureEquiv (F i) r x y

theorem jointEquiv_le_meet {x y : X} (h : jointEquiv F r x y) : meetEquiv F r x y :=
  fun i => jointEquiv_le_each h i

/-- **Composition criterion.** With at least one operation, the meet of the separate future
quotients is jointly sufficient iff every operation carries meet-equivalent states to states that
are future-equivalent for every operation. -/
theorem meet_sufficient_iff [Nonempty ι] :
    (∀ x y, meetEquiv F r x y → jointEquiv F r x y) ↔
      ∀ i j x y, meetEquiv F r x y → futureEquiv (F j) r (F i x) (F i y) := by
  constructor
  · intro h i j x y hm
    exact jointEquiv_le_each (jointEquiv_step (h x y hm) i) j
  · intro h x y hm
    exact le_jointEquiv F r (meetEquiv F r) (fun i a b hab j => h i j a b hab)
      (fun a b hab => futureEquiv_readout _ r (hab (Classical.arbitrary ι))) hm

/-- Under the criterion, joint equivalence is the meet. -/
theorem jointEquiv_iff_meet [Nonempty ι]
    (h : ∀ i j x y, meetEquiv F r x y → futureEquiv (F j) r (F i x) (F i y)) (x y : X) :
    jointEquiv F r x y ↔ meetEquiv F r x y :=
  ⟨jointEquiv_le_meet F r, (meet_sufficient_iff F r).2 h x y⟩

/-- Cross-compatibility: every operation preserves every operation's future equivalence. -/
def CrossCompatible : Prop :=
  ∀ i j x y, futureEquiv (F j) r x y → futureEquiv (F j) r (F i x) (F i y)

/-- A sufficient condition for composition. -/
theorem sufficient_of_crossCompatible [Nonempty ι] (h : CrossCompatible F r) (x y : X)
    (hm : meetEquiv F r x y) : jointEquiv F r x y :=
  (meet_sufficient_iff F r).2 (fun i j a b hab => h i j a b (hab j)) x y hm

/-- A joint representation: one map intertwining every operation and the readout. -/
structure JointRep {Y : Type*} (G : ι → Y → Y) (s : Y → O) (π : X → Y) : Prop where
  step : ∀ i x, π (F i x) = G i (π x)
  readout : ∀ x, s (π x) = r x

/-- **Positive composition.** A joint representation is jointly sufficient. -/
theorem JointRep.sufficient {Y : Type*} {G : ι → Y → Y} {s : Y → O} {π : X → Y}
    (h : JointRep F r G s π) {x y : X} (hxy : π x = π y) : jointEquiv F r x y :=
  le_jointEquiv F r (fun a b => π a = π b)
    (fun i a b hab => by rw [h.step, h.step, hab])
    (fun a b hab => by rw [← h.readout, ← h.readout, hab]) hxy

/-! ### The joint recipient and the separate recipients -/

/-- The joint setoid. -/
def jointSetoid : Setoid X := ⟨jointEquiv F r, jointEquiv_equivalence F r⟩

/-- The joint recipient: the space of futures distinguishable by combined operations. -/
def JointRecipient : Type _ := Quotient (jointSetoid F r)

/-- The class of a state in the joint recipient. -/
def JointRecipient.mk (x : X) : JointRecipient F r := Quotient.mk (jointSetoid F r) x

theorem JointRecipient.mk_eq_iff (x y : X) :
    JointRecipient.mk F r x = JointRecipient.mk F r y ↔ jointEquiv F r x y := Quotient.eq

/-- The canonical map to the product of the separate recipients. -/
def toFactors : JointRecipient F r → ∀ i, Recipient (F i) r :=
  Quotient.lift (fun x i => Recipient.mk (F i) r x)
    (fun _ _ h => funext fun i => (Recipient.mk_eq_iff _ r _ _).2 (jointEquiv_le_each h i))

theorem toFactors_mk (x : X) :
    toFactors F r (JointRecipient.mk F r x) = fun i => Recipient.mk (F i) r x := rfl

theorem toFactors_eq_iff (x y : X) :
    toFactors F r (JointRecipient.mk F r x) = toFactors F r (JointRecipient.mk F r y) ↔
      meetEquiv F r x y := by
  rw [toFactors_mk, toFactors_mk, funext_iff]
  exact forall_congr' fun i => Recipient.mk_eq_iff _ r x y

theorem toFactors_injective_iff_sufficient :
    Injective (toFactors F r) ↔ ∀ x y, meetEquiv F r x y → jointEquiv F r x y := by
  constructor
  · intro h x y hm
    exact (JointRecipient.mk_eq_iff F r x y).1 (h ((toFactors_eq_iff F r x y).2 hm))
  · intro h q q' hq
    induction q using Quotient.ind
    induction q' using Quotient.ind
    exact (JointRecipient.mk_eq_iff F r _ _).2 (h _ _ ((toFactors_eq_iff F r _ _).1 hq))

/-- **The emergence criterion.** The canonical map from the joint recipient to the product of
the separate recipients is injective exactly when the composition criterion holds; otherwise
combined operations separate states that every separate recipient identifies. -/
theorem toFactors_injective_iff [Nonempty ι] :
    Injective (toFactors F r) ↔
      ∀ i j x y, meetEquiv F r x y → futureEquiv (F j) r (F i x) (F i y) :=
  (toFactors_injective_iff_sufficient F r).trans (meet_sufficient_iff F r)

end General

/-! ## Emergence: a four-state counterexample -/

section Emergence

/-- `false` moves 0 to 1; `true` moves 1 to 3. Everything else stays. -/
def ops : Bool → Fin 4 → Fin 4
  | false => ![1, 1, 2, 3]
  | true => ![0, 3, 2, 3]

/-- The readout sees only state 3. -/
def obs (x : Fin 4) : Bool := decide (x = 3)

theorem ops_false_future : futureEquiv (ops false) obs 0 2 :=
  le_futureEquiv _ obs (fun a b => a ≠ 3 ∧ b ≠ 3) (by decide) (by decide) (by decide)

theorem ops_true_future : futureEquiv (ops true) obs 0 2 :=
  le_futureEquiv _ obs (fun a b => (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2)) (by decide) (by decide)
    (by decide)

/-- **Emergence.** States 0 and 2 are future-equivalent for each operation separately, but the
combined word `false, true` separates them. -/
theorem combined_emergence :
    meetEquiv ops obs 0 2 ∧ ¬ jointEquiv ops obs 0 2 := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · cases i
    · exact ops_false_future
    · exact ops_true_future
  · have := h [false, true]
    exact absurd this (by decide)

/-- So the separate quotients are not jointly sufficient, and the canonical map to their product
is not injective. (It concerns the canonical map only: an arbitrary injection may exist.) -/
theorem emergence_not_injective : ¬ Injective (toFactors ops obs) := fun h =>
  combined_emergence.2 ((toFactors_injective_iff_sufficient ops obs).1 h 0 2 combined_emergence.1)

/-- The four-state operations fail cross-compatibility. -/
theorem emergence_not_crossCompatible : ¬ CrossCompatible ops obs := fun h =>
  combined_emergence.2 (sufficient_of_crossCompatible ops obs h 0 2 combined_emergence.1)

end Emergence

/-! ## Commuting operations are not enough -/

section Commuting

/-- Two commuting translations of the 3 × 3 torus. -/
def shifts : Bool → Fin 3 × Fin 3 → Fin 3 × Fin 3
  | false => fun p => (p.1 + 1, p.2)
  | true => fun p => (p.1, p.2 + 1)

/-- The readout sees only the point (1, 1). -/
def spot (p : Fin 3 × Fin 3) : Bool := decide (p = (1, 1))

theorem shifts_commute : ∀ p, shifts false (shifts true p) = shifts true (shifts false p) := by
  decide

theorem shifts_false_future : futureEquiv (shifts false) spot (0, 0) (0, 2) :=
  le_futureEquiv _ spot (fun a b => a.2 ≠ 1 ∧ b.2 ≠ 1) (by decide) (by decide) (by decide)

theorem shifts_true_future : futureEquiv (shifts true) spot (0, 0) (0, 2) :=
  le_futureEquiv _ spot (fun a b => a.1 ≠ 1 ∧ b.1 ≠ 1) (by decide) (by decide) (by decide)

/-- **Commuting is not sufficient.** The translations commute, (0, 0) and (0, 2) are
future-equivalent for each, and the combined word separates them. -/
theorem commuting_not_sufficient :
    (∀ p, shifts false (shifts true p) = shifts true (shifts false p)) ∧
      meetEquiv shifts spot (0, 0) (0, 2) ∧ ¬ jointEquiv shifts spot (0, 0) (0, 2) := by
  refine ⟨shifts_commute, fun i => ?_, fun h => ?_⟩
  · cases i
    · exact shifts_false_future
    · exact shifts_true_future
  · have := h [false, true]
    exact absurd this (by decide)

end Commuting

end ToE.Composition
