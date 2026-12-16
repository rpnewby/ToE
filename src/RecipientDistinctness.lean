import PhysicalDistinctness

/-!
# Distinctness by joint recipient: which conditions are physical (G03)

`PhysicalDistinctness` identifies systems that are isomorphic once never-registered marks are
removed. G03's coarser criterion identifies systems by their joint recipient: possibilities with
the same record (they register the same marks at the same replays) cannot be told apart by any
replay, so they are one possibility of the recipient. `collapse` takes that quotient, and two
systems are *recipient-equivalent* when their collapses are physically equivalent.

* `reg_collapse`: a class registers exactly what its members register.
* `holds_collapse`: conditions A, C, F and S hold for the collapse iff they hold for the system,
  so `holds_recipientEquiv`: recipient-equivalent systems agree on A, C, F and S.
* `O_not_recipient`: a system with two unregistering possibilities satisfies O and is
  recipient-equivalent to a one-possibility system, which does not.
* `R_not_recipient`: a system with two possibilities registering the same mark at every replay
  fails R and is recipient-equivalent to a one-possibility system, which satisfies it.

Classification for G03: impossibility result and exact descent. Under the joint-recipient
criterion, four of the six conditions are physical (they descend to recipient classes) and two,
O and R, are not: each distinguishes systems that no replay distinguishes. O and R are statements
about possibilities that leave the same record, so the 64 condition classes do not descend to
recipient classes, while the 16 classes cut out by A, C, F and S alone do (`holds_recipientEquiv`).
-/

namespace ToE.RecipientDistinctness

open ToE.SixConditions ToE.ConditionSubsets ToE.PhysicalDistinctness

/-- Two possibilities have the same record. -/
def RecEq (s : System) (x y : s.Ω) : Prop := ∀ l t, s.reg x l t ↔ s.reg y l t

/-- Same record is an equivalence. -/
def recSetoid (s : System) : Setoid s.Ω :=
  ⟨RecEq s, ⟨fun _ _ _ => Iff.rfl, fun h l t => (h l t).symm,
    fun h₁ h₂ l t => (h₁ l t).trans (h₂ l t)⟩⟩

/-- The joint recipient: possibilities up to their record. -/
def collapse (s : System) : System :=
  ⟨Quotient (recSetoid s), s.Λ, fun q l t =>
    Quotient.liftOn q (fun x => s.reg x l t) (fun _ _ h => propext (h l t))⟩

/-- Recipient equivalence: the collapses are physically equivalent. -/
def RecipientEquiv (s s' : System) : Prop := PhysEquiv (collapse s) (collapse s')

theorem reg_collapse (s : System) (x : s.Ω) (l : s.Λ) (t : ℕ) :
    (collapse s).reg (Quotient.mk (recSetoid s) x) l t ↔ s.reg x l t := Iff.rfl

/-- **A, C, F and S survive the collapse.** -/
theorem holds_collapse (s : System) {X : Cond} (hX : X ≠ .O ∧ X ≠ .R) :
    Holds X (collapse s) ↔ Holds X s := by
  obtain ⟨hO, hR⟩ := hX
  cases X
  · exact absurd rfl hO
  · exact absurd rfl hR
  · refine ev_congr fun t => ⟨fun ⟨L, hL⟩ => ⟨L, fun x l hx => hL (Quotient.mk (recSetoid s) x) l hx⟩,
      fun ⟨L, hL⟩ => ⟨L, fun q l hq => ?_⟩⟩
    induction q using Quotient.inductionOn with
    | h x => exact hL x l hq
  · refine ev_congr fun t => ⟨fun h x l m hl hm => h (Quotient.mk (recSetoid s) x) l m hl hm, fun h q l m hl hm => ?_⟩
    induction q using Quotient.inductionOn with
    | h x => exact h x l m hl hm
  · refine ev_congr fun t => ⟨fun h x => h (Quotient.mk (recSetoid s) x), fun h q => ?_⟩
    induction q using Quotient.inductionOn with
    | h x => exact h x
  · refine ev_congr fun t => ⟨fun h x l hx => h (Quotient.mk (recSetoid s) x) l hx, fun h q l hq => ?_⟩
    induction q using Quotient.inductionOn with
    | h x => exact h x l hq

/-- **Recipient-equivalent systems agree on A, C, F and S.** -/
theorem holds_recipientEquiv {s s' : System} (h : RecipientEquiv s s') {X : Cond}
    (hX : X ≠ .O ∧ X ≠ .R) : Holds X s ↔ Holds X s' := by
  rw [← holds_collapse s hX, holds_physEquiv h X, holds_collapse s' hX]

/-- A system whose possibilities all share one record has a subsingleton recipient. -/
theorem subsingleton_of_recEq (s : System) (h : ∀ x y, RecEq s x y) :
    Subsingleton (collapse s).Ω :=
  ⟨fun a b => by
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y => exact Quotient.sound (h x y)⟩

/-- Two systems whose recipients are single points, with the same marks and the same
registration, are recipient-equivalent. -/
theorem recipientEquiv_of_points {s s' : System} (x₀ : s.Ω) (y₀ : s'.Ω)
    (hs : ∀ x y, RecEq s x y) (hs' : ∀ x y, RecEq s' x y) (eΛ : s.Λ ≃ s'.Λ)
    (hreg : ∀ l t, s.reg x₀ l t ↔ s'.reg y₀ (eΛ l) t) : RecipientEquiv s s' := by
  have := subsingleton_of_recEq s hs
  have := subsingleton_of_recEq s' hs'
  have hreg' : ∀ (q : (collapse s).Ω) (q' : (collapse s').Ω) l t,
      (collapse s).reg q l t ↔ (collapse s').reg q' (eΛ l) t := by
    intro q q' l t
    rw [Subsingleton.elim q (Quotient.mk _ x₀), Subsingleton.elim q' (Quotient.mk _ y₀)]
    exact hreg l t
  have hu : ∀ l, Used (collapse s) l ↔ Used (collapse s') (eΛ l) := fun l =>
    ⟨fun ⟨q, t, h⟩ => ⟨Quotient.mk _ y₀, t, (hreg' q _ l t).1 h⟩,
      fun ⟨q', t, h⟩ => ⟨Quotient.mk _ x₀, t, (hreg' _ q' l t).2 h⟩⟩
  exact ⟨⟨@equivOfSubsingletonOfSubsingleton (trim (collapse s)).Ω (trim (collapse s')).Ω
      (subsingleton_of_recEq s hs) (subsingleton_of_recEq s' hs') (fun _ => Quotient.mk _ y₀)
      (fun _ => Quotient.mk _ x₀), eΛ.subtypeEquiv hu, fun q l t => hreg' q (Quotient.mk _ y₀) l.1 t⟩⟩

/-- Two possibilities, no marks. -/
def twoSilent : System := ⟨Bool, Empty, fun _ _ _ => False⟩
/-- One possibility, no marks. -/
def oneSilent : System := ⟨Unit, Empty, fun _ _ _ => False⟩

/-- **O is not physical under the joint-recipient criterion.** -/
theorem O_not_recipient :
    RecipientEquiv twoSilent oneSilent ∧ Holds .O twoSilent ∧ ¬ Holds .O oneSilent :=
  ⟨recipientEquiv_of_points (s := twoSilent) (s' := oneSilent) false ()
      (fun _ _ l => l.elim) (fun _ _ l => l.elim) (Equiv.refl Empty) (fun l => l.elim),
    ⟨false, true, Bool.false_ne_true⟩, fun ⟨_, _, h⟩ => h rfl⟩

/-- Two possibilities, both registering the one mark at every replay. -/
def twoShared : System := ⟨Bool, Unit, fun _ _ _ => True⟩
/-- One possibility registering the one mark at every replay. -/
def oneShared : System := ⟨Unit, Unit, fun _ _ _ => True⟩

/-- **R is not physical under the joint-recipient criterion.** -/
theorem R_not_recipient :
    RecipientEquiv twoShared oneShared ∧ ¬ Holds .R twoShared ∧ Holds .R oneShared := by
  refine ⟨recipientEquiv_of_points (s := twoShared) (s' := oneShared) false ()
      (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) (Equiv.refl Unit) (fun _ _ => Iff.rfl),
    fun ⟨N, h⟩ => Bool.false_ne_true (h N le_rfl false true () trivial trivial),
    ⟨0, fun _ _ _ _ _ _ _ => rfl⟩⟩

end ToE.RecipientDistinctness
