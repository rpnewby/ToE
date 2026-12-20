import KTSO.Gate1RetainedDep
import KTSO.NativeProvenance

/-!
# Gate 1 generic specification under Rob's rulings of 20 December (10:25)

Conditional on those rulings, which are target specifications, not admitted GM
laws. Generic only: P17-specific development is paused. Not frozen.

* Observation (ruling 2): `FTrace` records available attempt labels, outcome
  and first-refusal labels, successors, and observed termination. It is
  defined independently of the equivalence.
* Equivalence (rulings 4 and 5): uniform dependent bisimulation `UBisim`
  with full-event attempt labels, matching fixed before outcomes.
* A7 (ruling 3): relational; a state with no available attempt is a
  legitimate terminal; refusal is always a recorded label; lawful re-entry
  has a nonempty successor relation (`reachedNonempty`). No requirement to
  continue indefinitely.
* A4 (ruling 1): burden read in the kernel's own `GM.Burden M X E` with its
  own componentwise order. Reached incomparability and its operational
  consequence are an explicit premise (`A4Premise`), not derived.
* A5: holds structurally because the native evaluator factors through the
  recipient (`a5_recipient_futures`). A6: needs a native recipient future
  observable that the generic pipeline does not supply; exposed as
  `A6Premise`.
-/

namespace KTSO.Gate1Spec
open GM.RetainedBurdenPipeline KTSO.Gate1RetainedDep KTSO.UniformDepBisim
open KTSO.Gate1Retained (label)

variable {S : Type} {A : S → Type} {K : Type}

/-! ## Observation, independent of the equivalence -/

/-- Finite observable futures: each entry is (attempt label, outcome label);
the flag records whether a legitimate terminal (no attempt) was observed. -/
inductive FTrace (C : DRContinuation S A K) : S → List (K × Option Transition) → Bool → Prop
  | stop (s : S) : FTrace C s [] false
  | term (s : S) (h : IsEmpty (A s)) : FTrace C s [] true
  | cons (s : S) (a : A s) (l : Option Transition) (s' : S) (w : List (K × Option Transition))
      (e : Bool) : step C s a l s' → FTrace C s' w e →
      FTrace C s ((C.attemptLabel s a, l) :: w) e

variable {T : Type} {B : T → Type}

/-- Equivalent states agree on termination. -/
theorem terminal_preserved {C : DRContinuation S A K} {D : DRContinuation T B K}
    {R : S → T → Prop} (h : UBisim C.attemptLabel D.attemptLabel (step C) (step D) R)
    {x y} (hr : R x y) (hx : IsEmpty (A x)) : IsEmpty (B y) := by
  constructor
  intro b
  obtain ⟨a, _, _⟩ := (h x y hr).2 b
  exact hx.false a

/-- Soundness of the equivalence for the independent observation: distinct
observable futures cannot be collapsed. -/
theorem ubisim_ftrace {C : DRContinuation S A K} {D : DRContinuation T B K}
    {R : S → T → Prop} (h : UBisim C.attemptLabel D.attemptLabel (step C) (step D) R) :
    ∀ x w e, FTrace C x w e → ∀ y, R x y → FTrace D y w e := by
  intro x w e ht
  induction ht with
  | stop s => intro y _; exact FTrace.stop y
  | term s hs => intro y hr; exact FTrace.term y (terminal_preserved h hr hs)
  | cons s a l s' w e hs _ ih =>
    intro y hr
    obtain ⟨b, hb, m, _⟩ := (h s y hr).1 a
    obtain ⟨y', hy, hr'⟩ := m l s' hs
    rw [← hb]
    exact FTrace.cons y b l y' w e hy (ih y' hr')

/-- Equivalence: related by some uniform dependent bisimulation. -/
def Equivalent (C : DRContinuation S A K) (s t : S) : Prop :=
  ∃ R, UBisim C.attemptLabel C.attemptLabel (step C) (step C) R ∧ R s t

theorem equivalent_refl (C : DRContinuation S A K) (s : S) : Equivalent C s s :=
  ⟨Eq, ubisim_refl C, rfl⟩

/-- Two attempts are equivalent when one matches the other, outcome for outcome,
up to `Equivalent` (r8: operational differences must survive equivalence). -/
def AttemptEquiv (C : DRContinuation S A K) (s : S) (a : A s) (t : S) (b : A t) : Prop :=
  Matches (step C) (step C) (Equivalent C) s a t b

/-! ## A7 fidelity conditions (ruling 3), stated as admissibility predicates -/

/-- Genesis encoding preserves the retained state and the attempted operation. -/
def GenesisFaithful (C : DRContinuation S A K) : Prop :=
  ∃ dec : C.P.Carrier .genesis → (Σ s, A s), ∀ x, dec (C.toGenesis x) = x

/-- Restart preserves what later lawful continuation needs: all successors of
one outcome are equivalent under a given equivalence `R`. A premise; P17
supplies a profile-level version through its future class. -/
def RestartFaithful (C : DRContinuation S A K) (R : S → S → Prop) : Prop :=
  ∀ o s₁ s₂, succ C o s₁ → succ C o s₂ → R s₁ s₂

/-- Ruling 3, case 1: a state with no available attempt is a legitimate
terminal and is observed as such. -/
theorem terminal_observed (C : DRContinuation S A K) (s : S) (h : IsEmpty (A s)) :
    FTrace C s [] true := FTrace.term s h

/-! ## A5: the evaluator factors through the recipient -/

/-- Two attempts whose runs reach the same native recipient have the same
outcome label and the same successor relation, hence the same observable
futures. This is a property of the native evaluator (everything after the
recipient is computed from it), not of the observation's definition. -/
theorem a5_recipient_futures (C : DRContinuation S A K) {s t : S} {a : A s} {b : A t}
    {r : C.P.Carrier .recipient}
    (h₁ : runObserved C.P (C.toGenesis ⟨s, a⟩) = .lawful r)
    (h₂ : runObserved C.P (C.toGenesis ⟨t, b⟩) = .lawful r) :
    ∀ l s', step C s a l s' ↔ step C t b l s' := by
  have h : outcome C s a = outcome C t b := by
    unfold outcome runObservedWithReentry
    rw [h₁, h₂]
  intro l s'
  simp only [step, h]

theorem a5_ftrace (C : DRContinuation S A K) {s t : S} {a : A s} {b : A t}
    {r : C.P.Carrier .recipient}
    (h₁ : runObserved C.P (C.toGenesis ⟨s, a⟩) = .lawful r)
    (h₂ : runObserved C.P (C.toGenesis ⟨t, b⟩) = .lawful r)
    {l s' w e} (hs : step C s a l s') (hw : FTrace C s' w e) :
    ∃ t', step C t b l t' ∧ FTrace C t' w e :=
  ⟨s', (a5_recipient_futures C h₁ h₂ l s').1 hs, hw⟩

/-! ## A6: exposed premise -/

/-- A6 needs a native observable future on recipients (`rf`) and a native law
that every successor of a lawful re-entry carries that future. The generic
pipeline supplies neither; P17 supplies one through its future class
(`P17Admissibility.p17_reborn_successors_futureEq`). -/
structure A6Premise (C : DRContinuation S A K) (O : Type) where
  rf : C.P.Carrier .recipient → O
  F : S → O
  /-- r7: the observable must be adequate, stated separately from the law:
  it is sound for and complete for equivalence. `O := Unit` fails `complete`
  unless all states are equivalent. -/
  sound : ∀ s t, Equivalent C s t → F s = F t
  complete : ∀ s t, F s = F t → Equivalent C s t
  law : ∀ r b s', C.P.step .reentry r = some b → C.ofReborn b s' → F s' = rf r

/-- Under the premise, lawful re-entry preserves the recipient's future: every
successor of every lawful run reaching recipient `r` carries `rf r`. -/
theorem a6_of_premise {C : DRContinuation S A K} {O : Type} (p : A6Premise C O)
    {s : S} {a : A s} {r} (hr : runObserved C.P (C.toGenesis ⟨s, a⟩) = .lawful r)
    {s'} (hs : step C s a none s') : p.F s' = p.rf r := by
  obtain ⟨b, hb, hb'⟩ := lawful_is_reentry C hs
  have hb2 : C.P.step .reentry r = some b := by
    unfold outcome runObservedWithReentry at hb
    rw [hr] at hb
    cases h : C.P.step .reentry r with
    | none => simp only [h] at hb; cases hb
    | some b' => simp only [h] at hb; cases hb; rfl
  exact p.law r b s' hb2 hb'

/-! ## A4: native burden type and order; realisation is a premise -/

/-- In the kernel's burden type, two independent strict components already
give incomparable burdens: dimensions and order are native. -/
theorem burden_incomparable {M X E : Type} [PartialOrder M] [PartialOrder X] [LE E]
    {m₁ m₂ : M} {x₁ x₂ : X} (e : E) (hm : m₁ < m₂) (hx : x₂ < x₁) :
    ¬ (⟨m₁, x₁, e⟩ : GM.Burden M X E) ≤ ⟨m₂, x₂, e⟩ ∧
      ¬ (⟨m₂, x₂, e⟩ : GM.Burden M X E) ≤ ⟨m₁, x₁, e⟩ := by
  constructor
  · intro h; exact lt_irrefl _ (lt_of_le_of_lt h.2.1 hx)
  · intro h; exact lt_irrefl _ (lt_of_lt_of_le hm h.1)

/-- The evaluator factors through the burden checkpoint: two runs that reach
the same checkpoint have the same complete outcome. -/
theorem burden_factor (P : Pipeline.{0}) {g₁ g₂ : P.Carrier .genesis} {b}
    (h₁ : KTSO.Gate1Retained.burdenAt P g₁ = some b)
    (h₂ : KTSO.Gate1Retained.burdenAt P g₂ = some b) :
    runObservedWithReentry P g₁ = runObservedWithReentry P g₂ := by
  unfold KTSO.Gate1Retained.burdenAt at h₁ h₂
  cases hd₁ : P.step .deltaZero g₁ with
  | none => simp [hd₁] at h₁
  | some d₁ =>
  cases hk₁ : P.step .kappa d₁ with
  | none => simp [hd₁, hk₁] at h₁
  | some k₁ =>
  have hb₁ : P.step .burden k₁ = some b := by simpa [hd₁, hk₁] using h₁
  cases hd₂ : P.step .deltaZero g₂ with
  | none => simp [hd₂] at h₂
  | some d₂ =>
  cases hk₂ : P.step .kappa d₂ with
  | none => simp [hd₂, hk₂] at h₂
  | some k₂ =>
  have hb₂ : P.step .burden k₂ = some b := by simpa [hd₂, hk₂] using h₂
  simp only [runObservedWithReentry, runObserved, hd₁, hk₁, hb₁, hd₂, hk₂, hb₂]

/-- A4 premise: reached checkpoints, read into the native burden type with its
native order, are incomparable, and the attempts that reached them behave
differently. The readout and its justification are supplied by the source;
reached non-scalarity is not derived from GM here. -/
structure A4Premise (C : DRContinuation S A K) (M X E : Type)
    [PartialOrder M] [PartialOrder X] [PartialOrder E] where
  read : C.P.Carrier .burden → GM.Burden M X E
  s₁ : S
  a₁ : A s₁
  s₂ : S
  a₂ : A s₂
  b₁ : C.P.Carrier .burden
  b₂ : C.P.Carrier .burden
  reached₁ : KTSO.Gate1Retained.burdenAt C.P (C.toGenesis ⟨s₁, a₁⟩) = some b₁
  reached₂ : KTSO.Gate1Retained.burdenAt C.P (C.toGenesis ⟨s₂, a₂⟩) = some b₂
  incomparable : ¬ read b₁ ≤ read b₂ ∧ ¬ read b₂ ≤ read b₁
  /-- r7/r8: the operational consequence is attached to the reaching attempts
  and survives equivalence (an inert distinction cannot supply it). -/
  differ : ¬ AttemptEquiv C s₁ a₁ s₂ a₂

/-- The behavioural difference in an A4 premise is carried by the burden
checkpoints themselves: had they coincided, the runs would agree. -/
theorem a4_difference_from_checkpoints {C : DRContinuation S A K} {M X E : Type}
    [PartialOrder M] [PartialOrder X] [PartialOrder E] (p : A4Premise C M X E) :
    p.b₁ ≠ p.b₂ := by
  intro h
  apply p.differ
  have h2 : KTSO.Gate1Retained.burdenAt C.P (C.toGenesis ⟨p.s₂, p.a₂⟩) = some p.b₁ := by
    rw [h]; exact p.reached₂
  have ho : outcome C p.s₁ p.a₁ = outcome C p.s₂ p.a₂ := burden_factor C.P p.reached₁ h2
  have hs : ∀ l s', step C p.s₁ p.a₁ l s' ↔ step C p.s₂ p.a₂ l s' := by
    intro l s'; simp only [step, ho]
  exact ⟨fun l s' h => ⟨s', (hs l s').1 h, equivalent_refl C s'⟩,
    fun l s' h => ⟨s', (hs l s').2 h, equivalent_refl C s'⟩⟩

/-! ## Inert extension N × G is equivalent to N -/

def extP (P : Pipeline.{0}) (G : Type) : Pipeline.{0} where
  Carrier s := P.Carrier s × G
  ktso := P.ktso
  axis := P.axis
  step t x := (P.step t x.1).map (fun y => (y, x.2))

theorem runObserved_ext (P : Pipeline.{0}) (G : Type) (g : P.Carrier .genesis) (γ : G) :
    runObserved (extP P G) (g, γ) =
      mapOutcome (fun f => ⟨f.1, (f.2, γ)⟩) (fun r => (r, γ)) (runObserved P g) := by
  unfold runObserved
  dsimp only [extP]
  cases P.step .deltaZero g with
  | none => rfl
  | some d =>
    dsimp only [Option.map_some]
    cases P.step .kappa d with
    | none => rfl
    | some k =>
      dsimp only [Option.map_some]
      cases P.step .burden k with
      | none => rfl
      | some b =>
        dsimp only [Option.map_some]
        cases P.step .upsilon b with
        | none => rfl
        | some u =>
          dsimp only [Option.map_some]
          cases P.step .tau u with
          | none => rfl
          | some t =>
            dsimp only [Option.map_some]
            cases P.step .sigma t with
            | none => rfl
            | some s =>
              dsimp only [Option.map_some]
              cases P.step .omega s with
              | none => rfl
              | some o =>
                dsimp only [Option.map_some]
                cases P.step .recipient o <;> rfl

theorem runObservedWithReentry_ext (P : Pipeline.{0}) (G : Type) (g : P.Carrier .genesis)
    (γ : G) :
    runObservedWithReentry (extP P G) (g, γ) =
      mapOutcome (fun f => ⟨f.1, (f.2, γ)⟩) (fun r => (r, γ)) (runObservedWithReentry P g) := by
  unfold runObservedWithReentry
  rw [runObserved_ext]
  cases runObserved P g with
  | unlawful f => rfl
  | lawful r =>
    dsimp only [mapOutcome, extP]
    cases P.step .reentry r <;> rfl

/-- The inert extension: G is carried unchanged and never read. -/
def inertExt (C : DRContinuation S A K) (G : Type) :
    DRContinuation (S × G) (fun x => A x.1) K where
  P := extP C.P G
  attemptLabel x a := C.attemptLabel x.1 a
  toGenesis x := (C.toGenesis ⟨x.1.1, x.2⟩, x.1.2)
  ofReborn b x' := C.ofReborn b.1 x'.1 ∧ x'.2 = b.2
  ofResidue t c x' := C.ofResidue t c.1 x'.1 ∧ x'.2 = c.2
  reachedNonempty := by
    intro x a
    obtain ⟨hl, hu⟩ := C.reachedNonempty x.1 a
    have he := runObservedWithReentry_ext C.P G (C.toGenesis ⟨x.1, a⟩) x.2
    refine ⟨fun b hb => ?_, fun f hf => ?_⟩
    · rw [hb] at he
      cases ho : runObservedWithReentry C.P (C.toGenesis ⟨x.1, a⟩) with
      | lawful b₀ =>
        rw [ho] at he
        cases he
        obtain ⟨s', hs⟩ := hl b₀ ho
        exact ⟨(s', x.2), hs, rfl⟩
      | unlawful f₀ => rw [ho] at he; cases he
    · rw [hf] at he
      cases ho : runObservedWithReentry C.P (C.toGenesis ⟨x.1, a⟩) with
      | lawful b₀ => rw [ho] at he; cases he
      | unlawful f₀ =>
        rw [ho] at he
        cases he
        obtain ⟨s', hs⟩ := hu f₀ ho
        exact ⟨(s', x.2), hs, rfl⟩

theorem step_inert (C : DRContinuation S A K) (G : Type) (x : S × G) (a : A x.1)
    (l : Option Transition) (x' : S × G) :
    step (inertExt C G) x a l x' ↔ step C x.1 a l x'.1 ∧ x'.2 = x.2 := by
  have he : outcome (inertExt C G) x a =
      mapOutcome (fun f => ⟨f.1, (f.2, x.2)⟩) (fun r => (r, x.2)) (outcome C x.1 a) :=
    runObservedWithReentry_ext C.P G _ x.2
  unfold step
  rw [he]
  cases outcome C x.1 a with
  | lawful b =>
    simp only [mapOutcome, label, succ, inertExt]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  | unlawful f =>
    simp only [mapOutcome, label, succ, inertExt]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

/-- Regression: an inert extension is equivalent to its base. -/
theorem inert_equiv (C : DRContinuation S A K) (G : Type) :
    UBisim (inertExt C G).attemptLabel C.attemptLabel (step (inertExt C G)) (step C)
      (fun x y => x.1 = y) := by
  intro x y hxy
  subst hxy
  refine ⟨fun a => ⟨a, rfl, fun l x' h => ?_, fun l y' h => ?_⟩,
    fun a => ⟨a, rfl, fun l x' h => ?_, fun l y' h => ?_⟩⟩
  · exact ⟨x'.1, ((step_inert C G x a l x').1 h).1, rfl⟩
  · exact ⟨(y', x.2), (step_inert C G x a l (y', x.2)).2 ⟨h, rfl⟩, rfl⟩
  · exact ⟨x'.1, ((step_inert C G x a l x').1 h).1, rfl⟩
  · exact ⟨(y', x.2), (step_inert C G x a l (y', x.2)).2 ⟨h, rfl⟩, rfl⟩

/-! ## A coordinate that affects lawful continuation is not removable -/

def gCarrier : Stage → Type
  | .genesis => Bool × Unit
  | _ => Bool

/-- Refuses at Δ₀ exactly when the retained Bool is true. -/
def gatePipe : Pipeline.{0} where
  Carrier := gCarrier
  ktso := GM.CanonicalExample.canonicalDag
  axis := GM.CanonicalExample.canonicalAxis
  step
    | .deltaZero, g => if g.1 then none else some g.1
    | .kappa, x => some x
    | .burden, x => some x
    | .upsilon, x => some x
    | .tau, x => some x
    | .sigma, x => some x
    | .omega, x => some x
    | .recipient, x => some x
    | .reentry, x => some x

def gateC : DRContinuation Bool (fun _ => Unit) Unit where
  P := gatePipe
  attemptLabel _ _ := ()
  toGenesis x := (x.1, ())
  ofReborn b s' := s' = b
  ofResidue _ _ _ := True
  reachedNonempty := fun _ _ => ⟨fun b _ => ⟨b, rfl⟩, fun _ _ => ⟨true, trivial⟩⟩

theorem gate_true : outcome gateC true () = .unlawful ⟨.deltaZero, (true, ())⟩ := rfl
theorem gate_false : outcome gateC false () = .lawful false := rfl

/-- Regression: states differing in a coordinate that changes the refusal
are never equivalent. -/
theorem gate_not_removable (R : Bool → Bool → Prop)
    (h : UBisim gateC.attemptLabel gateC.attemptLabel (step gateC) (step gateC) R) :
    ¬ R true false := by
  intro hr
  obtain ⟨b, _, m, _⟩ := (h true false hr).1 ()
  have hs : step gateC true () (some .deltaZero) true := by
    refine ⟨?_, ?_⟩
    · rw [gate_true]; rfl
    · rw [gate_true]; trivial
  obtain ⟨y', hy, _⟩ := m _ _ hs
  have hl := hy.1
  rw [gate_false] at hl
  cases hl

/-! ## Reconciliation with the functional retained-state equivalence -/

/-- A functional continuation as a dependent one with singleton successors and
constant attempts labelled by themselves. -/
def ofFunctional {S A : Type} (C : GM.NativeRetained.Continuation.{0} S A) :
    DRContinuation S (fun _ => A) A where
  P := C.P
  attemptLabel _ a := a
  toGenesis x := C.toGenesis (x.1, x.2)
  ofReborn b s' := s' = C.ofReborn b
  ofResidue t x s' := s' = C.ofResidue t x
  reachedNonempty := fun _ _ => ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩

theorem step_ofFunctional {S A : Type} (C : GM.NativeRetained.Continuation.{0} S A)
    (s : S) (a : A) (l : Option Transition) (s' : S) :
    step (ofFunctional C) s a l s' ↔ GM.NativeRetained.cycle C s a = (l, s') := by
  have ho : outcome (ofFunctional C) s a = runObservedWithReentry C.P (C.toGenesis (s, a)) :=
    rfl
  unfold step GM.NativeRetained.cycle
  rw [ho]
  cases runObservedWithReentry C.P (C.toGenesis (s, a)) with
  | lawful b =>
    simp only [label, succ, ofFunctional, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
  | unlawful f =>
    simp only [label, succ, ofFunctional, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩

/-- Exact relationship, part 1: functional retained-state equivalence is a
uniform bisimulation, so it implies relational equivalence. -/
theorem stateFutureEq_ubisim {S A : Type} (C : GM.NativeRetained.Continuation.{0} S A) :
    UBisim (ofFunctional C).attemptLabel (ofFunctional C).attemptLabel
      (step (ofFunctional C)) (step (ofFunctional C)) (GM.NativeRetained.StateFutureEq C) := by
  intro x y hxy
  have hc : GM.NativeRetained.cycle C x = GM.NativeRetained.cycle C y := by
    funext a
    have h1 := hxy [a]
    simp only [GM.NativeRetained.history, List.cons.injEq] at h1
    exact h1.1
  refine ⟨fun a => ⟨a, rfl, fun l x' h => ?_, fun l y' h => ?_⟩,
    fun a => ⟨a, rfl, fun l x' h => ?_, fun l y' h => ?_⟩⟩ <;>
  first
    | exact ⟨x', (step_ofFunctional C _ a l x').2
        (by rw [← hc]; exact (step_ofFunctional C _ a l x').1 h), fun _ => rfl⟩
    | exact ⟨y', (step_ofFunctional C _ a l y').2
        (by rw [hc]; exact (step_ofFunctional C _ a l y').1 h), fun _ => rfl⟩

/-- Exact relationship, part 2: the converse fails. In `keepC` the retained
Bool is inert; relational equivalence identifies the two states, functional
retained-state equivalence does not. -/
theorem keep_ubisim_not_state :
    UBisim (ofFunctional GM.NativeProvenance.keepC).attemptLabel
        (ofFunctional GM.NativeProvenance.keepC).attemptLabel
        (step (ofFunctional GM.NativeProvenance.keepC))
        (step (ofFunctional GM.NativeProvenance.keepC)) (fun _ _ => True) ∧
      ¬ GM.NativeRetained.StateFutureEq GM.NativeProvenance.keepC true false := by
  have hc : ∀ s a, GM.NativeRetained.cycle GM.NativeProvenance.keepC s a = (none, s) :=
    fun _ _ => rfl
  refine ⟨?_, GM.NativeProvenance.op_not_state.2⟩
  intro x y _
  refine ⟨fun a => ⟨a, rfl, fun l x' h => ?_, fun l y' h => ?_⟩,
    fun a => ⟨a, rfl, fun l x' h => ?_, fun l y' h => ?_⟩⟩ <;>
  first
    | (have h' := (step_ofFunctional _ _ _ _ _).1 h
       rw [hc] at h'
       obtain ⟨rfl, -⟩ := Prod.mk.inj h'
       first
         | exact ⟨y, (step_ofFunctional _ _ _ _ _).2 (hc y a), trivial⟩
         | exact ⟨x, (step_ofFunctional _ _ _ _ _).2 (hc x a), trivial⟩)

/-! ## Observation with retained distinctions (r7) -/

/-- Traces that also record a native readout of every successor and of an
observed terminal. The readout is the source's choice of independently
justified retained distinctions. -/
inductive FTraceV {V : Type} (C : DRContinuation S A K) (obs : S → V) :
    S → List (K × Option Transition × V) → Option V → Prop
  | stop (s : S) : FTraceV C obs s [] none
  | term (s : S) (h : IsEmpty (A s)) : FTraceV C obs s [] (some (obs s))
  | cons (s : S) (a : A s) (l : Option Transition) (s' : S) (w) (e) :
      step C s a l s' → FTraceV C obs s' w e →
      FTraceV C obs s ((C.attemptLabel s a, l, obs s') :: w) e

theorem ubisim_ftraceV {V : Type} {C : DRContinuation S A K} {D : DRContinuation T B K}
    {oC : S → V} {oD : T → V} {R : S → T → Prop}
    (h : UBisim C.attemptLabel D.attemptLabel (step C) (step D) R)
    (hr : ∀ x y, R x y → oC x = oD y) :
    ∀ x w e, FTraceV C oC x w e → ∀ y, R x y → FTraceV D oD y w e := by
  intro x w e ht
  induction ht with
  | stop s => intro y _; exact FTraceV.stop y
  | term s hs =>
    intro y hxy
    rw [hr s y hxy]
    exact FTraceV.term y (terminal_preserved h hxy hs)
  | cons s a l s' w e hs _ ih =>
    intro y hxy
    obtain ⟨b, hb, m, _⟩ := (h s y hxy).1 a
    obtain ⟨y', hy, hr'⟩ := m l s' hs
    rw [← hb, hr s' y' hr']
    exact FTraceV.cons y b l y' w e hy (ih y' hr')

/-- Converse direction: the same observation from the related right-hand state
is realised on the left. Together with `ubisim_ftraceV`, related states have
identical readout traces. -/
theorem ubisim_ftraceV_back {V : Type} {C : DRContinuation S A K} {D : DRContinuation T B K}
    {oC : S → V} {oD : T → V} {R : S → T → Prop}
    (h : UBisim C.attemptLabel D.attemptLabel (step C) (step D) R)
    (hr : ∀ x y, R x y → oC x = oD y) :
    ∀ y w e, FTraceV D oD y w e → ∀ x, R x y → FTraceV C oC x w e := by
  intro y w e ht
  induction ht with
  | stop s => intro x _; exact FTraceV.stop x
  | term s hs =>
    intro x hxy
    rw [← hr x s hxy]
    refine FTraceV.term x ⟨fun a => ?_⟩
    obtain ⟨b, _, _⟩ := (h x s hxy).1 a
    exact hs.false b
  | cons s b l s' w e hs _ ih =>
    intro x hxy
    obtain ⟨a, ha, _, m⟩ := (h x s hxy).2 b
    obtain ⟨x', hx, hr'⟩ := m l s' hs
    rw [← ha, ← hr x' s' hr']
    exact FTraceV.cons x a l x' w e hx (ih x' hr')

/-! ## Restart information (r7): exposed native premise -/

/-- Restart reproduces native continuation information: every successor of a
lawful re-entry carries the reborn object's information, and every successor
of a refusal carries the refusal residue's information. The readouts are
supplied by the source; GM's generic pipeline does not provide them. -/
structure RestartInfo (C : DRContinuation S A K) (W : Type) where
  stateInfo : S → W
  rebornInfo : C.P.Carrier .reborn → W
  residueInfo : (t : Transition) → C.P.Carrier t.source → W
  reborn_law : ∀ b s', C.ofReborn b s' → stateInfo s' = rebornInfo b
  residue_law : ∀ t c s', C.ofResidue t c s' → stateInfo s' = residueInfo t c
  /-- r8: the information must determine the continuation, so a constant
  readout is admissible only when all states are equivalent. -/
  complete : ∀ s t, stateInfo s = stateInfo t → Equivalent C s t

/-! ## Native semantics, supplied independently of the implementation (r9) -/

/-- Everything the rulings require GM to supply natively. An admissible
continuation is judged against this bundle; it never supplies its own
correctness criteria. Its content is the outstanding native GM work: a trivial
bundle yields a trivial check, and that is a property of the bundle, not of
the implementation. -/
structure NativeSemantics (C : DRContinuation S A K) (M X E : Type)
    [PartialOrder M] [PartialOrder X] [PartialOrder E] where
  /-- Native burden interpretation in the kernel burden type. -/
  burden : C.P.Carrier .burden → GM.Burden M X E
  /-- Mandatory retained distinctions. -/
  Req : Type
  req : S → Req
  /-- Native recipient future and the future it induces on retained states. -/
  Fut : Type
  recipientFuture : C.P.Carrier .recipient → Fut
  stateFuture : S → Fut
  /-- Native continuation information of reborn objects and refusal residues. -/
  Info : Type
  rebornInfo : C.P.Carrier .reborn → Info
  residueInfo : (t : Transition) → C.P.Carrier t.source → Info
  stateInfo : S → Info
  /-- Native event identity across states. -/
  sameEvent : (Σ s, A s) → (Σ s, A s) → Prop

/-! ## Bound admissibility interface (r7 item 6, r9) -/

/-- NATIVE Gate 1 admissibility (Rob, 12:56): the conditions under Rob's
rulings, judged against independently supplied native semantics `N`, WITHOUT
A4. Non-scalar, operationally relevant burden is not an established
consequence of GM, so A4 is not a native admissibility condition; it is the
explicit premise added in `Gate1A4Admissible`. -/
structure Gate1NativeAdmissible (C : DRContinuation S A K) {M X E : Type}
    [PartialOrder M] [PartialOrder X] [PartialOrder E] (N : NativeSemantics C M X E) where
  genesis : GenesisFaithful C
  /-- Ruling 5: no merge of distinct attempts at a state. -/
  labelInjective : ∀ s (a a' : A s), C.attemptLabel s a = C.attemptLabel s a' → a = a'
  /-- Ruling 5: equal labels across states only for the same native event. -/
  eventCompatible : ∀ x y : (Σ s, A s),
    C.attemptLabel x.1 x.2 = C.attemptLabel y.1 y.2 → N.sameEvent x y
  /-- Rob ruling 5 (10:48): no splitting either; one native event, one label. -/
  eventFaithful : ∀ x y : (Σ s, A s),
    N.sameEvent x y → C.attemptLabel x.1 x.2 = C.attemptLabel y.1 y.2
  /-- Ruling 4: equivalence never collapses a mandatory distinction. -/
  reqRespected : ∀ s t, Equivalent C s t → N.req s = N.req t
  -- Rob, 12:56: A4 (`a4`, `a4read`) moved to `Gate1A4Admissible`.
  -- Rob, 12:06 (ruling 4): burden sufficiency is removed from admissibility.
  -- It is the optional stronger property `BurdenSufficient` below, needing its
  -- own proof. Operational relevance (a native burden distinction demonstrably
  -- affects lawful continuation, through native semantics) is an OPEN
  -- obligation: `a4` records only coexistence of incomparable burdens with
  -- inequivalent attempts, not that the burden difference makes the
  -- difference. Non-scalarity is the certified-frontier property
  -- `NativeNonScalar`, separate from both.
  /-- Ruling 2: A6 against the native recipient future. -/
  futureSound : ∀ s t, Equivalent C s t → N.stateFuture s = N.stateFuture t
  a6law : ∀ r b s', C.P.step .reentry r = some b → C.ofReborn b s' →
    N.stateFuture s' = N.recipientFuture r
  /-- r10: restored completeness (pending Rob's decision whether native future
  equality must characterise equivalence exactly). -/
  futureComplete : ∀ s t, N.stateFuture s = N.stateFuture t → Equivalent C s t
  /-- Ruling 3: restarts reproduce native continuation information. -/
  rebornLaw : ∀ b s', C.ofReborn b s' → N.stateInfo s' = N.rebornInfo b
  residueLaw : ∀ t c s', C.ofResidue t c s' → N.stateInfo s' = N.residueInfo t c
  /-- r10: restored completeness across outcomes (pending Rob's decision). -/
  infoComplete : ∀ s t, N.stateInfo s = N.stateInfo t → Equivalent C s t
  restartEquiv : RestartFaithful C (Equivalent C)

/-- A4-CONDITIONED admissibility (Rob, 12:56): native admissibility plus the
explicit conditional premise A4. What `a4` witnesses is exactly: two reached
attempts whose native burden readings are incomparable and whose attempts are
not equivalent. It does NOT establish that the burden difference accounts for
the inequivalence (operational relevance stays an open obligation), and it is
not certified-frontier non-scalarity (`NativeNonScalar`). Any result using this
structure depends on A4 and must say so. -/
structure Gate1A4Admissible (C : DRContinuation S A K) {M X E : Type}
    [PartialOrder M] [PartialOrder X] [PartialOrder E] (N : NativeSemantics C M X E)
    extends Gate1NativeAdmissible C N where
  /-- A4 premise, witnessed through the native burden interpretation. -/
  a4 : A4Premise C M X E
  a4read : a4.read = N.burden

/-- Under admissibility, equivalent states have identical observable futures,
including the mandatory native distinctions of every successor and terminal,
in both directions. -/
theorem admissible_ftraceV {C : DRContinuation S A K} {M X E : Type}
    [PartialOrder M] [PartialOrder X] [PartialOrder E] {N : NativeSemantics C M X E}
    (adm : Gate1NativeAdmissible C N) {s t : S} (h : Equivalent C s t) (w e) :
    FTraceV C N.req s w e ↔ FTraceV C N.req t w e := by
  obtain ⟨R, hR, hst⟩ := h
  have hr : ∀ x y, R x y → N.req x = N.req y :=
    fun x y hxy => adm.reqRespected x y ⟨R, hR, hxy⟩
  exact ⟨fun hw => ubisim_ftraceV hR hr s w e hw t hst,
    fun hw => ubisim_ftraceV_back hR hr t w e hw s hst⟩

/-- Under admissibility, lawful re-entry preserves the native recipient
future. -/
theorem admissible_a6 {C : DRContinuation S A K} {M X E : Type}
    [PartialOrder M] [PartialOrder X] [PartialOrder E] {N : NativeSemantics C M X E}
    (adm : Gate1NativeAdmissible C N) {s : S} {a : A s} {r}
    (hr : runObserved C.P (C.toGenesis ⟨s, a⟩) = .lawful r)
    {s'} (hs : step C s a none s') : N.stateFuture s' = N.recipientFuture r := by
  obtain ⟨b, hb, hb'⟩ := lawful_is_reentry C hs
  have hb2 : C.P.step .reentry r = some b := by
    unfold outcome runObservedWithReentry at hb
    rw [hr] at hb
    cases h : C.P.step .reentry r with
    | none => simp only [h] at hb; cases hb
    | some b' => simp only [h] at hb; cases hb; rfl
  exact adm.a6law r b s' hb2 hb'

/-! ## General refusal-sensitive regression and inert-extension equivalence (r10) -/

/-- General form: if no equally labelled attempt at `t` can produce the outcome
label of attempt `a` at `s`, the states are not equivalent. Every
continuation-affecting coordinate that changes an outcome label is therefore
not removable. -/
theorem not_equiv_of_outcome_label (C : DRContinuation S A K) {s t : S} (a : A s)
    (hdiff : ∀ b : A t, C.attemptLabel t b = C.attemptLabel s a →
      label (outcome C t b) ≠ label (outcome C s a)) :
    ¬ Equivalent C s t := by
  rintro ⟨R, h, hr⟩
  obtain ⟨b, hb, m, _⟩ := (h s t hr).1 a
  obtain ⟨l, s', hs⟩ := total C s a
  obtain ⟨t', ht, _⟩ := m l s' hs
  exact hdiff b hb (ht.1.trans hs.1.symm)

variable {X Y : Type} {AX : X → Type} {AY : Y → Type}

theorem ubisim_symm {lx : ∀ x, AX x → K} {ly : ∀ y, AY y → K}
    {sx : DRel X AX (Option Transition)} {sy : DRel Y AY (Option Transition)}
    {R : X → Y → Prop} (h : UBisim lx ly sx sy R) :
    UBisim ly lx sy sx (fun y x => R x y) := by
  intro y x hr
  obtain ⟨f, g⟩ := h x y hr
  refine ⟨fun b => ?_, fun a => ?_⟩
  · obtain ⟨a, ha, m1, m2⟩ := g b
    exact ⟨a, ha, fun l y' hy => m2 l y' hy, fun l x' hx => m1 l x' hx⟩
  · obtain ⟨b, hb, m1, m2⟩ := f a
    exact ⟨b, hb, fun l y' hy => m2 l y' hy, fun l x' hx => m1 l x' hx⟩

/-- Equivalence in the inert extension is exactly equivalence of the base
components: G never contributes or removes a distinction. -/
theorem equivalent_inert_iff (C : DRContinuation S A K) (G : Type) (x y : S × G) :
    Equivalent (inertExt C G) x y ↔ Equivalent C x.1 y.1 := by
  have hQ := inert_equiv C G
  have hQs := ubisim_symm hQ
  constructor
  · rintro ⟨R, hR, hxy⟩
    exact ⟨_, ubisim_comp (ubisim_comp hQs hR) hQ, ⟨y, ⟨x, rfl, hxy⟩, rfl⟩⟩
  · rintro ⟨R, hR, hxy⟩
    exact ⟨_, ubisim_comp (ubisim_comp hQ hR) hQs, ⟨y.1, ⟨x.1, rfl, hxy⟩, rfl⟩⟩

/-! ## Admissibility is preserved by inert extension (r10 generic item) -/

theorem burdenAt_ext (P : Pipeline.{0}) (G : Type) (g : P.Carrier .genesis) (γ : G) :
    KTSO.Gate1Retained.burdenAt (extP P G) (g, γ) =
      (KTSO.Gate1Retained.burdenAt P g).map (fun b => (b, γ)) := by
  unfold KTSO.Gate1Retained.burdenAt
  dsimp only [extP]
  cases hd : P.step .deltaZero g with
  | none => simp
  | some d =>
    cases hk : P.step .kappa d with
    | none => simp [hk]
    | some k =>
      cases hb : P.step .burden k with
      | none => simp [hk, hb]
      | some b => simp [hk, hb]

theorem attemptEquiv_inert {C : DRContinuation S A K} {G : Type} {s₁ s₂ : S} {γ : G}
    {a₁ : A s₁} {a₂ : A s₂}
    (h : AttemptEquiv (inertExt C G) (s₁, γ) a₁ (s₂, γ) a₂) :
    AttemptEquiv C s₁ a₁ s₂ a₂ := by
  obtain ⟨f, b⟩ := h
  refine ⟨fun l s' hs => ?_, fun l s' hs => ?_⟩
  · obtain ⟨y', hy, he⟩ := f l (s', γ) ((step_inert C G (s₁, γ) a₁ l (s', γ)).2 ⟨hs, rfl⟩)
    exact ⟨y'.1, ((step_inert C G (s₂, γ) a₂ l y').1 hy).1,
      (equivalent_inert_iff C G _ _).1 he⟩
  · obtain ⟨x', hx, he⟩ := b l (s', γ) ((step_inert C G (s₂, γ) a₂ l (s', γ)).2 ⟨hs, rfl⟩)
    exact ⟨x'.1, ((step_inert C G (s₁, γ) a₁ l x').1 hx).1,
      (equivalent_inert_iff C G _ _).1 he⟩

variable {M X E : Type} [PartialOrder M] [PartialOrder X] [PartialOrder E]

/-- Native semantics lifted through the inert extension by projection. -/
def liftN {C : DRContinuation S A K} (N : NativeSemantics C M X E) (G : Type) :
    NativeSemantics (inertExt C G) M X E where
  burden b := N.burden b.1
  Req := N.Req
  req x := N.req x.1
  Fut := N.Fut
  recipientFuture r := N.recipientFuture r.1
  stateFuture x := N.stateFuture x.1
  Info := N.Info
  rebornInfo b := N.rebornInfo b.1
  residueInfo t c := N.residueInfo t c.1
  stateInfo x := N.stateInfo x.1
  sameEvent x y := N.sameEvent ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩

/-- OPTIONAL stronger property (Rob, 12:06), not part of admissibility: equal
native burden at reaching attempts forces equivalent continuation. Requires its
own proof; never assumed. -/
def BurdenSufficient (C : DRContinuation S A K) (N : NativeSemantics C M X E) : Prop :=
  ∀ (s : S) (a : A s) (t : S) (b : A t) (bs bt : C.P.Carrier .burden),
    KTSO.Gate1Retained.burdenAt C.P (C.toGenesis ⟨s, a⟩) = some bs →
    KTSO.Gate1Retained.burdenAt C.P (C.toGenesis ⟨t, b⟩) = some bt →
    N.burden bs = N.burden bt → AttemptEquiv C s a t b

/-- The optional sufficiency property also survives an inert coordinate. -/
theorem burdenSufficient_inert {C : DRContinuation S A K} {N : NativeSemantics C M X E}
    (hsuf : BurdenSufficient C N) (G : Type) :
    BurdenSufficient (inertExt C G) (liftN N G) := by
    intro s a t b bs bt hs ht he
    have hs' := hs
    have ht' := ht
    change KTSO.Gate1Retained.burdenAt (extP C.P G) (C.toGenesis ⟨s.1, a⟩, s.2) = _ at hs'
    change KTSO.Gate1Retained.burdenAt (extP C.P G) (C.toGenesis ⟨t.1, b⟩, t.2) = _ at ht'
    rw [burdenAt_ext] at hs' ht'
    cases h1 : KTSO.Gate1Retained.burdenAt C.P (C.toGenesis ⟨s.1, a⟩) with
    | none => rw [h1] at hs'; cases hs'
    | some bs₀ =>
    cases h2 : KTSO.Gate1Retained.burdenAt C.P (C.toGenesis ⟨t.1, b⟩) with
    | none => rw [h2] at ht'; cases ht'
    | some bt₀ =>
    rw [h1] at hs'; rw [h2] at ht'
    cases hs'; cases ht'
    have hb := hsuf s.1 a t.1 b bs₀ bt₀ h1 h2 he
    obtain ⟨f, g⟩ := hb
    refine ⟨fun l x' hx => ?_, fun l y' hy => ?_⟩
    · have hx' := ((step_inert C G s a l x').1 hx).1
      obtain ⟨y₀, hy₀, he₀⟩ := f l x'.1 hx'
      exact ⟨(y₀, t.2), (step_inert C G t b l (y₀, t.2)).2 ⟨hy₀, rfl⟩,
        (equivalent_inert_iff C G _ _).2 he₀⟩
    · have hy' := ((step_inert C G t b l y').1 hy).1
      obtain ⟨x₀, hx₀, he₀⟩ := g l y'.1 hy'
      exact ⟨(x₀, s.2), (step_inert C G s a l (x₀, s.2)).2 ⟨hx₀, rfl⟩,
        (equivalent_inert_iff C G _ _).2 he₀⟩

/-- Native Gate 1 admissibility survives adding an inert coordinate. -/
theorem nativeAdmissible_inert {C : DRContinuation S A K} {N : NativeSemantics C M X E}
    (adm : Gate1NativeAdmissible C N) (G : Type) :
    Gate1NativeAdmissible (inertExt C G) (liftN N G) where
  genesis := by
    obtain ⟨dec, hd⟩ := adm.genesis
    refine ⟨fun p => ⟨((dec p.1).1, p.2), (dec p.1).2⟩, ?_⟩
    rintro ⟨⟨s, γ⟩, a⟩
    show (⟨((dec (C.toGenesis ⟨s, a⟩)).1, γ), (dec (C.toGenesis ⟨s, a⟩)).2⟩ :
      (Σ x : S × G, A x.1)) = ⟨(s, γ), a⟩
    rw [hd]
  labelInjective := fun x a a' h => adm.labelInjective x.1 a a' h
  eventCompatible := fun x y h => adm.eventCompatible ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩ h
  eventFaithful := fun x y h => adm.eventFaithful ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩ h
  reqRespected := fun s t h => adm.reqRespected s.1 t.1 ((equivalent_inert_iff C G s t).1 h)
  futureSound := fun s t h => adm.futureSound s.1 t.1 ((equivalent_inert_iff C G s t).1 h)
  a6law := by
    intro r b s' hr hs
    have hr' : C.P.step .reentry r.1 = some b.1 := by
      have : (C.P.step .reentry r.1).map (fun y => (y, r.2)) = some b := hr
      cases h : C.P.step .reentry r.1 with
      | none => rw [h] at this; cases this
      | some y => rw [h] at this; cases this; rfl
    exact adm.a6law r.1 b.1 s'.1 hr' hs.1
  futureComplete := fun s t h =>
    (equivalent_inert_iff C G s t).2 (adm.futureComplete s.1 t.1 h)
  rebornLaw := fun b s' h => adm.rebornLaw b.1 s'.1 h.1
  residueLaw := fun t c s' h => adm.residueLaw t c.1 s'.1 h.1
  infoComplete := fun s t h =>
    (equivalent_inert_iff C G s t).2 (adm.infoComplete s.1 t.1 h)
  restartEquiv := by
    intro o s₁ s₂ h₁ h₂
    apply (equivalent_inert_iff C G s₁ s₂).2
    cases o with
    | lawful b => exact adm.restartEquiv (.lawful b.1) s₁.1 s₂.1 h₁.1 h₂.1
    | unlawful f =>
      exact adm.restartEquiv (.unlawful ⟨f.1, f.2.1⟩) s₁.1 s₂.1 h₁.1 h₂.1

/-- A4-conditioned admissibility survives an inert coordinate (depends on A4). -/
def a4Admissible_inert {C : DRContinuation S A K} {N : NativeSemantics C M X E}
    (adm : Gate1A4Admissible C N) (G : Type) (γ₀ : G) :
    Gate1A4Admissible (inertExt C G) (liftN N G) where
  toGate1NativeAdmissible := nativeAdmissible_inert adm.toGate1NativeAdmissible G
  a4 :=
    { read := fun b => adm.a4.read b.1
      s₁ := (adm.a4.s₁, γ₀)
      a₁ := adm.a4.a₁
      s₂ := (adm.a4.s₂, γ₀)
      a₂ := adm.a4.a₂
      b₁ := (adm.a4.b₁, γ₀)
      b₂ := (adm.a4.b₂, γ₀)
      reached₁ := by
        show KTSO.Gate1Retained.burdenAt (extP C.P G)
          (C.toGenesis ⟨adm.a4.s₁, adm.a4.a₁⟩, γ₀) = _
        rw [burdenAt_ext, adm.a4.reached₁]; rfl
      reached₂ := by
        show KTSO.Gate1Retained.burdenAt (extP C.P G)
          (C.toGenesis ⟨adm.a4.s₂, adm.a4.a₂⟩, γ₀) = _
        rw [burdenAt_ext, adm.a4.reached₂]; rfl
      incomparable := adm.a4.incomparable
      differ := fun h => adm.a4.differ (attemptEquiv_inert h) }
  a4read := by
    funext b
    show adm.a4.read b.1 = N.burden b.1
    rw [adm.a4read]

/-! ## Native burden frontier (inventory follow-up)

GM's own burden readout is not a single `Burden` but a `BurdenProfile`: unknown,
or a known frontier antichain (kernel GenerativePipeline.lean:75-86), certified
as exactly the minimal burdens of a feasible set (`BurdenCertificate`). The
kernel already proves that distinct minimal burdens are incomparable
(`GM.distinct_minimal_burdens_incomparable`). So within one checkpoint,
non-scalarity is native: it is the frontier having two distinct members. -/

/-- A known frontier with two distinct members: native non-scalar burden at a
single checkpoint. -/
def NativeNonScalar (p : GM.BurdenProfile M X E) : Prop :=
  ∃ F : GM.BurdenAntichain M X E, p = .known F ∧
    ∃ x y, x ∈ F.carrier ∧ y ∈ F.carrier ∧ x ≠ y

/-- Incomparability of the two witnesses is a kernel consequence, not an added
premise. -/
theorem nativeNonScalar_incomparable {p : GM.BurdenProfile M X E} {F : GM.BurdenAntichain M X E}
    (_hF : p = .known F) {x y} (hx : x ∈ F.carrier) (hy : y ∈ F.carrier) (hxy : x ≠ y) :
    GM.OrderIncomparable x y :=
  F.incomparable hx hy hxy

/-- Certified frontiers: two distinct certified minimal burdens are incomparable,
from the kernel theorem on minimal burdens. -/
theorem certified_frontier_incomparable {p : GM.BurdenProfile M X E}
    (c : GM.BurdenCertificate p) {x y} (hx : x ∈ c.frontier.carrier)
    (hy : y ∈ c.frontier.carrier) (hxy : x ≠ y) : GM.OrderIncomparable x y :=
  GM.distinct_minimal_burdens_incomparable (c.sound hx) (c.sound hy) hxy

/-- Scalar burden excludes native non-scalarity: if the burden order is total,
every frontier has at most one member. -/
theorem scalar_frontier_subsingleton (htot : ∀ x y : GM.Burden M X E, x ≤ y ∨ y ≤ x)
    (F : GM.BurdenAntichain M X E) {x y} (hx : x ∈ F.carrier) (hy : y ∈ F.carrier) : x = y := by
  by_contra hxy
  obtain ⟨h1, h2⟩ := F.incomparable hx hy hxy
  rcases htot x y with h | h
  · exact h1 h
  · exact h2 h

theorem scalar_not_nativeNonScalar (htot : ∀ x y : GM.Burden M X E, x ≤ y ∨ y ≤ x)
    (p : GM.BurdenProfile M X E) : ¬ NativeNonScalar p := by
  rintro ⟨F, -, x, y, hx, hy, hxy⟩
  exact hxy (scalar_frontier_subsingleton htot F hx hy)

end KTSO.Gate1Spec

#print axioms KTSO.Gate1Spec.certified_frontier_incomparable
#print axioms KTSO.Gate1Spec.scalar_not_nativeNonScalar
#print axioms KTSO.Gate1Spec.nativeAdmissible_inert
#print axioms KTSO.Gate1Spec.a4Admissible_inert
#print axioms KTSO.Gate1Spec.not_equiv_of_outcome_label
#print axioms KTSO.Gate1Spec.equivalent_inert_iff
#print axioms KTSO.Gate1Spec.ubisim_ftrace
#print axioms KTSO.Gate1Spec.ubisim_ftraceV
#print axioms KTSO.Gate1Spec.ubisim_ftraceV_back
#print axioms KTSO.Gate1Spec.a5_recipient_futures
#print axioms KTSO.Gate1Spec.a6_of_premise
#print axioms KTSO.Gate1Spec.burden_factor
#print axioms KTSO.Gate1Spec.a4_difference_from_checkpoints
#print axioms KTSO.Gate1Spec.inert_equiv
#print axioms KTSO.Gate1Spec.gate_not_removable
#print axioms KTSO.Gate1Spec.stateFutureEq_ubisim
#print axioms KTSO.Gate1Spec.keep_ubisim_not_state
#print axioms KTSO.Gate1Spec.admissible_ftraceV
#print axioms KTSO.Gate1Spec.admissible_a6
