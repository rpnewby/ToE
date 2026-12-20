import KTSO.RetainedBurdenPipeline
import KTSO.A7ObsCandidates

/-!
Gate 1 conditional draft, rebuilt on the retained ordered pipeline (responds
to the second review's regression finding). CONDITIONAL on Rob's rulings.
Not frozen, not admitted.

* Stages, partial phases, first-failure residue, burden between kappa and
  Upsilon, recipient and re-entry all come from `GM.RetainedBurdenPipeline`.
* Outcome labels are derived from the pipeline run, never chosen.
* A7: relational restarts from reborn objects and retained residues, with
  nonempty successor sets.
* A4: burden is read at the burden checkpoint actually reached by the run, and
  two reached checkpoints must be incomparable.
-/

namespace KTSO.Gate1Retained
open GM.RetainedBurdenPipeline KTSO.A7ObsCandidates

/-- The burden checkpoint reached from a genesis, if the run gets that far. -/
def burdenAt (P : Pipeline.{0}) (g : P.Carrier .genesis) : Option (P.Carrier .burden) :=
  (P.step .deltaZero g).bind fun d => (P.step .kappa d).bind fun k => P.step .burden k

structure RContinuation (S A : Type) where
  P : Pipeline.{0}
  toGenesis : S × A → P.Carrier .genesis
  ofReborn : P.Carrier .reborn → S → Prop
  ofResidue : (t : Transition) → P.Carrier t.source → S → Prop
  /-- A7 on reached outcomes only (P17Totality: P17 reborn seeds may have
  empty fibres unless produced by a run). -/
  reachedNonempty : ∀ s a,
    match runObservedWithReentry P (toGenesis (s, a)) with
    | .lawful b => ∃ s', ofReborn b s'
    | .unlawful f => ∃ s', ofResidue f.1 f.2 s'
  Test : Type
  readout : P.Carrier .burden → Test → Nat
  /-- A4 candidate, tied to reached checkpoints. -/
  a4 : ∃ s a s' a' b b',
    burdenAt P (toGenesis (s, a)) = some b ∧ burdenAt P (toGenesis (s', a')) = some b' ∧
    ¬ (∀ t, readout b t ≤ readout b' t) ∧ ¬ (∀ t, readout b' t ≤ readout b t)

variable {S A : Type}

def label {P : Pipeline.{0}} : Outcome P .reborn → Option Transition
  | .lawful _ => none
  | .unlawful f => some f.1

def succ (C : RContinuation S A) : Outcome C.P .reborn → S → Prop
  | .lawful b => C.ofReborn b
  | .unlawful f => C.ofResidue f.1 f.2

def outcome (C : RContinuation S A) (s : S) (a : A) : Outcome C.P .reborn :=
  runObservedWithReentry C.P (C.toGenesis (s, a))

/-- The derived relational step: label and successors come from the run. -/
def step (C : RContinuation S A) : Rel S A (Option Transition) :=
  fun s a l s' => label (outcome C s a) = l ∧ succ C (outcome C s a) s'

/-- A7: every attempt has an outcome (no empty successor sets). -/
theorem total (C : RContinuation S A) : Total (step C) := by
  intro s a
  have hn := C.reachedNonempty s a
  cases h : outcome C s a with
  | lawful b =>
    rw [show runObservedWithReentry C.P (C.toGenesis (s, a)) = outcome C s a from rfl, h] at hn
    obtain ⟨s', hs⟩ := hn
    exact ⟨none, s', by simp only [h, label], by simp only [h, succ]; exact hs⟩
  | unlawful f =>
    rw [show runObservedWithReentry C.P (C.toGenesis (s, a)) = outcome C s a from rfl, h] at hn
    obtain ⟨s', hs⟩ := hn
    exact ⟨some f.1, s', by simp only [h, label], by simp only [h, succ]; exact hs⟩

/-- Labels are forced by the pipeline: success and refusal cannot be merged,
and a refusal names its first failed transition. -/
theorem label_forced (C : RContinuation S A) {s a l s'} (h : step C s a l s') :
    l = label (outcome C s a) := h.1.symm

/-- A lawful label means the run reached the recipient, re-entered, and the
successor is a restart of the reborn object. -/
theorem lawful_is_reentry (C : RContinuation S A) {s a s'} (h : step C s a none s') :
    ∃ b, outcome C s a = .lawful b ∧ C.ofReborn b s' := by
  obtain ⟨hl, hs⟩ := h
  cases ho : outcome C s a with
  | lawful b => exact ⟨b, rfl, by rw [ho] at hs; exact hs⟩
  | unlawful f => rw [ho] at hl; cases hl

/-- A refused label retains the complete first-failure checkpoint. -/
theorem refusal_is_residue (C : RContinuation S A) {s a t s'} (h : step C s a (some t) s') :
    ∃ x, outcome C s a = .unlawful ⟨t, x⟩ ∧ C.ofResidue t x s' := by
  obtain ⟨hl, hs⟩ := h
  cases ho : outcome C s a with
  | lawful b => rw [ho] at hl; cases hl
  | unlawful f =>
    obtain ⟨t', x⟩ := f
    rw [ho] at hl hs
    cases hl
    exact ⟨x, rfl, hs⟩

/-- A5 (recipient adequacy, native form): everything after the recipient
depends only on the recipient reached. -/
theorem a5_recipient (P : Pipeline.{0}) {g₁ g₂ : P.Carrier .genesis} {r}
    (h₁ : runObserved P g₁ = .lawful r) (h₂ : runObserved P g₂ = .lawful r) :
    runObservedWithReentry P g₁ = runObservedWithReentry P g₂ := by
  unfold runObservedWithReentry
  rw [h₁, h₂]

theorem a5_states (C : RContinuation S A) {s t : S} {a : A} {r}
    (h₁ : runObserved C.P (C.toGenesis (s, a)) = .lawful r)
    (h₂ : runObserved C.P (C.toGenesis (t, a)) = .lawful r) :
    ∀ l s', step C s a l s' ↔ step C t a l s' := by
  have h : outcome C s a = outcome C t a := a5_recipient C.P h₁ h₂
  intro l s'
  simp only [step, h]

/-- A6 (re-entry preserves future): under the observation contract, a lawful
re-entry is matched by a lawful re-entry with related successors. -/
theorem a6_reentry {T : Type} {C : RContinuation S A} {D : RContinuation T A}
    {R : S → T → Prop} (h : Bisim2 (step C) (step D) R) {s t} (hr : R s t)
    {a s'} (hs : step C s a none s') :
    ∃ t' b, outcome D t a = .lawful b ∧ D.ofReborn b t' ∧ R s' t' := by
  obtain ⟨t', ht, hr'⟩ := (h s t hr).1 a none s' hs
  obtain ⟨b, hb, hb'⟩ := lawful_is_reentry D ht
  exact ⟨t', b, hb, hb', hr'⟩

end KTSO.Gate1Retained
