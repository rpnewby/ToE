import KTSO.Gate1Retained
import KTSO.UniformDepBisim

/-!
Gate1Retained with state-dependent attempts and uniform matching (r3 item 5,
wiring only). Conditional draft; P17 instance in P17Dep.
-/
namespace KTSO.Gate1RetainedDep
open GM.RetainedBurdenPipeline KTSO.UniformDepBisim
open KTSO.Gate1Retained (burdenAt label)

structure DRContinuation (S : Type) (A : S → Type) (K : Type) where
  P : Pipeline.{0}
  attemptLabel : ∀ s, A s → K
  toGenesis : (Σ s, A s) → P.Carrier .genesis
  ofReborn : P.Carrier .reborn → S → Prop
  ofResidue : (t : Transition) → P.Carrier t.source → S → Prop
  reachedNonempty : ∀ s (a : A s),
    (∀ b, runObservedWithReentry P (toGenesis ⟨s, a⟩) = .lawful b → ∃ s', ofReborn b s') ∧
    (∀ f, runObservedWithReentry P (toGenesis ⟨s, a⟩) = .unlawful f →
      ∃ s', ofResidue f.1 f.2 s')

variable {S : Type} {A : S → Type} {K : Type}

/-- A4 candidate as an admissibility predicate on the dependent interface (r4:
missing here). Kept separate from the structure so instances can be built and
A4 checked independently. Readout semantics await Rob's ruling. -/
def A4Holds (C : DRContinuation S A K) {Test : Type}
    (readout : C.P.Carrier .burden → Test → Nat) : Prop :=
  ∃ (s : S) (a : A s) (s' : S) (a' : A s') (bc bc' : C.P.Carrier .burden),
    burdenAt C.P (C.toGenesis ⟨s, a⟩) = some bc ∧
    burdenAt C.P (C.toGenesis ⟨s', a'⟩) = some bc' ∧
    ¬ (∀ t, readout bc t ≤ readout bc' t) ∧ ¬ (∀ t, readout bc' t ≤ readout bc t)

def outcome (C : DRContinuation S A K) (s : S) (a : A s) : Outcome C.P .reborn :=
  runObservedWithReentry C.P (C.toGenesis ⟨s, a⟩)

def succ (C : DRContinuation S A K) : Outcome C.P .reborn → S → Prop
  | .lawful b => C.ofReborn b
  | .unlawful f => C.ofResidue f.1 f.2

def step (C : DRContinuation S A K) : DRel S A (Option Transition) :=
  fun s a l s' => label (outcome C s a) = l ∧ succ C (outcome C s a) s'

theorem total (C : DRContinuation S A K) (s : S) (a : A s) :
    ∃ l s', step C s a l s' := by
  obtain ⟨hl, hu⟩ := C.reachedNonempty s a
  cases h : outcome C s a with
  | lawful b =>
    obtain ⟨s', hs⟩ := hl b h
    exact ⟨none, s', by simp only [h, label], by simp only [h, succ]; exact hs⟩
  | unlawful f =>
    obtain ⟨s', hs⟩ := hu f h
    exact ⟨some f.1, s', by simp only [h, label], by simp only [h, succ]; exact hs⟩

theorem lawful_is_reentry (C : DRContinuation S A K) {s a s'} (h : step C s a none s') :
    ∃ b, outcome C s a = .lawful b ∧ C.ofReborn b s' := by
  obtain ⟨hl, hs⟩ := h
  cases ho : outcome C s a with
  | lawful b => exact ⟨b, rfl, by rw [ho] at hs; exact hs⟩
  | unlawful f => rw [ho] at hl; cases hl

/-- Under uniform matching, the attempt matching a lawfully re-entering attempt
re-enters lawfully for every one of its outcomes' matches. -/
theorem matched_reentry {T : Type} {B : T → Type}
    {C : DRContinuation S A K} {D : DRContinuation T B K}
    {R : S → T → Prop} (h : UBisim C.attemptLabel D.attemptLabel (step C) (step D) R)
    {s t} (hr : R s t) (a : A s) :
    ∃ b, D.attemptLabel t b = C.attemptLabel s a ∧
      ∀ s', step C s a none s' →
        ∃ t' r, outcome D t b = .lawful r ∧ D.ofReborn r t' ∧ R s' t' := by
  obtain ⟨b, hb, m, _⟩ := (h s t hr).1 a
  refine ⟨b, hb, fun s' hs => ?_⟩
  obtain ⟨t', ht, hr'⟩ := m none s' hs
  obtain ⟨r, hr1, hr2⟩ := lawful_is_reentry D ht
  exact ⟨t', r, hr1, hr2, hr'⟩

/-- Well-formedness: identity is a uniform bisimulation on any continuation. -/
theorem ubisim_refl (C : DRContinuation S A K) :
    UBisim C.attemptLabel C.attemptLabel (step C) (step C) Eq := by
  intro x y hxy
  subst hxy
  exact ⟨fun a => ⟨a, rfl, fun l x' h => ⟨x', h, rfl⟩, fun l y' h => ⟨y', h, rfl⟩⟩,
    fun a => ⟨a, rfl, fun l x' h => ⟨x', h, rfl⟩, fun l y' h => ⟨y', h, rfl⟩⟩⟩

end KTSO.Gate1RetainedDep
