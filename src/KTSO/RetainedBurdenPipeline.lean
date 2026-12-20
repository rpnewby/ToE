import KTSO.GMFormalKernel.GenerativePipeline
import Mathlib.Logic.Equiv.Set

/-! The admitted ordered evaluator with a retained burden checkpoint.
The old profile-only pipeline embeds exactly. This reusable extension supplies
no physical phase identities or scientific premises; the source application
must instantiate its actual operations. Interpretation executes those same
operations on decoded inputs and derives every square, including failures. -/
noncomputable section
universe u
namespace GM.RetainedBurdenPipeline

inductive Stage where
  | genesis | deltaZero | kappa | burden | upsilon | tau | sigma | omega | recipient | reborn
  deriving DecidableEq, Repr

inductive Transition where
  | deltaZero | kappa | burden | upsilon | tau | sigma | omega | recipient | reentry
  deriving DecidableEq, Repr

abbrev Transition.source : Transition → Stage
  | .deltaZero => .genesis
  | .kappa => .deltaZero
  | .burden => .kappa
  | .upsilon => .burden
  | .tau => .upsilon
  | .sigma => .tau
  | .omega => .sigma
  | .recipient => .omega
  | .reentry => .recipient

abbrev Transition.target : Transition → Stage
  | .deltaZero => .deltaZero
  | .kappa => .kappa
  | .burden => .burden
  | .upsilon => .upsilon
  | .tau => .tau
  | .sigma => .sigma
  | .omega => .omega
  | .recipient => .recipient
  | .reentry => .reborn

def Transition.failureStage : Transition → GM.GenerativePipeline.FailureStage
  | .deltaZero => .deltaZero
  | .kappa => .kappa
  | .burden => .burden
  | .upsilon => .upsilon
  | .tau => .tau
  | .sigma => .sigma
  | .omega => .omega
  | .recipient => .recipient
  | .reentry => .reentry

structure Pipeline where
  Carrier : Stage → Type u
  ktso : GM.GenesisDAG.{u}
  axis : GM.KTSOAxis ktso
  step : (t : Transition) → Carrier t.source → Option (Carrier t.target)

abbrev Failure (p : Pipeline.{u}) := (t : Transition) × p.Carrier t.source
abbrev Outcome (p : Pipeline.{u}) (s : Stage) :=
  GM.GenerativePipeline.RunOutcome (Failure p) (p.Carrier s)

/-- The complete checkpoint at the first failed transition is retained. -/
def runObserved (p : Pipeline) (g : p.Carrier .genesis) : Outcome p .recipient :=
  match p.step .deltaZero g with
  | none => .unlawful ⟨.deltaZero, g⟩
  | some d => match p.step .kappa d with
    | none => .unlawful ⟨.kappa, d⟩
    | some k => match p.step .burden k with
      | none => .unlawful ⟨.burden, k⟩
      | some b => match p.step .upsilon b with
        | none => .unlawful ⟨.upsilon, b⟩
        | some u => match p.step .tau u with
          | none => .unlawful ⟨.tau, u⟩
          | some t => match p.step .sigma t with
            | none => .unlawful ⟨.sigma, t⟩
            | some s => match p.step .omega s with
              | none => .unlawful ⟨.omega, s⟩
              | some o => match p.step .recipient o with
                | none => .unlawful ⟨.recipient, o⟩
                | some r => .lawful r

def runObservedWithReentry (p : Pipeline) (g : p.Carrier .genesis) : Outcome p .reborn :=
  match runObserved p g with
  | .unlawful f => .unlawful f
  | .lawful r => match p.step .reentry r with
    | none => .unlawful ⟨.reentry, r⟩
    | some b => .lawful b

def run (p : Pipeline) (g : p.Carrier .genesis) : Option (p.Carrier .recipient) :=
  (runObserved p g).toOption

def runWithReentry (p : Pipeline) (g : p.Carrier .genesis) : Option (p.Carrier .reborn) :=
  (runObservedWithReentry p g).toOption

/-- The profile is a reader; it does not replace the retained checkpoint. -/
abbrev BurdenReadout (p : Pipeline.{u}) (M X E : Type u) [LE M] [LE X] [LE E] :=
  p.Carrier .burden → GM.BurdenProfile M X E

def mapOutcome {A B C D : Type u} (f : A → B) (g : C → D) :
    GM.GenerativePipeline.RunOutcome A C → GM.GenerativePipeline.RunOutcome B D
  | .unlawful a => .unlawful (f a)
  | .lawful c => .lawful (g c)

section Interpretation
variable (p : Pipeline.{u}) (Native : Stage → Type u)
variable (e : (s : Stage) → p.Carrier s ≃ Native s)

/-- Interpret the original operation; no desired square is an input. -/
abbrev interpret : Pipeline.{u} where
  Carrier := Native
  ktso := p.ktso
  axis := p.axis
  step t n := Option.map (e t.target) (p.step t ((e t.source).symm n))

theorem step_square (t : Transition) (x : p.Carrier t.source) :
    Option.map (e t.target) (p.step t x) =
      (interpret p Native e).step t (e t.source x) := by
  simp

def mapFailure : Failure p → Failure (interpret p Native e)
  | ⟨t, x⟩ => ⟨t, e t.source x⟩

def decodeFailure : Failure (interpret p Native e) → Failure p
  | ⟨t, x⟩ => ⟨t, (e t.source).symm x⟩

theorem decode_mapFailure (f : Failure p) :
    decodeFailure p Native e (mapFailure p Native e f) = f := by
  rcases f with ⟨t, x⟩
  exact congrArg (fun y => (⟨t, y⟩ : Failure p)) ((e t.source).symm_apply_apply x)

theorem map_decodeFailure (f : Failure (interpret p Native e)) :
    mapFailure p Native e (decodeFailure p Native e f) = f := by
  rcases f with ⟨t, x⟩
  exact congrArg (fun y => (⟨t, y⟩ : Failure (interpret p Native e)))
    ((e t.source).apply_symm_apply x)

theorem mapFailure_transition (f : Failure p) :
    (mapFailure p Native e f).1 = f.1 := by cases f; rfl

theorem mapFailure_stage (f : Failure p) :
    (mapFailure p Native e f).1.failureStage = f.1.failureStage := by cases f; rfl

theorem mapFailure_checkpoint (t : Transition) (x : p.Carrier t.source) :
    mapFailure p Native e ⟨t, x⟩ = ⟨t, e t.source x⟩ := rfl

theorem runObserved_natural (g : p.Carrier .genesis) :
    mapOutcome (mapFailure p Native e) (e .recipient) (runObserved p g) =
      runObserved (interpret p Native e) (e .genesis g) := by
  dsimp only [runObserved, interpret, Transition.source, Transition.target]
  simp only [Equiv.symm_apply_apply]
  cases p.step .deltaZero g with
  | none => rfl
  | some d =>
    simp only [Option.map_some, Equiv.symm_apply_apply]
    cases p.step .kappa d with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Equiv.symm_apply_apply]
      cases p.step .burden k with
      | none => rfl
      | some b =>
        simp only [Option.map_some, Equiv.symm_apply_apply]
        cases p.step .upsilon b with
        | none => rfl
        | some u =>
          simp only [Option.map_some, Equiv.symm_apply_apply]
          cases p.step .tau u with
          | none => rfl
          | some t =>
            simp only [Option.map_some, Equiv.symm_apply_apply]
            cases p.step .sigma t with
            | none => rfl
            | some s =>
              simp only [Option.map_some, Equiv.symm_apply_apply]
              cases p.step .omega s with
              | none => rfl
              | some o =>
                simp only [Option.map_some, Equiv.symm_apply_apply]
                cases p.step .recipient o <;> rfl

theorem runObservedWithReentry_natural (g : p.Carrier .genesis) :
    mapOutcome (mapFailure p Native e) (e .reborn) (runObservedWithReentry p g) =
      runObservedWithReentry (interpret p Native e) (e .genesis g) := by
  unfold runObservedWithReentry
  rw [← runObserved_natural p Native e g]
  cases runObserved p g with
  | unlawful f => rfl
  | lawful r =>
    dsimp only [mapOutcome, interpret, Transition.source, Transition.target]
    rw [(e .recipient).symm_apply_apply]
    cases p.step .reentry r <;> rfl

theorem runWithReentry_natural (g : p.Carrier .genesis) :
    Option.map (e .reborn) (runWithReentry p g) =
      runWithReentry (interpret p Native e) (e .genesis g) := by
  unfold runWithReentry
  rw [← runObservedWithReentry_natural p Native e g]
  cases runObservedWithReentry p g <;> rfl

theorem failure_domain_iff (g : p.Carrier .genesis) :
    runWithReentry p g = none ↔
      runWithReentry (interpret p Native e) (e .genesis g) = none := by
  rw [← runWithReentry_natural p Native e g]
  simp

def interpretBurdenReadout {M X E : Type u} [LE M] [LE X] [LE E]
    (profile : BurdenReadout p M X E) : BurdenReadout (interpret p Native e) M X E :=
  profile ∘ (e .burden).symm

theorem burden_profile_square {M X E : Type u} [LE M] [LE X] [LE E]
    (profile : BurdenReadout p M X E) (b : p.Carrier .burden) :
    interpretBurdenReadout p Native e profile (e .burden b) = profile b := by
  simp [interpretBurdenReadout, Function.comp_apply]
end Interpretation

/-- Injections determine the exact image equivalences, rather than assumed squares. -/
def imageEquiv (p : Pipeline.{u}) {Ambient : Stage → Type u}
    (encode : (s : Stage) → p.Carrier s → Ambient s)
    (injective : ∀ s, Function.Injective (encode s)) (s : Stage) :
    p.Carrier s ≃ Set.range (encode s) := Equiv.ofInjective (encode s) (injective s)

theorem imageEquiv_val (p : Pipeline.{u}) {Ambient : Stage → Type u}
    (encode : (s : Stage) → p.Carrier s → Ambient s)
    (injective : ∀ s, Function.Injective (encode s)) (s : Stage) (x : p.Carrier s) :
    (imageEquiv p encode injective s x).val = encode s x := rfl

section Legacy
variable {G D K M X E U T S O Q R : Type u} [LE M] [LE X] [LE E]
variable (p : GM.GenerativePipeline G D K M X E U T S O Q R)

/-- Exact old specialization. No reverse descent from a richer checkpoint is claimed. -/
abbrev fromLegacy : Pipeline.{u} where
  Carrier
    | .genesis => G | .deltaZero => D | .kappa => K
    | .burden => GM.BurdenProfile M X E
    | .upsilon => U | .tau => T | .sigma => S | .omega => O
    | .recipient => Q | .reborn => R
  ktso := p.ktso
  axis := p.axis
  step
    | .deltaZero => p.deltaZero | .kappa => p.kappa | .burden => p.burden
    | .upsilon => p.upsilon | .tau => p.tau | .sigma => p.sigma
    | .omega => p.omega | .recipient => p.recipient | .reentry => p.reentry

def legacyFailure : Failure (fromLegacy p) →
    GM.GenerativePipeline.FailureResidue (Genesis := G) (DeltaZero := D)
      (Kappa := K) (M := M) (X := X) (E := E) (Upsilon := U) (Tau := T)
      (Sigma := S) (Omega := O) (Recipient := Q)
  | ⟨.deltaZero, x⟩ => .deltaZero x | ⟨.kappa, x⟩ => .kappa x
  | ⟨.burden, x⟩ => .burden x | ⟨.upsilon, x⟩ => .upsilon x
  | ⟨.tau, x⟩ => .tau x | ⟨.sigma, x⟩ => .sigma x
  | ⟨.omega, x⟩ => .omega x | ⟨.recipient, x⟩ => .recipient x
  | ⟨.reentry, x⟩ => .reentry x

theorem legacy_failure_stage (f : Failure (fromLegacy p)) :
    (legacyFailure p f).stage = f.1.failureStage := by
  rcases f with ⟨t, x⟩; cases t <;> rfl

theorem runObserved_legacy (g : G) :
    mapOutcome (legacyFailure p) id (runObserved (fromLegacy p) g) =
      p.runObserved g := by
  cases hd : p.deltaZero g with
  | none => simp [runObserved, fromLegacy, GM.GenerativePipeline.runObserved,
      hd, mapOutcome, legacyFailure]
  | some d =>
    cases hk : p.kappa d with
    | none => simp [runObserved, fromLegacy, GM.GenerativePipeline.runObserved,
        hd, hk, mapOutcome, legacyFailure]
    | some k =>
      cases hb : p.burden k with
      | none => simp [runObserved, fromLegacy, GM.GenerativePipeline.runObserved,
          hd, hk, hb, mapOutcome, legacyFailure]
      | some b =>
        cases hu : p.upsilon b with
        | none => simp [runObserved, fromLegacy, GM.GenerativePipeline.runObserved,
            hd, hk, hb, hu, mapOutcome, legacyFailure]
        | some u =>
          cases ht : p.tau u with
          | none => simp [runObserved, fromLegacy, GM.GenerativePipeline.runObserved,
              hd, hk, hb, hu, ht, mapOutcome, legacyFailure]
          | some t =>
            cases hs : p.sigma t with
            | none => simp [runObserved, fromLegacy, GM.GenerativePipeline.runObserved,
                hd, hk, hb, hu, ht, hs, mapOutcome, legacyFailure]
            | some s =>
              cases ho : p.omega s with
              | none => simp [runObserved, fromLegacy, GM.GenerativePipeline.runObserved,
                  hd, hk, hb, hu, ht, hs, ho, mapOutcome, legacyFailure]
              | some o =>
                cases hr : p.recipient o <;>
                  simp [runObserved, fromLegacy, GM.GenerativePipeline.runObserved,
                    hd, hk, hb, hu, ht, hs, ho, hr, mapOutcome, legacyFailure]

theorem runObservedWithReentry_legacy (g : G) :
    mapOutcome (legacyFailure p) id (runObservedWithReentry (fromLegacy p) g) =
      p.runObservedWithReentry g := by
  unfold runObservedWithReentry GM.GenerativePipeline.runObservedWithReentry
  rw [← runObserved_legacy p g]
  cases runObserved (fromLegacy p) g with
  | unlawful f => rfl
  | lawful q =>
    simp only [mapOutcome, id_eq, fromLegacy]
    cases p.reentry q <;> rfl

theorem runWithReentry_legacy (g : G) :
    runWithReentry (fromLegacy p) g = p.runWithReentry g := by
  unfold runWithReentry GM.GenerativePipeline.runWithReentry
  rw [← runObservedWithReentry_legacy p g]
  cases runObservedWithReentry (fromLegacy p) g <;> rfl

def legacyBurdenReadout : BurdenReadout (fromLegacy p) M X E := id
end Legacy

#print axioms runObserved_natural
#print axioms runObservedWithReentry_natural
#print axioms runWithReentry_natural
#print axioms failure_domain_iff
#print axioms burden_profile_square
#print axioms imageEquiv_val
#print axioms runObserved_legacy
#print axioms runObservedWithReentry_legacy
#print axioms runWithReentry_legacy
end GM.RetainedBurdenPipeline
