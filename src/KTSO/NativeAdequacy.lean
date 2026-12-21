import KTSO.NativeContinuation

/-!
# A7 canonicity, FiniteKTSO replay and trace adequacy. Draft, not frozen.

1. `restart_not_determined`: the pipeline does not fix how a reborn object
   becomes the next retained state. Two restart maps on the same pipeline give
   different futures, so A7's identity restart is a premise, not a consequence.
2. `finite_continues_after_refusal`: FiniteKTSO's native future continues from
   the retained residue after a refusal. The derived trace stops at the first
   refusal, so the two do not agree in general.
3. `post_burden_determined`: in the kernel's profile-only interface everything
   after the burden phase depends on the run only through the burden profile.
   A retained state cannot pass through Δ_b → Υ, so FiniteKTSO cannot be restated
   as a continuation pipeline on this interface without encoding its state in
   the burden types.
4. `static_trace_conceals_state`: identical derived traces can come from
   distinct retained states.
-/

namespace GM.NativeAdequacy

open GenerativePipeline GM.NativeContinuation GM.FiniteKTSO

universe u

section Via

variable {S A R DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient : Type u}
  [LE M] [LE X] [LE E]

/-- One cycle with an explicit restart from the reborn object. -/
def cycleVia
    (P : GenerativePipeline (S × A) DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient R)
    (restart : R → S) (s : S) (a : A) : Except FailureStage S :=
  match P.runObservedWithReentry (s, a) with
  | .lawful r => .ok (restart r)
  | .unlawful res => .error res.stage

def traceVia
    (P : GenerativePipeline (S × A) DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient R)
    (restart : R → S) : S → List A → Obs
  | _, [] => .done
  | s, a :: route =>
      match cycleVia P restart s a with
      | .error st => .refused 0 st
      | .ok s' => (traceVia P restart s' route).shift

end Via

/-- The restart is not determined by the pipeline. -/
theorem restart_not_determined : traceVia gate id ≠ traceVia gate (fun b => !b) := by
  intro h
  have h1 := congrFun (congrFun h true) [(), ()]
  exact absurd h1 (by decide)

/-- FiniteKTSO continues from the retained residue after a refusal. -/
theorem finite_continues_after_refusal :
    ∃ g : Grammar, ∃ s : State,
      futureTrace g s 0 = .unlawful ∧ futureTrace g s 1 = .lawful :=
  ⟨⟨.toggleR, .toggleFByR, .toggleThetaByF, .toggleRByG⟩,
    ⟨false, false, false, true⟩, by decide, by decide⟩

section Erasure

variable {Genesis DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient Reborn : Type u}
  [LE M] [LE X] [LE E]

/-- After the burden phase a lawful run depends only on the burden profile. -/
theorem post_burden_determined
    {P : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn}
    {g₁ g₂ : Genesis} {r₁ r₂ : Recipient}
    (w₁ : P.Witness g₁ r₁) (w₂ : P.Witness g₂ r₂)
    (hb : w₁.burdenValue = w₂.burdenValue) : r₁ = r₂ := by
  have h1 := w₁.upsilon_eq
  rw [hb, w₂.upsilon_eq] at h1
  have hu := (Option.some.inj h1).symm
  have h2 := w₁.tau_eq
  rw [hu, w₂.tau_eq] at h2
  have ht := (Option.some.inj h2).symm
  have h3 := w₁.sigma_eq
  rw [ht, w₂.sigma_eq] at h3
  have hs := (Option.some.inj h3).symm
  have h4 := w₁.omega_eq
  rw [hs, w₂.omega_eq] at h4
  have ho := (Option.some.inj h4).symm
  have h5 := w₁.recipient_eq
  rw [ho, w₂.recipient_eq] at h5
  exact (Option.some.inj h5).symm

end Erasure

/-- Identical derived traces from distinct retained states. -/
theorem static_trace_conceals_state :
    trace static true = trace static false ∧ true ≠ false := by
  refine ⟨?_, by decide⟩
  funext route
  rw [static_trace_constant, static_trace_constant]

end GM.NativeAdequacy

#print axioms GM.NativeAdequacy.restart_not_determined
#print axioms GM.NativeAdequacy.finite_continues_after_refusal
#print axioms GM.NativeAdequacy.post_burden_determined
#print axioms GM.NativeAdequacy.static_trace_conceals_state
