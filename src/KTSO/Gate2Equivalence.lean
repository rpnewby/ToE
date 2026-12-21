import KTSO.NativeProvenance

/-!
# Gate 2 draft: observation and equivalence. Not frozen.

Functional continuations: retained-state future equivalence (`StateFutureEq`)
is an equivalence relation, stable under every attempted step (lawful re-entry
and residue continuation alike) and under every finite route.

Relational continuations (P17's native form): future equivalence is labelled
bisimulation over the one-step successor sets, with refusal labels matched
exactly. It is an equivalence relation.

Not yet covered: state-dependent attempts in the relational case (P17's
`Attempt r` depends on the record), which need an attempt-matching relation.
-/

namespace GM.Gate2Equivalence

open GM.RetainedBurdenPipeline GM.NativeRetained

universe u

section Functional

variable {S A : Type u} (C : Continuation S A)

theorem stateFutureEq_equivalence : Equivalence (StateFutureEq C) :=
  ⟨fun _ _ => rfl, fun h route => (h route).symm, fun h₁ h₂ route => (h₁ route).trans (h₂ route)⟩

/-- The retained state reached along a route. -/
def endState : S → List A → S
  | s, [] => s
  | s, a :: route => endState (cycle C s a).2 route

/-- Stable under composition of attempted steps, including re-entry and
residue continuation. -/
theorem stateFutureEq_route_stable {s t : S} (h : StateFutureEq C s t) :
    ∀ route, StateFutureEq C (endState C s route) (endState C t route) := by
  intro route
  induction route generalizing s t with
  | nil => exact h
  | cons a route ih => exact ih (stateFutureEq_step h a)

/-- Equivalent states produce the same history, hence the same refusals and
the same retained states, along every route. -/
theorem stateFutureEq_history {s t : S} (h : StateFutureEq C s t) (route : List A) :
    history C s route = history C t route := h route

end Functional

section Relational

variable {S A L : Type u} (step : A → S → Set (L × S))

/-- Labelled bisimulation: refusal labels match exactly and successors stay related. -/
def Bisim (R : S → S → Prop) : Prop :=
  ∀ s t, R s t → ∀ a,
    (∀ o ∈ step a s, ∃ o' ∈ step a t, o.1 = o'.1 ∧ R o.2 o'.2) ∧
    (∀ o' ∈ step a t, ∃ o ∈ step a s, o.1 = o'.1 ∧ R o.2 o'.2)

/-- Relational future equivalence. -/
def RFutureEq (s t : S) : Prop := ∃ R, Bisim step R ∧ R s t

theorem bisim_eq : Bisim step (· = ·) := by
  intro s t h a
  subst h
  exact ⟨fun o ho => ⟨o, ho, rfl, rfl⟩, fun o ho => ⟨o, ho, rfl, rfl⟩⟩

theorem bisim_symm {R : S → S → Prop} (h : Bisim step R) : Bisim step (fun s t => R t s) := by
  intro s t hst a
  obtain ⟨h1, h2⟩ := h t s hst a
  refine ⟨fun o ho => ?_, fun o' ho' => ?_⟩
  · obtain ⟨o', ho', hl, hr⟩ := h2 o ho
    exact ⟨o', ho', hl.symm, hr⟩
  · obtain ⟨o, ho, hl, hr⟩ := h1 o' ho'
    exact ⟨o, ho, hl.symm, hr⟩

theorem bisim_comp {R Q : S → S → Prop} (hR : Bisim step R) (hQ : Bisim step Q) :
    Bisim step (fun s u => ∃ t, R s t ∧ Q t u) := by
  intro s u ⟨t, hst, htu⟩ a
  obtain ⟨r1, r2⟩ := hR s t hst a
  obtain ⟨q1, q2⟩ := hQ t u htu a
  refine ⟨fun o ho => ?_, fun o'' ho'' => ?_⟩
  · obtain ⟨o', ho', hl, hr⟩ := r1 o ho
    obtain ⟨o'', ho'', hl', hq⟩ := q1 o' ho'
    exact ⟨o'', ho'', hl.trans hl', o'.2, hr, hq⟩
  · obtain ⟨o', ho', hl', hq⟩ := q2 o'' ho''
    obtain ⟨o, ho, hl, hr⟩ := r2 o' ho'
    exact ⟨o, ho, hl.trans hl', o'.2, hr, hq⟩

theorem rFutureEq_equivalence : Equivalence (RFutureEq step) :=
  ⟨fun s => ⟨(· = ·), bisim_eq step, rfl⟩,
   fun ⟨R, hR, h⟩ => ⟨fun s t => R t s, bisim_symm step hR, h⟩,
   fun ⟨R, hR, h₁⟩ ⟨Q, hQ, h₂⟩ => ⟨_, bisim_comp step hR hQ, _, h₁, h₂⟩⟩

/-- Relational equivalence is stable under each attempted step: every
successor of one side is matched by an equivalent successor of the other. -/
theorem rFutureEq_step {s t : S} (h : RFutureEq step s t) (a : A) :
    ∀ o ∈ step a s, ∃ o' ∈ step a t, o.1 = o'.1 ∧ RFutureEq step o.2 o'.2 := by
  obtain ⟨R, hR, hst⟩ := h
  intro o ho
  obtain ⟨o', ho', hl, hr⟩ := (hR s t hst a).1 o ho
  exact ⟨o', ho', hl, R, hR, hr⟩

end Relational

end GM.Gate2Equivalence

#print axioms GM.Gate2Equivalence.stateFutureEq_equivalence
#print axioms GM.Gate2Equivalence.stateFutureEq_route_stable
#print axioms GM.Gate2Equivalence.rFutureEq_equivalence
#print axioms GM.Gate2Equivalence.rFutureEq_step
