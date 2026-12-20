/-
A5/A6 on the relational interface (candidate, conditional on the A7 and
observation-contract candidates). The future observation (finite may-traces)
is defined independently of the equivalence, so A5 is not definitional.
-/
import KTSO.A7ObsCandidates

namespace KTSO.A56RelCandidate
open KTSO.A7ObsCandidates

/-- Independent future observation: finite attempt/outcome traces. -/
inductive Trace {S A L : Type} (st : Rel S A L) : S → List (A × L) → Prop
  | nil (s : S) : Trace st s []
  | cons (s : S) (a : A) (l : L) (s' : S) (w : List (A × L)) :
      st s a l s' → Trace st s' w → Trace st s ((a, l) :: w)

/-- A5 candidate: related states have the same future observations. -/
theorem a5_traces {X Y A L : Type} {sx : Rel X A L} {sy : Rel Y A L}
    {R : X → Y → Prop} (h : Bisim2 sx sy R) :
    ∀ x w, Trace sx x w → ∀ y, R x y → Trace sy y w := by
  intro x w ht
  induction ht with
  | nil s => intro y _; exact Trace.nil y
  | cons s a l s' w hs _ ih =>
    intro y hr
    obtain ⟨y', hy, hr'⟩ := (h s y hr).1 a l s' hs
    exact Trace.cons y a l y' w hy (ih y' hr')

/-- A6 candidate: after any outcome (re-entry included), relatedness persists. -/
theorem a6_step {X Y A L : Type} {sx : Rel X A L} {sy : Rel Y A L}
    {R : X → Y → Prop} (h : Bisim2 sx sy R) {x y} (hr : R x y)
    {a l x'} (hs : sx x a l x') : ∃ y', sy y a l y' ∧ R x' y' :=
  (h x y hr).1 a l x' hs

/-- Non-vacuity: different outcomes are observed, so the law is not satisfied
by collapsing everything (contrast empty_collapses, excluded by Total). -/
theorem traces_separate :
    ¬ Trace (fun (_ : Unit) (_ : Unit) (l : Bool) (_ : Unit) => l = true) ()
        [((), false)] := by
  intro h
  cases h with
  | cons _ _ _ _ _ hs _ => exact Bool.noConfusion hs

end KTSO.A56RelCandidate
