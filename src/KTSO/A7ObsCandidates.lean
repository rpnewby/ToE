/-
A7 and observation-contract candidates (analysis only, not a decision).
Relational systems: step s a l s' means attempt a from s can yield outcome
label l and retained successor s'.
-/
namespace KTSO.A7ObsCandidates

abbrev Rel (S A L : Type) := S → A → L → S → Prop

/-- Cross-carrier labelled bisimulation (attempts and labels matched exactly). -/
def Bisim2 {X Y A L : Type} (sx : Rel X A L) (sy : Rel Y A L) (R : X → Y → Prop) : Prop :=
  ∀ x y, R x y →
    (∀ a l x', sx x a l x' → ∃ y', sy y a l y' ∧ R x' y') ∧
    (∀ a l y', sy y a l y' → ∃ x', sx x a l x' ∧ R x' y')

/-- A7 candidate: every attempt has at least one outcome. Termination is a
label, never an empty successor set. -/
def Total {S A L : Type} (st : Rel S A L) : Prop := ∀ s a, ∃ l s', st s a l s'

/-- Why totality matters: with no outcomes, every pair of states is bisimilar,
so successful and refused systems collapse. -/
theorem empty_collapses {X Y A L : Type} :
    Bisim2 (fun (_ : X) (_ : A) (_ : L) (_ : X) => False)
           (fun (_ : Y) (_ : A) (_ : L) (_ : Y) => False) (fun _ _ => True) :=
  fun _ _ _ => ⟨fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩

/-- Inert extension N x G: G is carried unchanged and never read. -/
def inert {S A L G : Type} (st : Rel S A L) : Rel (S × G) A L :=
  fun x a l x' => st x.1 a l x'.1 ∧ x'.2 = x.2

/-- Observation-contract candidate: relational bisimulation identifies an inert
extension with its base, which retained-state equality cannot do. -/
theorem inert_bisim {S A L G : Type} (st : Rel S A L) :
    Bisim2 (inert (G := G) st) st (fun x y => x.1 = y) := by
  intro x y hxy
  subst hxy
  constructor
  · intro a l x' ⟨h, _⟩
    exact ⟨x'.1, h, rfl⟩
  · intro a l y' h
    exact ⟨(y', x.2), ⟨h, rfl⟩, rfl⟩

theorem inert_total {S A L G : Type} (st : Rel S A L) (h : Total st) :
    Total (inert (G := G) st) := by
  intro x a
  obtain ⟨l, s', hs⟩ := h x.1 a
  exact ⟨l, (s', x.2), hs, rfl⟩

end KTSO.A7ObsCandidates
