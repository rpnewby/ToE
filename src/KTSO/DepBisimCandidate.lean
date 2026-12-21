/-
Dependent attempt matching candidate (analysis only; assumes the relational
bisimulation contract candidate in A7ObsCandidates). Attempts available at a
state form a state-dependent type; they are matched through an observable
attempt label, never through the inaccessible attempt term itself.
-/
import KTSO.A7ObsCandidates

namespace KTSO.DepBisimCandidate
open KTSO.A7ObsCandidates

abbrev DRel (S : Type) (A : S → Type) (L : Type) := (s : S) → A s → L → S → Prop

def DBisim2 {X Y K L : Type} {AX : X → Type} {AY : Y → Type}
    (lx : ∀ x, AX x → K) (ly : ∀ y, AY y → K)
    (sx : DRel X AX L) (sy : DRel Y AY L) (R : X → Y → Prop) : Prop :=
  ∀ x y, R x y →
    (∀ a l x', sx x a l x' → ∃ b y', ly y b = lx x a ∧ sy y b l y' ∧ R x' y') ∧
    (∀ b l y', sy y b l y' → ∃ a x', lx x a = ly y b ∧ sx x a l x' ∧ R x' y')

/-- The state-independent case is exactly the existing Bisim2. -/
theorem dbisim_const_iff {X Y A L : Type} (sx : Rel X A L) (sy : Rel Y A L)
    (R : X → Y → Prop) :
    DBisim2 (AX := fun _ => A) (AY := fun _ => A) (fun _ a => a) (fun _ a => a)
      sx sy R ↔ Bisim2 sx sy R := by
  constructor
  · intro h x y hr
    obtain ⟨h1, h2⟩ := h x y hr
    refine ⟨fun a l x' hs => ?_, fun a l y' hs => ?_⟩
    · obtain ⟨b, y', hb, hy, hr'⟩ := h1 a l x' hs
      have hb' : b = a := hb
      subst hb'
      exact ⟨y', hy, hr'⟩
    · obtain ⟨a', x', ha, hx, hr'⟩ := h2 a l y' hs
      have ha' : a' = a := ha
      subst ha'
      exact ⟨x', hx, hr'⟩
  · intro h x y hr
    obtain ⟨h1, h2⟩ := h x y hr
    refine ⟨fun a l x' hs => ?_, fun b l y' hs => ?_⟩
    · obtain ⟨y', hy, hr'⟩ := h1 a l x' hs
      exact ⟨a, y', rfl, hy, hr'⟩
    · obtain ⟨x', hx, hr'⟩ := h2 b l y' hs
      exact ⟨b, x', rfl, hx, hr'⟩

/-- Composition: dependent bisimulations compose. -/
theorem dbisim_comp {X Y Z K L : Type} {AX : X → Type} {AY : Y → Type} {AZ : Z → Type}
    {lx : ∀ x, AX x → K} {ly : ∀ y, AY y → K} {lz : ∀ z, AZ z → K}
    {sx : DRel X AX L} {sy : DRel Y AY L} {sz : DRel Z AZ L}
    {R : X → Y → Prop} {Q : Y → Z → Prop}
    (h1 : DBisim2 lx ly sx sy R) (h2 : DBisim2 ly lz sy sz Q) :
    DBisim2 lx lz sx sz (fun x z => ∃ y, R x y ∧ Q y z) := by
  intro x z ⟨y, hr, hq⟩
  obtain ⟨f1, b1⟩ := h1 x y hr
  obtain ⟨f2, b2⟩ := h2 y z hq
  refine ⟨fun a l x' hs => ?_, fun c l z' hs => ?_⟩
  · obtain ⟨b, y', eb, hy, hr'⟩ := f1 a l x' hs
    obtain ⟨c, z', ec, hz, hq'⟩ := f2 b l y' hy
    exact ⟨c, z', ec.trans eb, hz, y', hr', hq'⟩
  · obtain ⟨b, y', eb, hy, hq'⟩ := b2 c l z' hs
    obtain ⟨a, x', ea, hx, hr'⟩ := b1 b l y' hy
    exact ⟨a, x', ea.trans eb, hx, y', hr', hq'⟩

end KTSO.DepBisimCandidate
