import KTSO.A7ObsCandidates

/-!
Uniform dependent attempt matching (responds to r2/r3 item 5). Conditional
draft. The matching attempt is chosen before outcomes are quantified and must
reproduce the complete outcome behaviour of the attempt it matches, so
outcome nondeterminism cannot be traded for attempt choice.
-/
namespace KTSO.UniformDepBisim
open KTSO.A7ObsCandidates

abbrev DRel (S : Type) (A : S → Type) (L : Type) := (s : S) → A s → L → S → Prop

/-- Attempt `a` at `x` and attempt `b` at `y` have matching outcome behaviour
up to `R`. -/
def Matches {X Y L : Type} {AX : X → Type} {AY : Y → Type}
    (sx : DRel X AX L) (sy : DRel Y AY L) (R : X → Y → Prop)
    (x : X) (a : AX x) (y : Y) (b : AY y) : Prop :=
  (∀ l x', sx x a l x' → ∃ y', sy y b l y' ∧ R x' y') ∧
  (∀ l y', sy y b l y' → ∃ x', sx x a l x' ∧ R x' y')

def UBisim {X Y K L : Type} {AX : X → Type} {AY : Y → Type}
    (lx : ∀ x, AX x → K) (ly : ∀ y, AY y → K)
    (sx : DRel X AX L) (sy : DRel Y AY L) (R : X → Y → Prop) : Prop :=
  ∀ x y, R x y →
    (∀ a, ∃ b, ly y b = lx x a ∧ Matches sx sy R x a y b) ∧
    (∀ b, ∃ a, lx x a = ly y b ∧ Matches sx sy R x a y b)

/-- With state-independent attempts and identity labels, uniform matching is
exactly the existing Bisim2. -/
theorem ubisim_const_iff {X Y A L : Type} (sx : Rel X A L) (sy : Rel Y A L)
    (R : X → Y → Prop) :
    UBisim (AX := fun _ => A) (AY := fun _ => A) (fun _ a => a) (fun _ a => a)
      sx sy R ↔ Bisim2 sx sy R := by
  constructor
  · intro h x y hr
    obtain ⟨f, _⟩ := h x y hr
    refine ⟨fun a l x' hs => ?_, fun a l y' hs => ?_⟩
    · obtain ⟨b, hb, m, _⟩ := f a
      have hb' : b = a := hb
      subst hb'
      exact m l x' hs
    · obtain ⟨b, hb, _, m⟩ := f a
      have hb' : b = a := hb
      subst hb'
      exact m l y' hs
  · intro h x y hr
    obtain ⟨f, g⟩ := h x y hr
    exact ⟨fun a => ⟨a, rfl, f a, g a⟩, fun b => ⟨b, rfl, f b, g b⟩⟩

/-- r2's counterexample: X has one attempt yielding outcome 0 or 1; Y has two
attempts with the same label, one yielding only 0 and one only 1. Uniform
matching rejects every relation that relates the two start states. -/
def xs : DRel Unit (fun _ => Unit) Bool := fun _ _ _ _ => True
def ys : DRel Unit (fun _ => Bool) Bool := fun _ b l _ => l = b

theorem counterexample_rejected (R : Unit → Unit → Prop) (hr : R () ()) :
    ¬ UBisim (fun _ _ => ()) (fun _ _ => ()) xs ys R := by
  intro h
  obtain ⟨f, _⟩ := h () () hr
  obtain ⟨b, _, m, _⟩ := f ()
  cases b
  · obtain ⟨y', hy, _⟩ := m true () trivial
    exact Bool.noConfusion hy
  · obtain ⟨y', hy, _⟩ := m false () trivial
    exact Bool.noConfusion hy

/-- Uniform dependent bisimulations compose. -/
theorem ubisim_comp {X Y Z K L : Type} {AX : X → Type} {AY : Y → Type} {AZ : Z → Type}
    {lx : ∀ x, AX x → K} {ly : ∀ y, AY y → K} {lz : ∀ z, AZ z → K}
    {sx : DRel X AX L} {sy : DRel Y AY L} {sz : DRel Z AZ L}
    {R : X → Y → Prop} {Q : Y → Z → Prop}
    (h1 : UBisim lx ly sx sy R) (h2 : UBisim ly lz sy sz Q) :
    UBisim lx lz sx sz (fun x z => ∃ y, R x y ∧ Q y z) := by
  intro x z ⟨y, hr, hq⟩
  obtain ⟨f1, g1⟩ := h1 x y hr
  obtain ⟨f2, g2⟩ := h2 y z hq
  refine ⟨fun a => ?_, fun c => ?_⟩
  · obtain ⟨b, eb, m1f, m1b⟩ := f1 a
    obtain ⟨c, ec, m2f, m2b⟩ := f2 b
    refine ⟨c, ec.trans eb, fun l x' hs => ?_, fun l z' hs => ?_⟩
    · obtain ⟨y', hy, hr'⟩ := m1f l x' hs
      obtain ⟨z', hz, hq'⟩ := m2f l y' hy
      exact ⟨z', hz, y', hr', hq'⟩
    · obtain ⟨y', hy, hq'⟩ := m2b l z' hs
      obtain ⟨x', hx, hr'⟩ := m1b l y' hy
      exact ⟨x', hx, y', hr', hq'⟩
  · obtain ⟨b, eb, m2f, m2b⟩ := g2 c
    obtain ⟨a, ea, m1f, m1b⟩ := g1 b
    refine ⟨a, ea.trans eb, fun l x' hs => ?_, fun l z' hs => ?_⟩
    · obtain ⟨y', hy, hr'⟩ := m1f l x' hs
      obtain ⟨z', hz, hq'⟩ := m2f l y' hy
      exact ⟨z', hz, y', hr', hq'⟩
    · obtain ⟨y', hy, hq'⟩ := m2b l z' hs
      obtain ⟨x', hx, hr'⟩ := m1b l y' hy
      exact ⟨x', hx, y', hr', hq'⟩

end KTSO.UniformDepBisim
