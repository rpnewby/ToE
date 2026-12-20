import KTSO.GMFormalKernel.Factorization
import Mathlib.Logic.Relation

/-!
# GM future-quotient kernel

The theorems here isolate the classical logical core of several GM claims:
future adequacy is factorisation through an exposed carrier; equality of a
declared trace defines its coarsest sufficient quotient; enlarging a family of
future tests refines that quotient; quotient-preserving test selection is the
pair-separation/set-cover condition; and equality along generating critical
replacements extends to their equivalence closure.
-/

universe u v w z

namespace GM

def FutureAdequate {R : Type u} {Q : Type v} {O : Type w}
    (trace : R → O) (exposed : R → Q) : Prop :=
  FactorsThrough trace exposed

theorem futureAdequate_iff_fiber_constant
    {R : Type u} {Q : Type v} {O : Type w} [Nonempty O]
    (trace : R → O) (exposed : R → Q) :
    FutureAdequate trace exposed ↔
      ∀ r s, exposed r = exposed s → trace r = trace s := by
  exact factorsThrough_iff_fiber_constant trace exposed

def futureSetoid {R : Type u} {O : Type v} (trace : R → O) : Setoid R where
  r := fun r r' => trace r = trace r'
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun h₁ h₂ => h₁.trans h₂
  }

def FutureQuotient {R : Type u} {O : Type v} (trace : R → O) :=
  Quotient (futureSetoid trace)

def futureClass {R : Type u} {O : Type v} (trace : R → O) (r : R) :
    FutureQuotient trace :=
  Quotient.mk (futureSetoid trace) r

theorem futureClass_eq_iff
    {R : Type u} {O : Type v} (trace : R → O) (r s : R) :
    futureClass trace r = futureClass trace s ↔ trace r = trace s := by
  constructor
  · intro h
    have related : (futureSetoid trace).r r s := Quotient.exact h
    change trace r = trace s at related
    exact related
  · intro h
    apply Quotient.sound
    change trace r = trace s
    exact h

theorem sufficient_carrier_refines_futureQuotient
    {R : Type u} {Q : Type v} {O : Type w}
    (trace : R → O) (carrier : R → Q) (decode : Q → O)
    (recovers : ∀ r, decode (carrier r) = trace r)
    {r s : R} (sameCarrier : carrier r = carrier s) :
    futureClass trace r = futureClass trace s := by
  apply (futureClass_eq_iff trace r s).2
  rw [← recovers r, ← recovers s, sameCarrier]

def ActiveCurvature {R : Type u} {O : Type v}
    (trace : R → O) (rXY rYX : R) : Prop :=
  trace rXY ≠ trace rYX

theorem activeCurvature_iff_futureQuotient_separates
    {R : Type u} {O : Type v} (trace : R → O) (rXY rYX : R) :
    ActiveCurvature trace rXY rYX ↔
      futureClass trace rXY ≠ futureClass trace rYX := by
  constructor
  · intro hTrace hClass
    exact hTrace ((futureClass_eq_iff trace rXY rYX).1 hClass)
  · intro hClass hTrace
    exact hClass ((futureClass_eq_iff trace rXY rYX).2 hTrace)

def SameTrace {R : Type u} {β : Type v} {O : Type w}
    (observe : β → R → O) (family : Set β) (r s : R) : Prop :=
  ∀ ⦃test⦄, test ∈ family → observe test r = observe test s

def Signature {R : Type u} {β : Type v} {O : Type w}
    (observe : β → R → O) (family : Set β) (r : R) :
    {test // test ∈ family} → O :=
  fun test => observe test.1 r

theorem signature_eq_iff_sameTrace
    {R : Type u} {β : Type v} {O : Type w}
    (observe : β → R → O) (family : Set β) (r s : R) :
    Signature observe family r = Signature observe family s ↔
      SameTrace observe family r s := by
  constructor
  · intro h test htest
    exact congrFun h ⟨test, htest⟩
  · intro h
    funext test
    exact h test.property

theorem futureFamily_monotone
    {R : Type u} {β : Type v} {O : Type w}
    (observe : β → R → O) {small large : Set β}
    (included : small ⊆ large) {r s : R}
    (sameLarge : SameTrace observe large r s) :
    SameTrace observe small r s := by
  intro test htest
  exact sameLarge (included htest)

theorem largerFamilyAdequate_implies_smallerFamilyAdequate
    {R : Type u} {Q : Type v} {β : Type w} {O : Type z}
    (observe : β → R → O) (carrier : R → Q) {small large : Set β}
    (included : small ⊆ large)
    (adequateLarge : FutureAdequate (Signature observe large) carrier) :
    FutureAdequate (Signature observe small) carrier := by
  change FactorsThrough (Signature observe large) carrier at adequateLarge
  change FactorsThrough (Signature observe small) carrier
  rcases adequateLarge with ⟨decode, hdecode⟩
  refine ⟨fun q test => decode q ⟨test.1, included test.2⟩, ?_⟩
  funext r
  funext test
  have atR := congrFun hdecode r
  have atTest := congrFun atR ⟨test.1, included test.2⟩
  simpa [Signature, Function.comp_apply] using atTest

def Distinguishes {R : Type u} {β : Type v} {O : Type w}
    (observe : β → R → O) (test : β) (r s : R) : Prop :=
  observe test r ≠ observe test s

def QuotientPreserving {R : Type u} {β : Type v} {O : Type w}
    (observe : β → R → O) (full retained : Set β) : Prop :=
  ∀ r s, SameTrace observe retained r s ↔ SameTrace observe full r s

def CoversFullDistinctions {R : Type u} {β : Type v} {O : Type w}
    (observe : β → R → O) (full retained : Set β) : Prop :=
  ∀ r s,
    (∃ test ∈ full, Distinguishes observe test r s) →
      ∃ test ∈ retained, Distinguishes observe test r s

theorem quotientPreserving_iff_coversFullDistinctions
    {R : Type u} {β : Type v} {O : Type w}
    (observe : β → R → O) {full retained : Set β}
    (included : retained ⊆ full) :
    QuotientPreserving observe full retained ↔
      CoversFullDistinctions observe full retained := by
  constructor
  · intro preserves r s hFull
    by_contra noRetainedWitness
    have sameRetained : SameTrace observe retained r s := by
      intro test htest
      by_contra different
      exact noRetainedWitness ⟨test, htest, different⟩
    have sameFull := (preserves r s).1 sameRetained
    obtain ⟨test, htest, different⟩ := hFull
    exact different (sameFull htest)
  · intro covers r s
    constructor
    · intro sameRetained test htest
      by_contra different
      obtain ⟨witness, hwitness, separated⟩ := covers r s ⟨test, htest, different⟩
      exact separated (sameRetained hwitness)
    · intro sameFull test htest
      exact sameFull (included htest)

theorem eqvGen_preserves_observation
    {Path : Type u} {O : Type v} {step : Path → Path → Prop}
    (observe : Path → O)
    (generatorInvariant : ∀ ⦃p q⦄, step p q → observe p = observe q)
    {p q : Path} (derivation : Relation.EqvGen step p q) :
    observe p = observe q := by
  induction derivation with
  | rel x y h => exact generatorInvariant h
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

end GM
