/-
A4 candidate (analysis only, not a decision). Draft for Rob's A4 ruling.

Candidate A4-profile: the burden carrier is read through an injective profile
over a test family T, and some two burdens are incomparable pointwise.
This excludes any burden carrier read through a single test (a scalar),
Bool included, and admits a two-test profile.
-/
namespace KTSO.A4Candidates

structure BurdenProfile (B : Type) where
  T : Type
  read : B → T → Nat
  inj : ∀ b c, read b = read c → b = c

def ple {B : Type} (bp : BurdenProfile B) (b c : B) : Prop :=
  ∀ t, bp.read b t ≤ bp.read c t

/-- Non-scalar: two burdens incomparable in the pointwise profile order. -/
def NonScalar {B : Type} (bp : BurdenProfile B) : Prop :=
  ∃ b c, ¬ ple bp b c ∧ ¬ ple bp c b

/-- A single-test profile is never non-scalar. -/
theorem single_test_scalar {B : Type} (bp : BurdenProfile B)
    (hT : ∀ t u : bp.T, t = u) : ¬ NonScalar bp := by
  intro ⟨b, c, h1, h2⟩
  by_cases hne : Nonempty bp.T
  · obtain ⟨t0⟩ := hne
    rcases Nat.le_total (bp.read b t0) (bp.read c t0) with h | h
    · exact h1 (fun t => by rw [hT t t0]; exact h)
    · exact h2 (fun t => by rw [hT t t0]; exact h)
  · exact h1 (fun t => absurd ⟨t⟩ hne)

/-- Bool read as one scalar test. -/
def boolScalar : BurdenProfile Bool where
  T := Unit
  read b _ := if b then 1 else 0
  inj b c h := by
    have := congrFun h ()
    cases b <;> cases c <;> simp_all

theorem bool_rejected : ¬ NonScalar boolScalar :=
  single_test_scalar boolScalar (fun _ _ => rfl)

/-- Two independent tests. -/
def pairProfile : BurdenProfile (Bool × Bool) where
  T := Bool
  read p t := if t then (if p.1 then 1 else 0) else (if p.2 then 1 else 0)
  inj b c h := by
    have h1 := congrFun h true
    have h2 := congrFun h false
    obtain ⟨b1, b2⟩ := b
    obtain ⟨c1, c2⟩ := c
    cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> simp_all

theorem pair_admitted : NonScalar pairProfile :=
  ⟨(true, false), (false, true),
    fun h => absurd (h true) (by decide),
    fun h => absurd (h false) (by decide)⟩

end KTSO.A4Candidates
