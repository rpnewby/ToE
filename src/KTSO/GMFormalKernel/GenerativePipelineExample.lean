import KTSO.GMFormalKernel.GenerativePipeline

/-!
# Non-vacuity witness for the canonical GM pipeline

This is intentionally small.  It instantiates every interface of the canonical
axis, supplies an exact singleton burden frontier, executes re-entry, and then
applies `certified_pipeline_reentry_sound`.  Its purpose is to ensure that the
master theorem is constructively inhabitable rather than satisfied only by an
empty premise set.
-/

namespace GM.CanonicalExample

open GenerativePipeline

def canonicalDag : GenesisDAG where
  Node := Nat
  edge left right := right = left + 1
  genesis := 0
  depth := id
  genesis_depth := rfl
  edge_increases_depth := by
    intro left right edge
    change left < right
    omega

def canonicalAxis : KTSOAxis canonicalDag where
  genesisNode := (0 : Nat)
  deltaZeroNode := (1 : Nat)
  kappaNode := (2 : Nat)
  burdenNode := (3 : Nat)
  upsilonNode := (4 : Nat)
  tauNode := (5 : Nat)
  sigmaNode := (6 : Nat)
  omegaNode := (7 : Nat)
  recipientNode := (8 : Nat)
  reentryNode := (9 : Nat)
  genesis_eq := rfl
  genesis_deltaZero := by change (1 : Nat) = 0 + 1; rfl
  deltaZero_kappa := by change (2 : Nat) = 1 + 1; rfl
  kappa_burden := by change (3 : Nat) = 2 + 1; rfl
  burden_upsilon := by change (4 : Nat) = 3 + 1; rfl
  upsilon_tau := by change (5 : Nat) = 4 + 1; rfl
  tau_sigma := by change (6 : Nat) = 5 + 1; rfl
  sigma_omega := by change (7 : Nat) = 6 + 1; rfl
  omega_recipient := by change (8 : Nat) = 7 + 1; rfl
  recipient_reentry := by change (9 : Nat) = 8 + 1; rfl

def zeroBurden : Burden Nat Nat Nat :=
  ⟨0, 0, 0⟩

def zeroFrontier : BurdenAntichain Nat Nat Nat where
  carrier := {zeroBurden}
  incomparable := by
    intro left leftIn right rightIn different
    rw [Set.mem_singleton_iff] at leftIn rightIn
    subst left
    subst right
    exact (different rfl).elim

def unitPipeline :
    GenerativePipeline Unit Unit Unit Nat Nat Nat
      Unit Unit Unit Unit Unit Unit where
  ktso := canonicalDag
  axis := canonicalAxis
  deltaZero := fun _ => some ()
  kappa := fun _ => some ()
  burden := fun _ => some (.known zeroFrontier)
  upsilon := fun _ => some ()
  tau := fun _ => some ()
  sigma := fun _ => some ()
  omega := fun _ => some ()
  recipient := fun _ => some ()
  reentry := fun _ => some ()

def zeroBurdenCertificate :
    BurdenCertificate (BurdenProfile.known zeroFrontier) where
  feasible := {zeroBurden}
  frontier := zeroFrontier
  profile_eq := rfl
  sound := by
    intro burden burdenIn
    change burden ∈ ({zeroBurden} : Set (Burden Nat Nat Nat)) at burdenIn
    constructor
    · exact burdenIn
    · intro other otherIn otherLe
      rw [Set.mem_singleton_iff] at burdenIn otherIn
      subst burden
      subst other
      exact le_rfl
  complete := by
    intro burden minimal
    exact minimal.1

def unitWitness : unitPipeline.Witness () () where
  deltaZeroValue := ()
  kappaValue := ()
  burdenValue := .known zeroFrontier
  upsilonValue := ()
  tauValue := ()
  sigmaValue := ()
  omegaValue := ()
  deltaZero_eq := rfl
  kappa_eq := rfl
  burden_eq := rfl
  upsilon_eq := rfl
  tau_eq := rfl
  sigma_eq := rfl
  omega_eq := rfl
  recipient_eq := rfl

def unitCertifiedPath : unitPipeline.CertifiedPath () () where
  witness := unitWitness
  burdenCertificate := zeroBurdenCertificate

def unitTrace (_ : Unit) : Unit := ()

theorem unitReentryContract :
    unitPipeline.ReentryContract unitTrace unitTrace where
  preserves_trace := by
    intro genesis recipient reborn runEq reentryEq
    rfl

theorem unit_pipeline_is_fully_certified :
    unitPipeline.run () = some () ∧
      unitPipeline.runWithReentry () = some () ∧
      unitTrace () = unitTrace () ∧
      ∃ frontier,
        unitWitness.burdenValue = BurdenProfile.known frontier ∧
        frontier.carrier =
          minimalBurdenSet unitCertifiedPath.burdenCertificate.feasible := by
  exact certified_pipeline_reentry_sound
    unitReentryContract unitCertifiedPath rfl

theorem unit_pipeline_records_reentry_success :
    unitPipeline.runObservedWithReentry () = .lawful () := by
  rfl

end GM.CanonicalExample
