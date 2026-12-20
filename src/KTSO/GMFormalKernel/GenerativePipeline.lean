import KTSO.GMFormalKernel.FutureQuotient
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# GM canonical generative pipeline

This file gives a typed, hypothesis-explicit kernel for the canonical GM axis

`G → Δ₀ → κ → Δ_b → Υ → τ → σ → ω → R_ω → G'`.

It deliberately separates three layers:

* a genesis-relative KTSO DAG containing the distinguished phase axis;
* a partial executable pipeline, so failure residues are not silently erased;
* proof-carrying burden, future-sufficiency, and re-entry contracts.

No existence or scientific-closure claim is assumed.  The master theorem is
relative: a lawful path with an exact burden certificate and a valid re-entry
contract composes soundly.
-/

universe u v

namespace GM

/-! ## Non-scalar burden -/

@[ext]
structure Burden (M X E : Type u) where
  material : M
  execution : X
  epistemic : E

instance [LE M] [LE X] [LE E] : LE (Burden M X E) where
  le left right :=
    left.material ≤ right.material ∧
      left.execution ≤ right.execution ∧
      left.epistemic ≤ right.epistemic

theorem burden_le_def [LE M] [LE X] [LE E]
    {left right : Burden M X E} :
    left ≤ right ↔
      left.material ≤ right.material ∧
        left.execution ≤ right.execution ∧
        left.epistemic ≤ right.epistemic :=
  Iff.rfl

instance [Preorder M] [Preorder X] [Preorder E] :
    Preorder (Burden M X E) where
  le := (· ≤ ·)
  le_refl burden := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans left middle right leftMiddle middleRight :=
    ⟨le_trans leftMiddle.1 middleRight.1,
      le_trans leftMiddle.2.1 middleRight.2.1,
      le_trans leftMiddle.2.2 middleRight.2.2⟩

instance [PartialOrder M] [PartialOrder X] [PartialOrder E] :
    PartialOrder (Burden M X E) where
  le := (· ≤ ·)
  le_refl burden := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans left middle right leftMiddle middleRight :=
    ⟨le_trans leftMiddle.1 middleRight.1,
      le_trans leftMiddle.2.1 middleRight.2.1,
      le_trans leftMiddle.2.2 middleRight.2.2⟩
  le_antisymm left right leftRight rightLeft := by
    apply Burden.ext
    · exact le_antisymm leftRight.1 rightLeft.1
    · exact le_antisymm leftRight.2.1 rightLeft.2.1
    · exact le_antisymm leftRight.2.2 rightLeft.2.2

def OrderIncomparable [LE α] (left right : α) : Prop :=
  ¬ left ≤ right ∧ ¬ right ≤ left

structure BurdenAntichain
    (M X E : Type u) [LE M] [LE X] [LE E] where
  carrier : Set (Burden M X E)
  incomparable :
    ∀ ⦃left⦄, left ∈ carrier →
      ∀ ⦃right⦄, right ∈ carrier → left ≠ right →
        OrderIncomparable left right

inductive BurdenProfile
    (M X E : Type u) [LE M] [LE X] [LE E] where
  | unknown
  | known (frontier : BurdenAntichain M X E)

def IsBurdenMinimal [Preorder α] (feasible : Set α) (candidate : α) : Prop :=
  candidate ∈ feasible ∧
    ∀ ⦃other⦄, other ∈ feasible → other ≤ candidate → candidate ≤ other

def minimalBurdenSet
    [PartialOrder M] [PartialOrder X] [PartialOrder E]
    (feasible : Set (Burden M X E)) : Set (Burden M X E) :=
  {candidate | IsBurdenMinimal feasible candidate}

theorem distinct_minimal_burdens_incomparable
    [PartialOrder M] [PartialOrder X] [PartialOrder E]
    {feasible : Set (Burden M X E)}
    {left right : Burden M X E}
    (leftMinimal : IsBurdenMinimal feasible left)
    (rightMinimal : IsBurdenMinimal feasible right)
    (different : left ≠ right) :
    OrderIncomparable left right := by
  constructor
  · intro leftRight
    have rightLeft := rightMinimal.2 leftMinimal.1 leftRight
    exact different (le_antisymm leftRight rightLeft)
  · intro rightLeft
    have leftRight := leftMinimal.2 rightMinimal.1 rightLeft
    exact different (le_antisymm leftRight rightLeft)

def minimalBurdenAntichain
    [PartialOrder M] [PartialOrder X] [PartialOrder E]
    (feasible : Set (Burden M X E)) : BurdenAntichain M X E where
  carrier := minimalBurdenSet feasible
  incomparable := by
    intro left leftMinimal right rightMinimal different
    exact distinct_minimal_burdens_incomparable leftMinimal rightMinimal different

structure BurdenCertificate
    [PartialOrder M] [PartialOrder X] [PartialOrder E]
    (profile : BurdenProfile M X E) where
  feasible : Set (Burden M X E)
  frontier : BurdenAntichain M X E
  profile_eq : profile = .known frontier
  sound : ∀ ⦃burden⦄, burden ∈ frontier.carrier →
    IsBurdenMinimal feasible burden
  complete : ∀ ⦃burden⦄, IsBurdenMinimal feasible burden →
    burden ∈ frontier.carrier

theorem burdenCertificate_identifies_exact_frontier
    [PartialOrder M] [PartialOrder X] [PartialOrder E]
    {profile : BurdenProfile M X E}
    (certificate : BurdenCertificate profile) :
    certificate.frontier.carrier = minimalBurdenSet certificate.feasible := by
  ext burden
  constructor
  · intro inFrontier
    change IsBurdenMinimal certificate.feasible burden
    exact certificate.sound inFrontier
  · intro isMinimal
    change IsBurdenMinimal certificate.feasible burden at isMinimal
    exact certificate.complete isMinimal

/-! ## Genesis-relative KTSO DAG and distinguished phase axis -/

structure GenesisDAG where
  Node : Type u
  edge : Node → Node → Prop
  genesis : Node
  depth : Node → Nat
  genesis_depth : depth genesis = 0
  edge_increases_depth : ∀ ⦃left right⦄, edge left right → depth left < depth right

def GenesisDAG.Reachable (dag : GenesisDAG) : dag.Node → dag.Node → Prop :=
  Relation.TransGen dag.edge

theorem GenesisDAG.reachable_increases_depth
    (dag : GenesisDAG) {left right : dag.Node}
    (path : dag.Reachable left right) :
    dag.depth left < dag.depth right := by
  induction path with
  | single edge => exact dag.edge_increases_depth edge
  | tail path edge inductionHypothesis =>
      exact lt_trans inductionHypothesis (dag.edge_increases_depth edge)

theorem GenesisDAG.acyclic (dag : GenesisDAG) (node : dag.Node) :
    ¬ dag.Reachable node node := by
  intro cycle
  exact (Nat.lt_irrefl _) (dag.reachable_increases_depth cycle)

structure KTSOAxis (dag : GenesisDAG) where
  genesisNode : dag.Node
  deltaZeroNode : dag.Node
  kappaNode : dag.Node
  burdenNode : dag.Node
  upsilonNode : dag.Node
  tauNode : dag.Node
  sigmaNode : dag.Node
  omegaNode : dag.Node
  recipientNode : dag.Node
  reentryNode : dag.Node
  genesis_eq : genesisNode = dag.genesis
  genesis_deltaZero : dag.edge genesisNode deltaZeroNode
  deltaZero_kappa : dag.edge deltaZeroNode kappaNode
  kappa_burden : dag.edge kappaNode burdenNode
  burden_upsilon : dag.edge burdenNode upsilonNode
  upsilon_tau : dag.edge upsilonNode tauNode
  tau_sigma : dag.edge tauNode sigmaNode
  sigma_omega : dag.edge sigmaNode omegaNode
  omega_recipient : dag.edge omegaNode recipientNode
  recipient_reentry : dag.edge recipientNode reentryNode

theorem KTSOAxis.genesis_reaches_reentry
    {dag : GenesisDAG} (axis : KTSOAxis dag) :
    dag.Reachable axis.genesisNode axis.reentryNode := by
  exact ((((((((Relation.TransGen.single axis.genesis_deltaZero).tail
    axis.deltaZero_kappa).tail axis.kappa_burden).tail
    axis.burden_upsilon).tail axis.upsilon_tau).tail
    axis.tau_sigma).tail axis.sigma_omega).tail
    axis.omega_recipient).tail axis.recipient_reentry

theorem KTSOAxis.phase_axis_is_acyclic
    {dag : GenesisDAG} (axis : KTSOAxis dag) :
    axis.genesisNode ≠ axis.reentryNode := by
  intro equalNodes
  have path := axis.genesis_reaches_reentry
  rw [equalNodes] at path
  exact dag.acyclic _ path

/-! ## Partial executable canonical pipeline -/

structure GenerativePipeline
    (Genesis DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient Reborn : Type u)
    [LE M] [LE X] [LE E] where
  ktso : GenesisDAG.{u}
  axis : KTSOAxis ktso
  deltaZero : Genesis → Option DeltaZero
  kappa : DeltaZero → Option Kappa
  burden : Kappa → Option (BurdenProfile M X E)
  upsilon : BurdenProfile M X E → Option Upsilon
  tau : Upsilon → Option Tau
  sigma : Tau → Option Sigma
  omega : Sigma → Option Omega
  recipient : Omega → Option Recipient
  reentry : Recipient → Option Reborn

namespace GenerativePipeline

section WeakOrder

variable
    {Genesis DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient Reborn : Type u}
    [LE M] [LE X] [LE E]

inductive FailureStage where
  | deltaZero
  | kappa
  | burden
  | upsilon
  | tau
  | sigma
  | omega
  | recipient
  | reentry
deriving DecidableEq, Repr

/-- The retained prefix at the exact first failing interface. -/
inductive FailureResidue where
  | deltaZero (genesis : Genesis)
  | kappa (deltaZero : DeltaZero)
  | burden (kappa : Kappa)
  | upsilon (burden : BurdenProfile M X E)
  | tau (upsilon : Upsilon)
  | sigma (tau : Tau)
  | omega (sigma : Sigma)
  | recipient (omega : Omega)
  | reentry (recipient : Recipient)

def FailureResidue.stage :
    FailureResidue (Genesis := Genesis) (DeltaZero := DeltaZero)
      (Kappa := Kappa) (M := M) (X := X) (E := E)
      (Upsilon := Upsilon) (Tau := Tau) (Sigma := Sigma)
      (Omega := Omega) (Recipient := Recipient) → FailureStage
  | .deltaZero _ => .deltaZero
  | .kappa _ => .kappa
  | .burden _ => .burden
  | .upsilon _ => .upsilon
  | .tau _ => .tau
  | .sigma _ => .sigma
  | .omega _ => .omega
  | .recipient _ => .recipient
  | .reentry _ => .reentry

inductive RunOutcome (Residue Result : Type u) where
  | lawful (result : Result)
  | unlawful (residue : Residue)

@[simp]
def RunOutcome.toOption : RunOutcome Residue Result → Option Result
  | .lawful result => some result
  | .unlawful _ => none

def runObserved
    (pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn)
    (genesis : Genesis) :
    RunOutcome
      (FailureResidue (Genesis := Genesis) (DeltaZero := DeltaZero)
        (Kappa := Kappa) (M := M) (X := X) (E := E)
        (Upsilon := Upsilon) (Tau := Tau) (Sigma := Sigma)
        (Omega := Omega) (Recipient := Recipient))
      Recipient :=
  match pipeline.deltaZero genesis with
  | none => .unlawful (.deltaZero genesis)
  | some deltaZero =>
      match pipeline.kappa deltaZero with
      | none => .unlawful (.kappa deltaZero)
      | some kappa =>
          match pipeline.burden kappa with
          | none => .unlawful (.burden kappa)
          | some burden =>
              match pipeline.upsilon burden with
              | none => .unlawful (.upsilon burden)
              | some upsilon =>
                  match pipeline.tau upsilon with
                  | none => .unlawful (.tau upsilon)
                  | some tau =>
                      match pipeline.sigma tau with
                      | none => .unlawful (.sigma tau)
                      | some sigma =>
                          match pipeline.omega sigma with
                          | none => .unlawful (.omega sigma)
                          | some omega =>
                              match pipeline.recipient omega with
                              | none => .unlawful (.recipient omega)
                              | some recipient => .lawful recipient

def run
    (pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn)
    (genesis : Genesis) : Option Recipient :=
  (pipeline.runObserved genesis).toOption

def runObservedWithReentry
    (pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn)
    (genesis : Genesis) :
    RunOutcome
      (FailureResidue (Genesis := Genesis) (DeltaZero := DeltaZero)
        (Kappa := Kappa) (M := M) (X := X) (E := E)
        (Upsilon := Upsilon) (Tau := Tau) (Sigma := Sigma)
        (Omega := Omega) (Recipient := Recipient))
      Reborn :=
  match pipeline.runObserved genesis with
  | .unlawful residue => .unlawful residue
  | .lawful recipient =>
      match pipeline.reentry recipient with
      | none => .unlawful (.reentry recipient)
      | some reborn => .lawful reborn

def runWithReentry
    (pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn)
    (genesis : Genesis) : Option Reborn :=
  (pipeline.runObservedWithReentry genesis).toOption

theorem run_eq_some_iff_observed_lawful
    (pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn)
    (genesis : Genesis) (recipient : Recipient) :
    pipeline.run genesis = some recipient ↔
      pipeline.runObserved genesis = .lawful recipient := by
  cases observedEq : pipeline.runObserved genesis with
  | lawful result => simp [run, observedEq]
  | unlawful residue => simp [run, observedEq]

def Lawful
    (pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn)
    (genesis : Genesis) : Prop :=
  ∃ recipient, pipeline.run genesis = some recipient

structure Witness
    (pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn)
    (genesis : Genesis) (recipient : Recipient) where
  deltaZeroValue : DeltaZero
  kappaValue : Kappa
  burdenValue : BurdenProfile M X E
  upsilonValue : Upsilon
  tauValue : Tau
  sigmaValue : Sigma
  omegaValue : Omega
  deltaZero_eq : pipeline.deltaZero genesis = some deltaZeroValue
  kappa_eq : pipeline.kappa deltaZeroValue = some kappaValue
  burden_eq : pipeline.burden kappaValue = some burdenValue
  upsilon_eq : pipeline.upsilon burdenValue = some upsilonValue
  tau_eq : pipeline.tau upsilonValue = some tauValue
  sigma_eq : pipeline.sigma tauValue = some sigmaValue
  omega_eq : pipeline.omega sigmaValue = some omegaValue
  recipient_eq : pipeline.recipient omegaValue = some recipient

theorem Witness.run_eq
    {pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn}
    {genesis : Genesis} {recipient : Recipient}
    (witness : Witness pipeline genesis recipient) :
    pipeline.run genesis = some recipient := by
  simp [run, runObserved, witness.deltaZero_eq, witness.kappa_eq, witness.burden_eq,
    witness.upsilon_eq, witness.tau_eq, witness.sigma_eq,
    witness.omega_eq, witness.recipient_eq]

theorem Witness.runObserved_eq
    {pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn}
    {genesis : Genesis} {recipient : Recipient}
    (witness : Witness pipeline genesis recipient) :
    pipeline.runObserved genesis = .lawful recipient :=
  (run_eq_some_iff_observed_lawful pipeline genesis recipient).1 witness.run_eq

theorem lawful_of_witness
    {pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn}
    {genesis : Genesis} {recipient : Recipient}
    (witness : Witness pipeline genesis recipient) :
    pipeline.Lawful genesis :=
  ⟨recipient, witness.run_eq⟩

def LawfulFutureAdequate
    (pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn)
    (futureTrace : Genesis → Future) : Prop :=
  ∀ ⦃left right recipient⦄,
    pipeline.run left = some recipient →
    pipeline.run right = some recipient →
    futureTrace left = futureTrace right

theorem same_recipient_has_same_future
    {pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn}
    {futureTrace : Genesis → Future}
    (adequate : pipeline.LawfulFutureAdequate futureTrace)
    {left right : Genesis} {recipient : Recipient}
    (leftRun : pipeline.run left = some recipient)
    (rightRun : pipeline.run right = some recipient) :
    futureTrace left = futureTrace right :=
  adequate leftRun rightRun

structure TotalRun
    (pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn) where
  recipientOf : Genesis → Recipient
  run_eq : ∀ genesis, pipeline.run genesis = some (recipientOf genesis)

theorem totalRun_futureAdequate_iff
    {pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn}
    (total : TotalRun pipeline)
    (futureTrace : Genesis → Future) [Nonempty Future] :
    pipeline.LawfulFutureAdequate futureTrace ↔
      FutureAdequate futureTrace total.recipientOf := by
  constructor
  · intro lawfulAdequate
    apply (futureAdequate_iff_fiber_constant futureTrace total.recipientOf).2
    intro left right sameRecipient
    exact lawfulAdequate (total.run_eq left)
      (by simpa [sameRecipient] using total.run_eq right)
  · intro adequate left right recipient leftRun rightRun
    apply (futureAdequate_iff_fiber_constant futureTrace total.recipientOf).1 adequate
    have leftEq : total.recipientOf left = recipient := by
      exact Option.some.inj ((total.run_eq left).symm.trans leftRun)
    have rightEq : total.recipientOf right = recipient := by
      exact Option.some.inj ((total.run_eq right).symm.trans rightRun)
    exact leftEq.trans rightEq.symm

structure ReentryContract
    (pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn)
    (genesisTrace : Genesis → Future)
    (rebornTrace : Reborn → Future) : Prop where
  preserves_trace : ∀ ⦃genesis recipient reborn⦄,
    pipeline.run genesis = some recipient →
    pipeline.reentry recipient = some reborn →
    rebornTrace reborn = genesisTrace genesis

end WeakOrder

section PartialOrder

variable
    {Genesis DeltaZero Kappa M X E Upsilon Tau Sigma Omega Recipient Reborn : Type u}
    [PartialOrder M] [PartialOrder X] [PartialOrder E]

structure CertifiedPath
    (pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn)
    (genesis : Genesis) (recipient : Recipient) where
  witness : Witness pipeline genesis recipient
  burdenCertificate : BurdenCertificate witness.burdenValue

theorem certified_path_has_known_exact_burden
    {pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn}
    {genesis : Genesis} {recipient : Recipient}
    (path : CertifiedPath pipeline genesis recipient) :
    ∃ frontier,
      path.witness.burdenValue = BurdenProfile.known frontier ∧
      frontier.carrier = minimalBurdenSet path.burdenCertificate.feasible := by
  refine ⟨path.burdenCertificate.frontier,
    path.burdenCertificate.profile_eq, ?_⟩
  exact burdenCertificate_identifies_exact_frontier path.burdenCertificate

theorem runWithReentry_eq_some
    {pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn}
    {genesis : Genesis} {recipient : Recipient} {reborn : Reborn}
    (runEq : pipeline.run genesis = some recipient)
    (reentryEq : pipeline.reentry recipient = some reborn) :
    pipeline.runWithReentry genesis = some reborn := by
  have observedEq :=
    (run_eq_some_iff_observed_lawful pipeline genesis recipient).1 runEq
  simp [runWithReentry, runObservedWithReentry, observedEq, reentryEq]

/--
The central relative GM theorem.  It proves exactly what the supplied
certificates justify: lawful execution, exact non-scalar burden, successful
re-entry, and preservation of the declared future trace.
-/
theorem certified_pipeline_reentry_sound
    {pipeline : GenerativePipeline Genesis DeltaZero Kappa M X E
      Upsilon Tau Sigma Omega Recipient Reborn}
    {genesisTrace : Genesis → Future}
    {rebornTrace : Reborn → Future}
    (contract : ReentryContract pipeline genesisTrace rebornTrace)
    {genesis : Genesis} {recipient : Recipient} {reborn : Reborn}
    (path : CertifiedPath pipeline genesis recipient)
    (reentryEq : pipeline.reentry recipient = some reborn) :
    pipeline.run genesis = some recipient ∧
      pipeline.runWithReentry genesis = some reborn ∧
      rebornTrace reborn = genesisTrace genesis ∧
      ∃ frontier,
        path.witness.burdenValue = BurdenProfile.known frontier ∧
        frontier.carrier = minimalBurdenSet path.burdenCertificate.feasible := by
  have runEq := path.witness.run_eq
  exact ⟨runEq,
    runWithReentry_eq_some runEq reentryEq,
    contract.preserves_trace runEq reentryEq,
    certified_path_has_known_exact_burden path⟩

end PartialOrder

end GenerativePipeline

end GM
