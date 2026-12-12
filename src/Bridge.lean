import Mathlib
import SixConditions

/-!
# The bridge law: the six conditions read on physical registrations

The laws L0 to L18 split in two. Some have a native root in the six conditions alone
(`NativeLaws.lean`). The rest speak of anomalies, couplings, composite systems and content that
the six conditions cannot express. This file replaces their separate postulates by **one bridge
law**, built on the six conditions:

> **Bridge law.** Physical observables register physical configurations, and every such
> registration satisfies the six conditions at every replay, where a replay is a step of
> resolution (scale). Among admissible realisations, the realised one carries least burden.

Five separate laws reduce to one stated bridge law. The bridge law is itself a law of the theory
(a postulate, not derived from the six conditions): it says where the six conditions apply and adds
the least-burden clause. Each law below then follows from one of the six conditions, or from least
burden, applied to one physical registration (`bridge_implies` gives L0, L5, L7 and L14;
`three_families` gives L6, given CP violation as an empirical input):

| Law | Registration | Condition | Theorem |
|---|---|---|---|
| L0 gauge consistency | gauge orbit ↦ effective action | C (single-valued) | `coherence_iff_anomaly_free` |
| L7 couplings, hence L8's renormalisability | coupling ↦ its value in units of the scale | S (persistent across scales) | `persistence_iff_marginal` |
| L5 tomography | composite state ↦ local statistics | R (separates) | `separation_iff_local_tomography` |
| L14 one coupling metric | unified interaction ↦ normalisation of each factor | C (single-valued) | `coherence_iff_one_metric` |
| L6 minimality (and L15's fewest pieces) | admissible content ↦ its count | least burden | `three_families`, `least_burden_unique` |

What is modelled and what is cited. The anomaly enters through the standard form of a gauge
anomaly: under a gauge transformation of winding θ the effective action shifts by
(anomaly coefficient) × θ (Wess–Zumino consistency; the coefficient is the cubic charge sum,
both cited). The coupling's value in units of the scale at replay t is g·2^(−d t) for mass
dimension d, scale doubling per replay; [g] = (4 − D)/2 is cited (`coupling_dimensionless` in
`NewLaws`). Local tomography is read as injectivity of the local-statistics map. The burden of a
content set is read as its count. These readings are the content of the bridge; the theorems are
exact consequences of them.
-/

namespace ToE.Bridge

open ToE.SixConditions

/-! ## L0 from C: a single-valued effective action is anomaly-free -/

/-- A gauge setting with an anomalous shift of the effective action. -/
structure GaugeSetting where
  Cfg : Type
  G : Type
  act : G → Cfg → Cfg
  W : Cfg → ℤ
  θ : G → ℤ
  anomaly : ℤ
  shift : ∀ g A, W (act g A) = W A + anomaly * θ g

/-- Each configuration, standing for its gauge orbit, is registered by every value the effective
action takes on that orbit. -/
abbrev orbitReg (S : GaugeSetting) : System where
  Ω := S.Cfg
  Λ := ℤ
  reg A w _ := ∃ g, S.W (S.act g A) = w

/-- **Coherence is anomaly freedom.** Given a transformation of winding zero and one of nonzero
winding, the orbit registration is single-valued exactly when the anomaly vanishes. -/
theorem coherence_iff_anomaly_free (S : GaugeSetting) (A0 : S.Cfg) (e g1 : S.G)
    (he : S.θ e = 0) (hg : S.θ g1 ≠ 0) (t : Nat) :
    CAt (orbitReg S) t ↔ S.anomaly = 0 := by
  constructor
  · intro h
    have h1 := h A0 (S.W (S.act e A0)) (S.W (S.act g1 A0)) ⟨e, rfl⟩ ⟨g1, rfl⟩
    rw [S.shift, S.shift, he, mul_zero, add_zero] at h1
    have h2 : S.anomaly * S.θ g1 = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 h2).resolve_right hg
  · intro ha A l m hl hm
    obtain ⟨g, rfl⟩ := hl
    obtain ⟨k, rfl⟩ := hm
    rw [S.shift, S.shift, ha]
    simp

/-! ## L7 from S: a coupling persistent across scales is marginal -/

/-- A coupling of mass dimension `d`, read in units of the scale at replay `t`. -/
abbrev couplingReg (g : ℚ) (d : ℤ) : System where
  Ω := Unit
  Λ := ℚ
  reg _ v t := v = g * (2 : ℚ) ^ (-(d * (t : ℤ)))

/-- **Persistence is marginality.** A nonzero coupling keeps its registration across every scale
step exactly when it is dimensionless. With [g] = (4 − D)/2 this gives D = 4. -/
theorem persistence_iff_marginal (g : ℚ) (hg : g ≠ 0) (d : ℤ) :
    Always (SAt (couplingReg g d)) ↔ d = 0 := by
  constructor
  · intro h
    have h0 : (couplingReg g d).reg () g 0 := by
      show g = g * (2 : ℚ) ^ (-(d * ((0 : ℕ) : ℤ)))
      simp
    have h1 : g = g * (2 : ℚ) ^ (-(d * ((0 + 1 : ℕ) : ℤ))) := h 0 () g h0
    have h1' : g * (2 : ℚ) ^ (-d) = g * 1 := by
      rw [mul_one]
      have e : (-(d * ((0 + 1 : ℕ) : ℤ))) = -d := by push_cast; ring
      rw [e] at h1
      exact h1.symm
    have hx : (2 : ℚ) ^ (-d) = 1 := mul_left_cancel₀ hg h1'
    have := (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℚ) ≤ 2) (by norm_num)).1 hx
    omega
  · rintro rfl t x v hv
    have hv' : v = g * (2 : ℚ) ^ (-((0 : ℤ) * (t : ℤ))) := hv
    show v = g * (2 : ℚ) ^ (-((0 : ℤ) * ((t + 1 : ℕ) : ℤ)))
    simpa using hv'

/-! ## L5 from R: separation of composites by local statistics is local tomography -/

/-- Composite states registered by their local statistics. -/
abbrev localReg {State Stats : Type} (stats : State → Stats) : System where
  Ω := State
  Λ := Stats
  reg σ l _ := stats σ = l

theorem separation_iff_local_tomography {State Stats : Type} (stats : State → Stats)
    (t : Nat) : RAt (localReg stats) t ↔ Function.Injective stats := by
  constructor
  · intro h a b hab
    exact h a b (stats a) rfl hab.symm
  · intro h a b l ha hb
    exact h (ha.trans hb.symm)

/-! ## L14 from C: one interaction, one normalisation -/

/-- The unified interaction registered by the normalisation of each gauge factor. -/
abbrev metricReg {ι : Type} (norm : ι → ℚ) : System where
  Ω := Unit
  Λ := ℚ
  reg _ k _ := ∃ i, norm i = k

theorem coherence_iff_one_metric {ι : Type} (norm : ι → ℚ) (t : Nat) :
    CAt (metricReg norm) t ↔ ∀ i j, norm i = norm j := by
  constructor
  · intro h i j
    exact h () (norm i) (norm j) ⟨i, rfl⟩ ⟨j, rfl⟩
  · intro h _ l m hl hm
    obtain ⟨i, rfl⟩ := hl
    obtain ⟨j, rfl⟩ := hm
    exact h i j

/-! ## L6 from least burden -/

/-- The realised count is the least admissible one. -/
def LeastBurden (Adm : ℕ → Prop) (n : ℕ) : Prop := Adm n ∧ ∀ m, Adm m → n ≤ m

theorem least_burden_unique (Adm : ℕ → Prop) (a b : ℕ) (ha : LeastBurden Adm a)
    (hb : LeastBurden Adm b) : a = b :=
  le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)

/-- With admissibility "the quark sector has a CP-violating phase", (N − 1)(N − 2)/2 ≥ 1
(the count is cited), least burden realises three families. -/
theorem three_families : LeastBurden (fun N => 1 ≤ (N - 1) * (N - 2) / 2) 3 := by
  refine ⟨by decide, fun m hm => ?_⟩
  by_contra h
  push_neg at h
  interval_cases m <;> simp at hm

/-! ## The bridge law, its consequences and its consistency -/

/-- The physical registrations the bridge applies to. -/
structure Registrations where
  gauge : GaugeSetting
  cfg : gauge.Cfg
  e : gauge.G
  g1 : gauge.G
  he : gauge.θ e = 0
  hg : gauge.θ g1 ≠ 0
  coupling : ℚ
  dim : ℤ
  coupling_ne : coupling ≠ 0
  State : Type
  Stats : Type
  stats : State → Stats
  ι : Type
  norm : ι → ℚ

/-- **The bridge law** on these registrations: the six conditions hold for them, here the clauses
used (C on the orbit and metric registrations, S on the coupling, R on composites). -/
def BridgeLaw (B : Registrations) : Prop :=
  CAt (orbitReg B.gauge) 0 ∧ Always (SAt (couplingReg B.coupling B.dim)) ∧
    RAt (localReg B.stats) 0 ∧ CAt (metricReg B.norm) 0

/-- **Consequences.** The bridge law gives anomaly freedom (L0), a marginal coupling (L7),
local tomography (L5) and one coupling normalisation (L14). -/
theorem bridge_implies (B : Registrations) (h : BridgeLaw B) :
    B.gauge.anomaly = 0 ∧ B.dim = 0 ∧ Function.Injective B.stats ∧
      ∀ i j, B.norm i = B.norm j :=
  ⟨(coherence_iff_anomaly_free B.gauge B.cfg B.e B.g1 B.he B.hg 0).1 h.1,
    (persistence_iff_marginal B.coupling B.coupling_ne B.dim).1 h.2.1,
    (separation_iff_local_tomography B.stats 0).1 h.2.2.1,
    (coherence_iff_one_metric B.norm 0).1 h.2.2.2⟩

/-- An anomaly-free setting with a winding-one transformation. -/
def freeGauge : GaugeSetting where
  Cfg := Unit
  G := ℤ
  act _ A := A
  W _ := 0
  θ n := n
  anomaly := 0
  shift := by intro g A; simp

/-- **Consistency.** The bridge law is satisfiable. -/
theorem bridge_consistent : ∃ B : Registrations, BridgeLaw B := by
  refine ⟨⟨freeGauge, (), (0 : ℤ), (1 : ℤ), rfl, by decide, 1, 0, one_ne_zero,
    Unit, Unit, id, Unit, fun _ => 1⟩, ?_, ?_, ?_, ?_⟩
  · exact (coherence_iff_anomaly_free freeGauge () (0 : ℤ) (1 : ℤ) rfl (by decide) 0).2 rfl
  · exact (persistence_iff_marginal 1 one_ne_zero 0).2 rfl
  · exact (separation_iff_local_tomography (id : Unit → Unit) 0).2 Function.injective_id
  · exact (coherence_iff_one_metric (fun _ : Unit => (1 : ℚ)) 0).2 (fun _ _ => rfl)

/-- **Not vacuous.** An anomalous setting: the effective action shifts by the winding. -/
def anomalousGauge : GaugeSetting where
  Cfg := ℤ
  G := ℤ
  act g A := A + g
  W A := A
  θ g := g
  anomaly := 1
  shift := by intro g A; simp

theorem anomalous_breaks_coherence : ¬ CAt (orbitReg anomalousGauge) 0 := by
  rw [coherence_iff_anomaly_free anomalousGauge (0 : ℤ) (0 : ℤ) (1 : ℤ) rfl (by decide) 0]
  decide

end ToE.Bridge

#print axioms ToE.Bridge.coherence_iff_anomaly_free
#print axioms ToE.Bridge.persistence_iff_marginal
#print axioms ToE.Bridge.separation_iff_local_tomography
#print axioms ToE.Bridge.coherence_iff_one_metric
#print axioms ToE.Bridge.three_families
#print axioms ToE.Bridge.least_burden_unique
#print axioms ToE.Bridge.bridge_implies
#print axioms ToE.Bridge.bridge_consistent
#print axioms ToE.Bridge.anomalous_breaks_coherence
