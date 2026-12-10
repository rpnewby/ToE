import NewLaws2
import Bridges
import Mathlib.Data.Setoid.Basic

/-!
# Laws L15 to L18: the remaining open items

Same treatment as `NewLaws` and `NewLaws2`: each law is a postulate; what is proved is its
consequence, a model, and where possible why it is needed. Physical truth is not proved.

* **L15 running content (P8).** Below unification the light content is the Standard Model plus
  vector-like pieces of the family (pieces of the 5 and the 10, as complex scalars or vector-like
  Dirac fermions) for which the couplings meet above a proton-decay cut. What is proved is that
  current data do not identify that content: the fewest-pieces witness changes with admissible
  choices of threshold and cut. In one-loop units ×30 (`kinds`, `smB`):
  - new states at M_Z, test 0.70 ≤ B ≤ 0.74 and b₁ − b₂ ≤ 57/10: no set of up to two pieces
    passes and exactly one set of three does, a second Higgs doublet (scalar) with vector-like
    D(3, 1, −1/3) and Q(3, 2, 1/6), coefficients (23/5, −1, −5), B = 5/7 (`unique_minimal_content`,
    `target_b`, `target_B`);
  - same thresholds, b₁ − b₂ ≤ 58/10: a second set of three also passes (`two_at_looser_cut`);
  - new states at 1.5 TeV, the lowest mass the LHC allows for vector-like quarks (cited), with the
    unification test and cut re-expressed there (`passesTeV`): the M_Z witness fails, and the
    unique set of three is instead two colour-triplet scalars D(3, 1, −1/3) with a vector-like
    Q(3, 2, 1/6) (`unique_at_TeV`), passing both inequalities with little margin.
  So the minimal content is not identified by one-loop running, the measured couplings and a
  proton cut (`not_identified`): a CERTIFIED_NON_IDENTIFIABLE closure in the programme's terms.
  What would identify it is new typed authority: a two-loop threshold analysis with the measured
  proton-decay limit converted to a scale, or a discovery of the states. "Fewest" counts pieces of
  the catalogue, not degrees of freedom.
* **L16 readout (L13).** The readout is the construction's coarse-graining q = g ∘ κ. That
  identification is the whole content of L16, and it is a definition. Two generic facts, true of
  every readout and not consequences of L16, say what fixing it buys: every invariant observable
  factors through the readout, uniquely on its range (`readout_universal`), and a readout is
  determined by its identifications up to relabelling (`readout_determined_by_identifications`).
  With q = g ∘ κ, L13's identifications are nontrivial exactly when the eventual registration
  loses information (`readout_burden`, which is the definitional `transport_iff_burden` restated).
* **L17 burden transfer (balance and burden).** Burden changes only by transfer:
  Υ₁(x) − Υ₀(x) = Σ_y W(y → x). With L12's antisymmetry, total burden is conserved
  (`burden_conserved`). Under the continuity equation, conservation holds exactly when the total
  transfer vanishes (`conservation_iff`), and it does not force antisymmetry
  (`conservation_without_antisymmetry`, with zero self-transfers), so L12 says more than
  conservation.
* **L18 global time orientation (P7).** Spacetime carries a continuous timelike vector field T.
  Then v is future-directed at x exactly when η(v, T x) < 0, and this is a continuous orientation
  on the timelike vectors over the whole parameter space, reversing under v ↦ −v
  (`global_orientation`). The key step is that two timelike vectors are never η-orthogonal
  (`timelike_not_orthogonal`, a reverse Cauchy–Schwarz). The constant field e₀ gives back
  L10's pointwise orientation (`global_recovers_pointwise`). Caveat: the model is a trivialised
  bundle X × ℝ^{1,3} with constant η, which presupposes a global orthonormal frame whose e₀ is
  already a continuous timelike field, so every X is time-orientable in it and the falsifier
  cannot occur there. All the global content sits in the cited equivalence: a Lorentzian manifold
  is time-orientable exactly when it carries a continuous timelike vector field (O'Neill,
  Semi-Riemannian Geometry, ch. 5; Hawking and Ellis, The Large Scale Structure of Space-Time,
  §6.1).

Cited, not formalised:
* L15: the one-loop coefficients (2/3 T per Weyl fermion, 1/3 T per complex scalar) and the
  measured inputs α₁⁻¹ − α₂⁻¹ ≈ 29.42 and α₂⁻¹ − α₃⁻¹ ≈ 21.12 at M_Z (α_em⁻¹ = 127.95,
  sin²θ = 0.2312, α_s = 0.118), giving B ≈ 0.718. The cuts are chosen, not measured:
  b₁ − b₂ ≤ 57/10 reads as M_U ≳ 1.1 × 10¹⁶ GeV through ln(M_U/M_Z) = 2π(α₁⁻¹ − α₂⁻¹)/(b₁ − b₂),
  and 58/10 as 6.3 × 10¹⁵ GeV; converting the Super-Kamiokande limit to a scale depends on α_U and
  hadronic matrix elements and is not done here. At 1.5 TeV the inputs are run with the Standard
  Model coefficients over ln(1500/91.19) ≈ 2.80, giving α₁⁻¹ − α₂⁻¹ ≈ 26.20 and
  α₂⁻¹ − α₃⁻¹ ≈ 19.40; `passesTeV` requires M_U ≥ 10¹⁶ GeV (b₁ − b₂ ≤ 167/30) and a mismatch of
  at most 0.35 in α⁻¹ at M_U (0.7271 ≤ B ≤ 0.7538). The M_Z witness, moved to 1.5 TeV, unifies
  near 9 × 10¹⁵ GeV, below its own cut, with a 2 % mismatch in α₃⁻¹.
* L18: the manifold equivalence above.

Amendments made with L15, in `src/NewLaws.lean` and PREMISES.md: L3 now governs chiral matter only
(its falsifier is a light chiral state outside the even sector), and L8 now governs the masses of
chiral fermions only, since vector-like fermions have bare Dirac masses. A vector-like Q must mix
with the Standard-Model quarks to decay, through a gauge-invariant mass mixing; colour-triplet
scalars must not carry both leptoquark and diquark couplings, or they mediate proton decay. None of
the content is a supersymmetric partner, so it does not conflict with Canon P1279; that is the
only canon check made.

Falsifiers:
* L15: the law is falsified if no vector-like family content unifies the couplings above the
  proton bound once two-loop and threshold effects are included; the non-identifiability result
  is superseded, not falsified, by such an analysis or by a discovery.
* L16: an observable that distinguishes registrations which q identifies.
* L17: a process in which total burden changes.
* L18: a region in which the time direction reverses around a loop (testable only through the
  cited equivalence, not in the trivialised model).
-/

namespace ToE.NewLaws3

/-! ## L15: running content -/

/-- One-loop contributions ×30 to (b₁, b₂, b₃), b₁ in the 3/5 normalisation. Order: H scalar,
H vector-like, D scalar, D vector-like, Q scalar, Q vector-like, U scalar, U vector-like,
E scalar, E vector-like. H = (1, 2, 1/2), D = (3, 1, −1/3), Q = (3, 2, 1/6), U = (3, 1, 2/3),
E = (1, 1, 1). -/
def kinds : Fin 10 → ℤ × ℤ × ℤ :=
  ![(3, 5, 0), (12, 20, 0), (2, 0, 5), (8, 0, 20), (1, 15, 10), (4, 60, 40), (8, 0, 5),
    (32, 0, 20), (6, 0, 0), (24, 0, 0)]

/-- Standard Model ×30: (41/10, −19/6, −7). -/
def smB : ℤ × ℤ × ℤ := (123, -95, -210)

def total (l : List (Fin 10)) : ℤ × ℤ × ℤ :=
  l.foldr (fun k acc => (acc.1 + (kinds k).1, acc.2.1 + (kinds k).2.1, acc.2.2 + (kinds k).2.2))
    smB

/-- The unification test 0.70 ≤ B ≤ 0.74 and the proton cut b₁ − b₂ ≤ cut/30. -/
def passesAt (cut : ℤ) (l : List (Fin 10)) : Bool :=
  let b := total l
  let d := b.1 - b.2.1
  let e := b.2.1 - b.2.2
  decide (0 < d ∧ 70 * d ≤ 100 * e ∧ 100 * e ≤ 74 * d ∧ d ≤ cut)

def passes : List (Fin 10) → Bool := passesAt 171

theorem unique_minimal_content :
    passes [] = false ∧ (∀ a, passes [a] = false) ∧
    (∀ a b, a ≤ b → passes [a, b] = false) ∧
    (∀ a b c, a ≤ b → b ≤ c → (passes [a, b, c] = true ↔ (a, b, c) = (0, 3, 5))) := by
  decide +kernel

/-- The test with the new states at 1.5 TeV: M_U ≥ 10¹⁶ GeV and mismatch at most 0.35 in α⁻¹. -/
def passesTeV (l : List (Fin 10)) : Bool :=
  let b := total l
  let d := b.1 - b.2.1
  let e := b.2.1 - b.2.2
  decide (0 < d ∧ d ≤ 167 ∧ 7271 * d ≤ 10000 * e ∧ 10000 * e ≤ 7538 * d)

theorem unique_at_TeV :
    passesTeV [] = false ∧ (∀ a, passesTeV [a] = false) ∧
    (∀ a b, a ≤ b → passesTeV [a, b] = false) ∧
    (∀ a b c, a ≤ b → b ≤ c → (passesTeV [a, b, c] = true ↔ (a, b, c) = (2, 2, 5))) := by
  decide +kernel

/-- The minimal content is not identified: the two admissible tests select different unique
minimal sets. -/
theorem not_identified :
    passes [0, 3, 5] = true ∧ passesTeV [0, 3, 5] = false ∧
    passesTeV [2, 2, 5] = true ∧ passes [2, 2, 5] = false := by
  decide

theorem two_at_looser_cut :
    ∀ a b c : Fin 10, a ≤ b → b ≤ c →
      (passesAt 174 [a, b, c] = true ↔ (a, b, c) = (0, 3, 5) ∨ (a, b, c) = (2, 5, 6)) := by
  decide +kernel

theorem target_b : total [0, 3, 5] = (138, -30, -150) := by decide

theorem target_B :
    (((-30 : ℚ) / 30) - (-150 / 30)) / ((138 / 30 : ℚ) - (-30 / 30)) = 5 / 7 ∧
    (138 / 30 : ℚ) = 23 / 5 := by norm_num

/-- Trivial: a vector-like pair has charges y and −y, so it adds nothing to the U(1)³ anomaly.
Mixed and non-abelian anomalies cancel for the same reason (cited), not shown here. -/
theorem vectorlike_anomaly_free (ys : List ℚ) :
    (ys.map (· ^ 3)).sum + (ys.map (fun y => (-y) ^ 3)).sum = 0 := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp only [List.map_cons, List.sum_cons]; linear_combination ih

/-! ## L16: the readout -/

theorem readout_universal {α β γ : Type*} (q : α → β) (f : α → γ)
    (hf : ∀ a b, q a = q b → f a = f b) :
    ∃! h : Set.range q → γ, ∀ a, h ⟨q a, a, rfl⟩ = f a := by
  refine ⟨fun b => f b.2.choose, fun a => hf _ _ (⟨q a, a, rfl⟩ : Set.range q).2.choose_spec, ?_⟩
  intro h hh
  funext ⟨b, hb⟩
  obtain ⟨a, rfl⟩ := hb
  rw [hh a]
  exact (hf _ _ (⟨q a, a, rfl⟩ : Set.range q).2.choose_spec).symm

theorem readout_determined_by_identifications {α β β' : Type*} (q : α → β) (q' : α → β')
    (h : ∀ a b, q a = q b ↔ q' a = q' b) :
    ∃ e : Set.range q ≃ Set.range q', ∀ a, e ⟨q a, a, rfl⟩ = ⟨q' a, a, rfl⟩ := by
  have hk : Setoid.ker q = Setoid.ker q' := Setoid.ext fun a b => h a b
  let e : Set.range q ≃ Set.range q' :=
    (Setoid.quotientKerEquivRange q).symm.trans
      ((Quotient.congrRight (fun a b => by rw [hk])).trans (Setoid.quotientKerEquivRange q'))
  refine ⟨e, fun a => ?_⟩
  have hs : (Setoid.quotientKerEquivRange q).symm ⟨q a, a, rfl⟩ = Quotient.mk'' a :=
    (Equiv.symm_apply_eq _).2 rfl
  simp only [e, Equiv.trans_apply, hs]
  rfl

/-- With the readout q = g ∘ κ, L13's identifications are nontrivial exactly when the eventual
registration loses information (reuse of the definitional `transport_iff_burden`). -/
theorem readout_burden {n k m : Nat} (κ : Fin n → Fin k) (g : Fin k → Fin m) :
    (∃ x y, x ≠ y ∧ (g ∘ κ) x = (g ∘ κ) y) ↔
      ¬ ToE.SixConditions.Eventually
        (ToE.SixConditions.RAt (ToE.SixConditions.byMap (g ∘ κ))) :=
  ToE.SixConditions.transport_iff_burden κ g

/-! ## L17: burden transfer -/

theorem conservation_iff {α : Type*} [Fintype α] (Υ₀ Υ₁ : α → ℚ) (W : α → α → ℚ)
    (hc : ∀ x, Υ₁ x - Υ₀ x = ∑ y, W y x) :
    ∑ x, Υ₁ x = ∑ x, Υ₀ x ↔ ∑ x, ∑ y, W x y = 0 := by
  have : ∑ x, Υ₁ x - ∑ x, Υ₀ x = ∑ x, ∑ y, W x y := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun x _ => hc x, Finset.sum_comm]
  constructor <;> intro h <;> linarith

theorem burden_conserved {α : Type*} [Fintype α] (Υ₀ Υ₁ : α → ℚ) (W : α → α → ℚ)
    (hW : ∀ x y, W y x = -W x y) (hc : ∀ x, Υ₁ x - Υ₀ x = ∑ y, W y x) :
    ∑ x, Υ₁ x = ∑ x, Υ₀ x :=
  (conservation_iff Υ₀ Υ₁ W hc).2 (ToE.NewLaws2.balance W hW)

theorem conservation_without_antisymmetry :
    let W : Fin 3 → Fin 3 → ℚ := fun x y =>
      if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 2 then -1 else 0
    (∀ x, W x x = 0) ∧ (∑ x, ∑ y, W x y = 0) ∧ ¬ (∀ x y, W y x = -W x y) := by
  refine ⟨by decide, by simp [Fin.sum_univ_three], fun h => ?_⟩
  have := h 0 1
  simp at this

/-! ## L18: global time orientation -/

/-- The Minkowski form of signature (1, 3). -/
def eta (v w : Fin 4 → ℝ) : ℝ := -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2 + v 3 * w 3

theorem qp_one (v : Fin 4 → ℝ) :
    ToE.NewLaws2.qp 1 v = -(v 0) ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simp [ToE.NewLaws2.qp, Fin.sum_univ_four]

theorem timelike_not_orthogonal (v w : Fin 4 → ℝ) (hv : ToE.NewLaws2.qp 1 v < 0)
    (hw : ToE.NewLaws2.qp 1 w < 0) : eta v w ≠ 0 := by
  rw [qp_one] at hv hw
  intro h
  simp only [eta] at h
  set sv := v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2
  set sw := w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2
  have hcs : (v 1 * w 1 + v 2 * w 2 + v 3 * w 3) ^ 2 ≤ sv * sw := by
    nlinarith [sq_nonneg (v 1 * w 2 - v 2 * w 1), sq_nonneg (v 1 * w 3 - v 3 * w 1),
      sq_nonneg (v 2 * w 3 - v 3 * w 2)]
  have hsv : 0 ≤ sv := by positivity
  have hsw : 0 ≤ sw := by positivity
  have hlt : sv * sw < v 0 ^ 2 * w 0 ^ 2 := by
    have h1 : sv < v 0 ^ 2 := by linarith
    have h2 : sw < w 0 ^ 2 := by linarith
    calc sv * sw ≤ sv * w 0 ^ 2 := mul_le_mul_of_nonneg_left h2.le hsv
      _ < v 0 ^ 2 * w 0 ^ 2 := by
        apply mul_lt_mul_of_pos_right h1; nlinarith
  have heq : v 0 * w 0 = v 1 * w 1 + v 2 * w 2 + v 3 * w 3 := by linarith
  have h2 : (v 0 * w 0) ^ 2 = (v 1 * w 1 + v 2 * w 2 + v 3 * w 3) ^ 2 := by rw [heq]
  have h3 : (v 0 * w 0) ^ 2 = v 0 ^ 2 * w 0 ^ 2 := by ring
  linarith

/-- The orientation induced by a timelike field T. -/
noncomputable def orient {X : Type*} (T : X → Fin 4 → ℝ) (p : X × (Fin 4 → ℝ)) : Bool :=
  decide (eta p.2 (T p.1) < 0)

theorem eta_continuous {X : Type*} [TopologicalSpace X] (T : X → Fin 4 → ℝ) (hT : Continuous T) :
    Continuous fun p : X × (Fin 4 → ℝ) => eta p.2 (T p.1) := by
  unfold eta
  have hc : ∀ i : Fin 4, Continuous fun p : X × (Fin 4 → ℝ) => p.2 i :=
    fun i => (continuous_apply i).comp continuous_snd
  have hd : ∀ i : Fin 4, Continuous fun p : X × (Fin 4 → ℝ) => T p.1 i :=
    fun i => (continuous_apply i).comp (hT.comp continuous_fst)
  exact (((((hc 0).mul (hd 0)).neg.add ((hc 1).mul (hd 1))).add ((hc 2).mul (hd 2))).add
    ((hc 3).mul (hd 3)))

theorem global_orientation {X : Type*} [TopologicalSpace X] (T : X → Fin 4 → ℝ)
    (hT : Continuous T) (hTt : ∀ x, ToE.NewLaws2.qp 1 (T x) < 0) :
    ContinuousOn (orient T) {p | ToE.NewLaws2.qp 1 p.2 < 0} ∧
    ∀ x v, ToE.NewLaws2.qp 1 v < 0 → orient T (x, -v) ≠ orient T (x, v) := by
  have hg := eta_continuous T hT
  constructor
  · intro p hp
    have h0 : eta p.2 (T p.1) ≠ 0 := timelike_not_orthogonal _ _ hp (hTt p.1)
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · apply Filter.EventuallyEq.continuousAt (y := true)
      filter_upwards [hg.continuousAt.eventually (eventually_lt_nhds hneg)] with w hw
      simp [orient, hw]
    · apply Filter.EventuallyEq.continuousAt (y := false)
      filter_upwards [hg.continuousAt.eventually (eventually_gt_nhds hpos)] with w hw
      simp [orient, not_lt.2 hw.le]
  · intro x v hv
    have h0 : eta v (T x) ≠ 0 := timelike_not_orthogonal _ _ hv (hTt x)
    have hneg : eta (-v) (T x) = -eta v (T x) := by simp [eta]; ring
    simp only [orient, hneg]
    rcases lt_or_gt_of_ne h0 with h | h
    · simp [h, not_lt.2 (by linarith : (0:ℝ) ≤ -eta v (T x))]
    · simp [not_lt.2 h.le, (by linarith : -eta v (T x) < 0)]

/-- The constant field e₀ gives L10's pointwise orientation, the sign of the time component. -/
theorem global_recovers_pointwise (v : Fin 4 → ℝ) :
    orient (fun _ : Unit => (![1, 0, 0, 0] : Fin 4 → ℝ)) ((), v) = decide (0 < v 0) := by
  simp [orient, eta]

theorem e0_timelike : ToE.NewLaws2.qp 1 (![1, 0, 0, 0] : Fin 4 → ℝ) < 0 := by
  rw [qp_one]; simp

end ToE.NewLaws3
