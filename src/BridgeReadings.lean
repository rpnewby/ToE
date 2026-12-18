import Mathlib
import Bridge
import BridgeFromReentry
import RecordBurden

/-!
# The bridge law's five readings on one native object (NA-B1)

Protocol: rpnewby/GRA `docs/NA_B1_PROTOCOL.md`, committed before this file. The native object is the
re-entry tower of `BridgeFromReentry` (a state space, a generation step and a finite-valued readout).
A map is a *tower observable* when it is constant on future-indistinguishability classes. Each of
the five readings of `Bridge.lean` is stated as a predicate on the tower.

* R1 (gauge orbit ↦ effective action), conditional. If the effective action is a tower observable
  (H1a) and gauge transformations are tower-invisible (H1b), the orbit registration is single-valued
  at every replay (`r1_coherent`) and the anomaly vanishes (`r1_anomaly_free`). Neither hypothesis
  is forced by the tower (`r1_H1a_not_forced`, `r1_H1b_not_forced`), and together they amount to
  gauge invariance of W, which is anomaly freedom (`w_invariant_iff`).
* R2 (coupling ↦ value in units of the scale), no-go. For every mass dimension d the coupling
  registration is scale data, so it satisfies the scale form of the bridge: A, C, F at every scale,
  refinement and limit separation (`coupling_scale_form`). Literal persistence holds only for d = 0
  (`coupling_literal_S_iff`). The tower supplies the scale form, so it does not give L7.
* R3 (composite state ↦ local statistics), conditional. If the statistics are dynamically closed
  (H3), futures separate states exactly when the statistics are injective (`r3_iff`), which is R of
  the local-statistics registration (`r3_iff_R`). Without H3, futures can separate states whose
  statistics agree (`r3_H3_needed`).
* R4 (unified interaction ↦ normalisation of each factor), conditional. If the normalisation is a
  tower observable (H4a) and the factor views are tower-indistinguishable (H4b), the metric
  registration is single-valued (`r4_coherent`). Each hypothesis is needed (`r4_H4a_needed`,
  `r4_H4b_needed`).
* R5 (admissible content ↦ its count), conditional on burden being record burden (H5): the least
  separating, complete record burden of a finite content set is its count (`r5_burden_is_count`).
  The tower does not supply the selection: every count is registered by a tower whose futures
  separate states (`r5_every_count`).
-/

namespace ToE.BridgeReadings

open ToE.SixConditions ToE.Bridge ToE.BridgeFromReentry ToE.ScaleSpaces ToE.ContinuumBarrier

/-- A tower observable: constant on future-indistinguishability classes. -/
def Observable {X M Y : Type} (T : Tower X M) (g : X → Y) : Prop :=
  ∀ x y, T.FutEq x y → g x = g y

/-! ## R1: gauge orbit ↦ effective action -/

theorem r1_coherent {M : Type} (S : GaugeSetting) (T : Tower S.Cfg M) (hW : Observable T S.W)
    (hinv : ∀ g A, T.FutEq A (S.act g A)) (t : ℕ) : CAt (orbitReg S) t := by
  rintro A l m ⟨g, rfl⟩ ⟨k, rfl⟩
  exact (hW _ _ (hinv g A)).symm.trans (hW _ _ (hinv k A))

theorem r1_anomaly_free {M : Type} (S : GaugeSetting) (T : Tower S.Cfg M)
    (hW : Observable T S.W) (hinv : ∀ g A, T.FutEq A (S.act g A)) (A0 : S.Cfg) (g1 : S.G)
    (hg : S.θ g1 ≠ 0) : S.anomaly = 0 := by
  have h := hW _ _ (hinv g1 A0)
  rw [S.shift] at h
  have h2 : S.anomaly * S.θ g1 = 0 := by linarith
  exact (mul_eq_zero.1 h2).resolve_right hg

theorem w_invariant_iff (S : GaugeSetting) (g1 : S.G) (hg : S.θ g1 ≠ 0) [Nonempty S.Cfg] :
    (∀ g A, S.W (S.act g A) = S.W A) ↔ S.anomaly = 0 := by
  constructor
  · intro h
    obtain ⟨A⟩ := ‹Nonempty S.Cfg›
    have h1 := h g1 A
    rw [S.shift] at h1
    have h2 : S.anomaly * S.θ g1 = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_right hg
  · intro ha g A
    rw [S.shift, ha, zero_mul, add_zero]

/-- The constant tower: everything is future-indistinguishable. -/
def constTower (X : Type) : Tower X Unit where
  f := id
  ρ _ := ()
  fin := Set.toFinite _

theorem constTower_futEq {X : Type} (x y : X) : (constTower X).FutEq x y := fun _ => rfl

/-- H1a is not forced: on the anomalous setting the constant tower makes gauge invisible, but W is
not an observable. -/
theorem r1_H1a_not_forced :
    (∀ g A, (constTower ℤ).FutEq A (anomalousGauge.act g A)) ∧
      ¬ Observable (constTower ℤ) anomalousGauge.W := by
  refine ⟨fun g A => constTower_futEq _ _, fun h => ?_⟩
  have := h 0 1 (constTower_futEq _ _)
  simp [anomalousGauge] at this

/-- A tower on ℤ that reads whether the state is zero. -/
def zeroTower : Tower ℤ Bool where
  f := id
  ρ x := decide (x = 0)
  fin := Set.toFinite _

/-- H1b is not forced: this tower sees the gauge transformation 0 ↦ 1. -/
theorem r1_H1b_not_forced : ¬ ∀ g A, zeroTower.FutEq A (anomalousGauge.act g A) := fun h => by
  have := h (show anomalousGauge.G from (1 : ℤ)) 0 0
  simp [zeroTower, anomalousGauge] at this

/-! ## R2: coupling ↦ value in units of the scale -/

/-- The coupling registration as scale data, for any mass dimension. -/
def couplingScaleData (g : ℚ) (d : ℤ) : ScaleData Unit ℚ where
  m t _ := g * (2 : ℚ) ^ (-(d * (t : ℤ)))
  fin _ := Set.toFinite _
  r _ v := v * (2 : ℚ) ^ d
  refine t _ := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    congr 2
    push_cast
    ring
  sep _ _ _ := rfl

/-- The scale form of the bridge holds for the coupling registration whatever d is. -/
theorem coupling_scale_form (g : ℚ) (d : ℤ) :
    (∀ t, AAt (couplingScaleData g d).toSystem t) ∧ (∀ t, CAt (couplingScaleData g d).toSystem t) ∧
      (∀ t, FAt (couplingScaleData g d).toSystem t) ∧
      (∀ t x, (couplingScaleData g d).m t x =
        (couplingScaleData g d).r t ((couplingScaleData g d).m (t + 1) x)) ∧
      HistorySeparates (couplingScaleData g d).toSystem :=
  ⟨toSystem_A _, toSystem_C _, toSystem_F _, (couplingScaleData g d).refine, toSystem_history _⟩

/-- Literal persistence of the same registration holds only for d = 0. -/
theorem coupling_literal_S_iff (g : ℚ) (hg : g ≠ 0) (d : ℤ) :
    Always (SAt (couplingScaleData g d).toSystem) ↔ d = 0 :=
  persistence_iff_marginal g hg d

/-- **R2 no-go.** A nonzero coupling of mass dimension 1 satisfies the scale form of the bridge
but is not marginal. -/
theorem r2_no_go :
    ((∀ t, AAt (couplingScaleData 1 1).toSystem t) ∧ (∀ t, CAt (couplingScaleData 1 1).toSystem t) ∧
      (∀ t, FAt (couplingScaleData 1 1).toSystem t) ∧
      HistorySeparates (couplingScaleData 1 1).toSystem) ∧
      ¬ Always (SAt (couplingScaleData 1 1).toSystem) := by
  obtain ⟨hA, hC, hF, -, hH⟩ := coupling_scale_form 1 1
  exact ⟨⟨hA, hC, hF, hH⟩, fun h => by
    have := (coupling_literal_S_iff 1 one_ne_zero 1).1 h
    omega⟩

/-! ## R3: composite state ↦ local statistics -/

theorem closed_iterate {X M : Type} (T : Tower X M) (h : M → M)
    (hc : ∀ x, T.ρ (T.f x) = h (T.ρ x)) (n : ℕ) (x : X) :
    T.ρ (T.f^[n] x) = h^[n] (T.ρ x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, hc, Function.iterate_succ_apply]

theorem r3_futEq_iff {X M : Type} (T : Tower X M) (h : M → M)
    (hc : ∀ x, T.ρ (T.f x) = h (T.ρ x)) (x y : X) : T.FutEq x y ↔ T.ρ x = T.ρ y :=
  ⟨fun hf => hf 0, fun he n => by rw [closed_iterate T h hc, closed_iterate T h hc, he]⟩

/-- **R3, conditional.** With dynamically closed statistics, futures separate states exactly when
the statistics are injective. -/
theorem r3_iff {X M : Type} (T : Tower X M) (h : M → M) (hc : ∀ x, T.ρ (T.f x) = h (T.ρ x)) :
    (∀ x y, T.FutEq x y → x = y) ↔ Function.Injective T.ρ := by
  simp_rw [r3_futEq_iff T h hc]
  rfl

theorem r3_iff_R {X M : Type} (T : Tower X M) (h : M → M) (hc : ∀ x, T.ρ (T.f x) = h (T.ρ x))
    (t : ℕ) : (∀ x y, T.FutEq x y → x = y) ↔ RAt (localReg T.ρ) t :=
  (r3_iff T h hc).trans (separation_iff_local_tomography T.ρ t).symm

/-- Statistics that are not dynamically closed: states 0 and 1 have the same statistics but
different futures. -/
def openTower : Tower (Fin 3) Bool where
  f := ![2, 1, 2]
  ρ := ![false, false, true]
  fin := Set.toFinite _

/-- **H3 is needed.** Futures separate the states of `openTower`, but its statistics are not
injective. -/
theorem r3_H3_needed :
    (∀ x y, openTower.FutEq x y → x = y) ∧ ¬ Function.Injective openTower.ρ := by
  have key : ∀ x y : Fin 3, (![false, false, true] : Fin 3 → Bool) x = ![false, false, true] y →
      (![false, false, true] : Fin 3 → Bool) ((![2, 1, 2] : Fin 3 → Fin 3) x) =
        ![false, false, true] ((![2, 1, 2] : Fin 3 → Fin 3) y) → x = y := by decide
  refine ⟨fun x y h => key x y (h 0) (h 1), fun h => ?_⟩
  have := @h 0 1 rfl
  exact absurd this (by decide)

/-! ## R4: unified interaction ↦ normalisation of each factor -/

theorem r4_coherent {X M ι : Type} (T : Tower X M) (u : ι → X) (N : X → ℚ)
    (hN : Observable T N) (hind : ∀ i j, T.FutEq (u i) (u j)) (t : ℕ) :
    CAt (metricReg (N ∘ u)) t :=
  (coherence_iff_one_metric (N ∘ u) t).2 fun i j => hN _ _ (hind i j)

/-- The identity tower on `Bool`: futures separate the two states. -/
def boolTower : Tower Bool Bool where
  f := id
  ρ := id
  fin := Set.toFinite _

theorem r4_H4b_needed :
    Observable boolTower (fun b : Bool => if b then (1 : ℚ) else 2) ∧
      ¬ CAt (metricReg ((fun b : Bool => if b then (1 : ℚ) else 2) ∘ id)) 0 := by
  refine ⟨fun x y h => by rw [show x = y from h 0], fun h => ?_⟩
  have := (coherence_iff_one_metric _ 0).1 h true false
  norm_num at this

theorem r4_H4a_needed :
    (∀ i j : Bool, (constTower Bool).FutEq (id i) (id j)) ∧
      ¬ CAt (metricReg ((fun b : Bool => if b then (1 : ℚ) else 2) ∘ id)) 0 :=
  ⟨fun _ _ => constTower_futEq _ _, r4_H4b_needed.2⟩

/-! ## R5: admissible content ↦ its count -/

/-- A separating, complete record of the content set with burden `b`. -/
def RecordAdm (Ω : Type) [Fintype Ω] [DecidableEq Ω] (b : ℕ) : Prop :=
  ∃ r : Ω → Finset Ω, Function.Injective r ∧ (∀ x, (r x).Nonempty) ∧ RecordBurden.burden r = b

/-- **R5, conditional on H5.** The least separating, complete record burden of a finite content
set is its count. -/
theorem r5_burden_is_count (Ω : Type) [Fintype Ω] [DecidableEq Ω] :
    sInf {b : ℕ | RecordAdm Ω b} = Fintype.card Ω := by
  have hadm : RecordAdm Ω (Fintype.card Ω) :=
    ⟨fun x => {x}, fun _ _ h => Finset.singleton_injective h, fun _ => Finset.singleton_nonempty _,
      by simp [RecordBurden.burden]⟩
  apply le_antisymm (Nat.sInf_le (s := {b : ℕ | RecordAdm Ω b}) hadm)
  refine le_csInf (s := {b : ℕ | RecordAdm Ω b}) ⟨_, hadm⟩ fun k hk => ?_
  obtain ⟨r, _, hF, hr⟩ := hk
  rw [← hr]
  exact RecordBurden.burden_ge r hF

/-- The identity tower on `Fin n`. -/
def idTower (n : ℕ) : Tower (Fin n) (Fin n) where
  f := id
  ρ := id
  fin := Set.toFinite _

/-- **The tower does not select.** Every count is registered by a tower whose futures separate
states. -/
theorem r5_every_count (n : ℕ) :
    (∀ x y, (idTower n).FutEq x y → x = y) ∧ Fintype.card (Fin n) = n :=
  ⟨fun _ _ h => h 0, Fintype.card_fin n⟩

end ToE.BridgeReadings
