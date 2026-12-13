import Mathlib
import FutureQuotient
import ReplayFixed
import Development
import DistinctionTime
import LastingDynamics
import SpineInterface

/-!
# Which readout R_ω receives, and when it is free

`FutureQuotient` classifies the first-run recipient of a readout `r : ℕ → O`: it is ℕ exactly
when `r` is not eventually periodic, and otherwise finite with `m + p` classes. Three earlier
results looked as if they disagreed: `ReplayFixed` (the registration state stabilises, period
one), `FutureQuotient` (ℕ under the scale clause `sep`) and `LastingDynamics` (lasting motion
below the registration). They do not disagree. They are about different readouts of the same
run, and this file proves which recipient each readout has.

## General facts about readouts

* `separates_of_injective`, `recipient_nat_of_separates`: an injective readout separates, and
  then the recipient is ℕ.
* `eventuallyConst_recipient`: a readout constant from replay `N` has recipient congruence
  `tailRel m 1` with `m ≤ N`, so exactly `m + 1` classes and period one.
  `constant_recipient`: a constant readout has a one-point recipient.

## (a) The registration-state readout

* `registration_recipient`: under the six (form `P`), every readout of the registration state
  `ReplayFixed.state s` (any function of it) has a finite recipient of period one, with at most
  `N + 1` classes for the settling replay `N` (`Development.P_eventually_static`).
* `registration_recipient_completion`: the same from persistence, single-valuedness and
  completion at `N` (`ReplayFixed.completion_fixed_point`), with `m ≤ N`;
  `registration_recipient_finite`: from `ReplayFixed.replay_state_stabilises`.
* `registration_state_not_injective`, `registration_scale_not_separates`: the registration
  states of the run are not injective in time, so no scale registration of them separates
  replay times. On this layer the clause `sep` (as separation of the run) is refuted by the six.

## (b) Count readouts

* `count_readout_free`: the replay count itself (the clock) separates and gives ℕ. This is the
  free first run of `first_run_scale_free`: it is ℕ because the readout is the count.
* `itime_separates_iff`: the distinction-time readout `DistinctionTime.itime ρ` separates iff
  `ρ` does. Counting distinctions adds no freedom: it inherits the recipient class of the readout
  it counts. `registration_itime_bounded`: for the registration readout it is bounded.

## (c) The spine readout of the lasting replay

For a skew `T` on a finite-dimensional real inner product space and `λ ≠ 0`:
* `orbit_injective`: if `T y ≠ 0` the replay orbit of `y` is injective (the norm strictly
  decreases); `orbit_const`: if `T y = 0` it is constant. `fixed_iff`: `T y = 0` iff `y` is its
  own projection onto `ker T`, the fixed space.
* `spine_separates_iff`, `burden_separates_iff`, `spine_orbit_injective_iff`: the state readout,
  the burden readout and orbit injectivity all hold iff `T y ≠ 0`.
* `spine_recipient`: recipient ℕ if `T y ≠ 0`, a single point if `T y = 0`. A convergent orbit
  that is not eventually constant is never eventually periodic, so the converging lasting motion
  does give the free recipient.
* `spine_scale_separates_iff`: for every scale registration of the spine state space, the scale
  profile of the orbit separates iff `T y ≠ 0`.
* `cantorScale`, `spine_cantor_injection`: such a scale registration exists (binary prefixes
  through an injection into Cantor space), so carrying a scale form is never the obstacle.

## Unified classification

* `spine_condition_iff`: `τσ y ≠ 0` iff σ is not an involution and `y` is off `ker τσ`.
* `romega_classification`: for every system satisfying the six, every settled registration `k₁`
  and reference registration `k₂` with the same used marks (σ their relative permutation,
  `SpineInterface.relPerm`), every numbering, `λ ≠ 0` and start `y`: the registration readout
  has a finite period-one recipient with `m + 1 ≤ N + 1` classes; the spine readout separates
  (recipient ℕ) iff the relative permutation is not an involution and `y` is off the fixed
  space, and otherwise has a one-point recipient; and a reference taken after settling gives
  the one-point recipient for every start.

## Independence of `sep` on the spine layer

* `sep_holds_model`: `cycleSys` satisfies the six; with its replay-0 registration as reference
  some spine start separates, has recipient ℕ, and separates under every scale registration
  (one exists).
* `sep_fails_model`: the same system with its settled registration as reference: every spine
  start has a one-point recipient, no scale registration separates, and the registration readout
  never separates.
* `sep_fails_at_fixed_start`: with the lasting reference, the start `0` (in the fixed space) does
  not separate either.

## Verdict

The clause `sep`, read as separation of the run, is not forced by the six. It is refuted for the
registration layer (every readout of the registration state is finite, period one) and
independent for the spine layer. There it is decided by two extra data the six do not supply:
a reference registration whose relative permutation with the settled one is not an involution
(`SpineInterface`), and a spine start off the fixed space `ker τσ`. Given those, R_ω of the spine
readout is ℕ; otherwise it is a point. The free ℕ of `first_run_scale_free` is the recipient of
the count readout, which is free by construction. What stays premise: which readout is the
physical R_ω, the reference registration and the spine start.
-/

namespace ToE.RomegaRecipient

open Function Filter Topology
open ToE.FutureQuotient

section Readouts

variable {O : Type*} (r : ℕ → O)

theorem separates_of_injective (h : Injective r) : Separates r :=
  fun _ _ hab => h (futureEquiv_readout Nat.succ r hab)

theorem recipient_nat_of_separates (h : Separates r) :
    Nonempty (Recipient Nat.succ r ≃ ℕ) :=
  ⟨(Equiv.ofBijective (Recipient.mk Nat.succ r) ⟨fun x y hxy =>
    h x y ((Recipient.mk_eq_iff _ _ x y).1 hxy), Recipient.mk_surjective _ _⟩).symm⟩

theorem eventuallyConst_futureEquiv {N : ℕ} (h : ∀ n, N ≤ n → r n = r N) :
    futureEquiv Nat.succ r N (N + 1) := by
  rw [futureEquiv_nat_iff]
  intro k
  rw [h (N + k) (by omega), h (N + 1 + k) (by omega)]

theorem eventuallyConst_recipient {N : ℕ} (h : ∀ n, N ≤ n → r n = r N) :
    ∃ m, m ≤ N ∧ (∀ a b, futureEquiv Nat.succ r a b ↔ tailRel m 1 a b) ∧
      Nonempty (Recipient Nat.succ r ≃ Fin (m + 1)) := by
  rcases recipient_dichotomy r with hs | ⟨m, p, hp, hiff⟩
  · have := hs _ _ (eventuallyConst_futureEquiv r h)
    omega
  · have hp1 : p = 1 := by
      have hc : ∀ n, max m N ≤ n → r n = r (max m N) := fun n hn =>
        (h n (le_trans (le_max_right _ _) hn)).trans (h _ (le_max_right _ _)).symm
      rcases (hiff _ _).1 (eventuallyConst_futureEquiv r hc) with he | ⟨-, -, hmod⟩
      · omega
      · have := (Nat.modEq_iff_dvd' (Nat.le_succ _)).1 hmod
        exact Nat.dvd_one.1 (by simpa using this)
    subst hp1
    have hmN : m ≤ N := by
      rcases (hiff _ _).1 (eventuallyConst_futureEquiv r h) with he | ⟨hm, -, -⟩
      · omega
      · exact hm
    exact ⟨m, hmN, hiff, ⟨(Quotient.congr (Equiv.refl ℕ) (fun a b => hiff a b)).trans
      (tailQuotientEquiv m 1 one_pos)⟩⟩

theorem constant_recipient (h : ∀ n, r n = r 0) :
    Nonempty (Recipient Nat.succ r ≃ Fin 1) := by
  obtain ⟨m, hm, -, he⟩ := eventuallyConst_recipient r (N := 0) (fun n _ => h n)
  obtain rfl : m = 0 := by omega
  exact he

theorem eventuallyConst_not_separates {N : ℕ} (h : ∀ n, N ≤ n → r n = r N) : ¬ Separates r :=
  fun hs => by have := hs _ _ (eventuallyConst_futureEquiv r h); omega

end Readouts

/-! ## 2. The registration-state readout -/

section Registration

open ToE.SixConditions ToE.ReplayFixed ToE.Development

theorem state_eventually_const (s : System) (hP : P s) :
    ∃ N, ∀ n, N ≤ n → state s n = state s N := by
  obtain ⟨N, hN⟩ := P_eventually_static s hP
  exact ⟨N, fun n hn => Set.ext fun q => hN q.1 q.2 n hn⟩

theorem registration_recipient (s : System) (hP : P s) {O : Type*}
    (g : Set (s.Ω × s.Λ) → O) :
    ∃ N m, m ≤ N ∧ (∀ n, N ≤ n → state s n = state s N) ∧ ¬ Separates (g ∘ state s) ∧
      Nonempty (Recipient Nat.succ (g ∘ state s) ≃ Fin (m + 1)) := by
  obtain ⟨N, hN⟩ := state_eventually_const s hP
  have hc : ∀ n, N ≤ n → (g ∘ state s) n = (g ∘ state s) N := fun n hn => by
    simp only [comp_apply, hN n hn]
  obtain ⟨m, hm, -, he⟩ := eventuallyConst_recipient _ hc
  exact ⟨N, m, hm, hN, eventuallyConst_not_separates _ hc, he⟩

theorem registration_recipient_completion (s : System) (hS : Always (SAt s))
    (hC : Always (CAt s)) (N : ℕ) (hF : FAt s N) {O : Type*} (g : Set (s.Ω × s.Λ) → O) :
    ∃ m, m ≤ N ∧ Nonempty (Recipient Nat.succ (g ∘ state s) ≃ Fin (m + 1)) := by
  have hc : ∀ n, N ≤ n → (g ∘ state s) n = (g ∘ state s) N := fun n hn => by
    simp only [comp_apply, completion_fixed_point s hS hC N hF n hn]
  obtain ⟨m, hm, -, he⟩ := eventuallyConst_recipient _ hc
  exact ⟨m, hm, he⟩

theorem registration_recipient_finite (s : System) [Finite s.Ω] [Finite s.Λ]
    (hS : Always (SAt s)) {O : Type*} (g : Set (s.Ω × s.Λ) → O) :
    ∃ m, Nonempty (Recipient Nat.succ (g ∘ state s) ≃ Fin (m + 1)) := by
  obtain ⟨N, hN⟩ := replay_state_stabilises s hS
  have hc : ∀ n, N ≤ n → (g ∘ state s) n = (g ∘ state s) N := fun n hn => by
    simp only [comp_apply, hN n hn]
  obtain ⟨m, -, -, he⟩ := eventuallyConst_recipient _ hc
  exact ⟨m, he⟩

theorem registration_state_not_injective (s : System) (hP : P s) : ¬ Injective (state s) := by
  intro hi
  obtain ⟨N, hN⟩ := state_eventually_const s hP
  have := hi (hN (N + 1) (by omega))
  omega

theorem registration_scale_not_separates (s : System) (hP : P s) {Λ' : Type}
    (D : ToE.ScaleSpaces.ScaleData (Set (s.Ω × s.Λ)) Λ') :
    ¬ Separates (fun n t => D.m t (state s n)) := by
  obtain ⟨-, -, -, -, h, -⟩ := registration_recipient s hP (fun X t => D.m t X)
  exact h

end Registration

/-! ## 3. The count readouts -/

section Count

open ToE.DistinctionTime

theorem count_readout_free :
    Separates (fun n : ℕ => n) ∧ Nonempty (Recipient Nat.succ (fun n : ℕ => n) ≃ ℕ) :=
  ⟨separates_of_injective _ injective_id,
    recipient_nat_of_separates _ (separates_of_injective _ injective_id)⟩

theorem itime_separates_iff {O : Type*} (ρ : ℕ → O) : Separates (itime ρ) ↔ Separates ρ := by
  constructor
  · intro hs
    by_contra hρ
    rcases recipient_dichotomy ρ with h | ⟨m, p, hp, hiff⟩
    · exact hρ h
    · refine eventuallyConst_not_separates (itime ρ) (N := m + p) (fun n hn => ?_) hs
      rw [itime_eventually ρ hp hiff n (by omega), itime_eventually ρ hp hiff (m + p) (by omega)]
  · intro h
    refine separates_of_injective _ (fun a b hab => ?_)
    have e := (itime_eq_succ_iff ρ).2 h
    have := e a
    rw [hab, e b] at this
    omega

open ToE.SixConditions ToE.ReplayFixed in
theorem registration_itime_bounded (s : System) (hP : P s) :
    ∃ B, ∀ n, itime (state s) n ≤ B := by
  obtain ⟨N, hN⟩ := state_eventually_const s hP
  exact (itime_bounded_iff _).2 ⟨N, 1, one_pos, fun x hx => by rw [hN _ (by omega), hN x hx]⟩

end Count

/-! ## 4. The spine readout of the lasting replay -/

section Spine

open scoped InnerProductSpace
open ToE.ParityAndReversibility (replay replay_spec replay_unique)
open ToE.LastingDynamics

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (T : E →L[ℝ] E) (hT : ∀ y, ⟪T y, y⟫_ℝ = 0)

theorem orbit_injective {lam : ℝ} (hlam : lam ≠ 0) {y : E} (hy : T y ≠ 0) :
    Injective (fun k => (replay T hT lam)^[k] y) := by
  have hanti : StrictAnti (fun k => ‖(replay T hT lam)^[k] y‖) :=
    strictAnti_nat_of_succ_lt (fun k => strict_decrease T hT hlam hy k)
  intro a b hab
  exact hanti.injective (show ‖(replay T hT lam)^[a] y‖ = ‖(replay T hT lam)^[b] y‖ by
    simp only at hab; rw [hab])

theorem orbit_const {lam : ℝ} (hlam : lam ≠ 0) {y : E} (hy : T y = 0) (k : ℕ) :
    (replay T hT lam)^[k] y = y :=
  iterate_fixed ((replay_eq_self_iff T hT hlam y).2 hy) k

theorem fixed_iff (y : E) :
    T y = 0 ↔ (LinearMap.ker (T : E →ₗ[ℝ] E)).starProjection y = y := by
  rw [Submodule.starProjection_eq_self_iff, LinearMap.mem_ker]
  rfl

theorem spine_separates_iff {lam : ℝ} (hlam : lam ≠ 0) (y : E) :
    Separates (fun k => (replay T hT lam)^[k] y) ↔ T y ≠ 0 := by
  refine ⟨fun hs hy => ?_, fun hy => separates_of_injective _ (orbit_injective T hT hlam hy)⟩
  exact eventuallyConst_not_separates _ (N := 0)
    (fun n _ => (orbit_const T hT hlam hy n).trans (orbit_const T hT hlam hy 0).symm) hs

theorem burden_separates_iff {lam : ℝ} (hlam : lam ≠ 0) (y : E) :
    Separates (fun k => ‖(replay T hT lam)^[k] y‖) ↔ T y ≠ 0 := by
  refine ⟨fun hs hy => ?_, fun hy => separates_of_injective _ ?_⟩
  · exact eventuallyConst_not_separates _ (N := 0)
      (fun n _ => by simp only [orbit_const T hT hlam hy]) hs
  · exact (strictAnti_nat_of_succ_lt (fun k => strict_decrease T hT hlam hy k)).injective

theorem spine_recipient {lam : ℝ} (hlam : lam ≠ 0) (y : E) :
    (T y ≠ 0 → Nonempty (Recipient Nat.succ (fun k => (replay T hT lam)^[k] y) ≃ ℕ)) ∧
      (T y = 0 → Nonempty (Recipient Nat.succ (fun k => (replay T hT lam)^[k] y) ≃ Fin 1)) :=
  ⟨fun hy => recipient_nat_of_separates _ ((spine_separates_iff T hT hlam y).2 hy),
    fun hy => constant_recipient _ (fun n => (orbit_const T hT hlam hy n).trans
      (orbit_const T hT hlam hy 0).symm)⟩

theorem spine_orbit_injective_iff {lam : ℝ} (hlam : lam ≠ 0) (y : E) :
    Injective (fun k => (replay T hT lam)^[k] y) ↔ T y ≠ 0 := by
  refine ⟨fun hi hy => ?_, orbit_injective T hT hlam⟩
  have := @hi 0 1 ((orbit_const T hT hlam hy 0).trans (orbit_const T hT hlam hy 1).symm)
  omega

theorem spine_scale_separates_iff {Λ' : Type} (D : ToE.ScaleSpaces.ScaleData E Λ') {lam : ℝ}
    (hlam : lam ≠ 0) (y : E) :
    Separates (scaleProfile D (replay T hT lam) y) ↔ T y ≠ 0 :=
  (scale_separates_iff D _ y).trans (spine_orbit_injective_iff T hT hlam y)

end Spine

/-! ## 5. A scale registration exists on any state space of size at most the continuum -/

section Cantor

/-- The binary-prefix scale registration through an injection into Cantor space. -/
def cantorScale {X : Type} (ι : X → ℕ → Bool) (hι : Injective ι) :
    ToE.ScaleSpaces.ScaleData X (List Bool) where
  m t x := (List.range t).map (ι x)
  fin t := (List.finite_length_eq Bool t).subset (by rintro _ ⟨x, rfl⟩; simp)
  r t l := l.take t
  refine t x := by
    rw [List.range_succ, List.map_append, List.take_left' (by simp)]
  sep x y h := hι (funext fun i => by
    have := h (i + 1)
    rw [List.range_succ, List.map_append, List.map_append] at this
    have := (List.append_inj' this (by simp)).2
    simpa using this)

open ToE.SpineJoin (E) in
theorem spine_cantor_injection (n : Type) [Fintype n] :
    ∃ ι : E n → ℕ → Bool, Injective ι := by
  have h1 : Cardinal.mk (E n) = Cardinal.mk (n × n → ℝ) := Cardinal.mk_congr (WithLp.equiv 2 _)
  have h2 : Cardinal.mk (n × n → ℝ) ≤ Cardinal.continuum := by
    rw [← Cardinal.power_def, Cardinal.mk_real]
    calc Cardinal.continuum ^ Cardinal.mk (n × n)
        ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
          Cardinal.power_le_power_left Cardinal.continuum_ne_zero Cardinal.mk_le_aleph0
      _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
  have h3 : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
    rw [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  have : Cardinal.mk (E n) ≤ Cardinal.mk (ℕ → Bool) := by rw [h1, h3]; exact h2
  obtain ⟨f⟩ := this
  exact ⟨f, f.injective⟩

end Cantor

/-! ## 6. The unified classification over every model of the six -/

section Unified

open scoped InnerProductSpace
open ToE.SixConditions ToE.ReplayFixed ToE.Development ToE.SpineInterface
open ToE.SpineJoin (E tau tau_skew)
open ToE.ParityAndReversibility (replay)
open ToE.BurdenIsStatus (coordPerm)
open ToE.LastingDynamics

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The spine condition: τσ moves `y` iff σ is not an involution and `y` is off the fixed space. -/
theorem spine_condition_iff (σ : Equiv.Perm n) (y : E n) :
    tau σ y ≠ 0 ↔ (∃ a, σ (σ a) ≠ a) ∧
      (LinearMap.ker (tau σ : E n →ₗ[ℝ] E n)).starProjection y ≠ y := by
  have e := fixed_iff (tau σ) y
  refine ⟨fun hy => ⟨(tau_ne_zero_iff σ).1 fun h => hy (by rw [h]; rfl), fun h => hy (e.2 h)⟩,
    fun h hy => h.2 (e.1 hy)⟩

/-- **R_ω classified for every model of the six.** For a system satisfying the six (form P),
a settled registration `k₁`, a reference registration `k₂` of the same possibilities onto the
same marks, a numbering and `λ ≠ 0`, with σ the relative permutation and `y` the start of the
spine replay:
1. the registration-state readout has a finite recipient of period one, `m + 1` classes with
   `m` at most the settling replay;
2. the spine readout separates (recipient ℕ) iff the relative permutation is not an involution
   and `y` is not in the fixed space `ker τσ`; otherwise the spine recipient is a point;
3. a reference taken after settling gives the point recipient for every start. -/
theorem romega_classification (s : System) (hP : P s) (k₁ k₂ : s.Ω → s.Λ)
    (h₁ : Injective k₁) (h₂ : Injective k₂) (hr : Set.range k₁ = Set.range k₂)
    (eΩ : s.Ω ≃ n) {lam : ℝ} (hlam : lam ≠ 0) (y : E n) :
    let g := relPerm k₁ k₂ h₁ h₂ hr
    let σ := coordPerm eΩ g
    let f := replay (tau σ) (tau_skew σ) lam
    (∃ N m, m ≤ N ∧ (∀ t, N ≤ t → state s t = state s N) ∧ ¬ Separates (state s) ∧
        Nonempty (Recipient Nat.succ (state s) ≃ Fin (m + 1))) ∧
      (Separates (fun k => f^[k] y) ↔ (∃ x, g (g x) ≠ x) ∧
        (LinearMap.ker (tau σ : E n →ₗ[ℝ] E n)).starProjection y ≠ y) ∧
      (tau σ y ≠ 0 → Nonempty (Recipient Nat.succ (fun k => f^[k] y) ≃ ℕ)) ∧
      (tau σ y = 0 → Nonempty (Recipient Nat.succ (fun k => f^[k] y) ≃ Fin 1)) ∧
      (∃ N, ∀ t₁ t₂, N ≤ t₁ → N ≤ t₂ → Registers s t₁ k₁ → Registers s t₂ k₂ →
        ¬ Separates (fun k => f^[k] y)) := by
  intro g σ f
  refine ⟨registration_recipient s hP id, ?_, (spine_recipient _ _ hlam y).1,
    (spine_recipient _ _ hlam y).2, ?_⟩
  · rw [spine_separates_iff _ _ hlam, spine_condition_iff, coordPerm_moves_iff]
  · obtain ⟨N, hN⟩ := post_settling_static (n := n) s hP
    refine ⟨N, fun t₁ t₂ ht₁ ht₂ r₁ r₂ hs => ?_⟩
    have hfix := hN t₁ t₂ ht₁ ht₂ k₁ k₂ h₁ h₂ hr r₁ r₂ eΩ lam
    refine eventuallyConst_not_separates _ (N := 0) (fun k _ => ?_) hs
    show f^[k] y = f^[0] y
    exact (iterate_fixed (hfix y) k)

end Unified

/-! ## 7. The separation clause is independent of the six on the spine layer -/

section Independence

open ToE.SixConditions ToE.SpineInterface
open ToE.SpineJoin (E tau tau_skew)
open ToE.ParityAndReversibility (replay)
open ToE.BurdenIsStatus (coordPerm)
open ToE.LastingDynamics

/-- The relative permutation of `cycleSys`: settled registration against its replay-0 three-cycle. -/
noncomputable abbrev cycleRel : Equiv.Perm (Fin 3) :=
  relPerm (id : Fin 3 → Fin 3) (finRotate 3) injective_id (finRotate 3).injective cycleSys_range

/-- The relative permutation of `cycleSys` against its own settled registration. -/
noncomputable abbrev settledRel : Equiv.Perm (Fin 3) :=
  relPerm (id : Fin 3 → Fin 3) id injective_id injective_id rfl

theorem cycleRel_moves : ∃ x, cycleRel (cycleRel x) ≠ x := by
  have hg : ∀ x, finRotate 3 (cycleRel x) = x := relPerm_spec _ _ _ _ _
  have hg' : ∀ x, cycleRel x = (finRotate 3).symm x := fun x => by
    rw [Equiv.eq_symm_apply]; exact hg x
  exact ⟨0, by rw [hg', hg']; decide⟩

/-- **A model of the six whose spine readout separates.** `cycleSys` satisfies the six; with its
replay-0 registration as reference there is a spine start whose readout separates, whose
recipient is ℕ, and whose orbit separates under every scale registration of the spine state
space (one of which exists). -/
theorem sep_holds_model {lam : ℝ} (hlam : lam ≠ 0) :
    let σ := coordPerm (Equiv.refl (Fin 3)) cycleRel
    let f := replay (tau σ) (tau_skew σ) lam
    P cycleSys ∧ Registers cycleSys 0 (finRotate 3) ∧ Registers cycleSys 1 id ∧
      ∃ y : E (Fin 3), Separates (fun k => f^[k] y) ∧
        Nonempty (Recipient Nat.succ (fun k => f^[k] y) ≃ ℕ) ∧
        (∀ {Λ' : Type} (D : ToE.ScaleSpaces.ScaleData (E (Fin 3)) Λ'),
          Separates (scaleProfile D f y)) ∧
        Nonempty (ToE.ScaleSpaces.ScaleData (E (Fin 3)) (List Bool)) := by
  intro σ f
  have hmove : ∃ a, σ (σ a) ≠ a := (coordPerm_moves_iff _ _).2 cycleRel_moves
  obtain ⟨y, hy⟩ := exists_tau_ne_zero σ ((tau_ne_zero_iff σ).2 hmove)
  obtain ⟨ι, hι⟩ := spine_cantor_injection (Fin 3)
  exact ⟨P_cycleSys, cycleSys_registers_zero, cycleSys_registers_one, y,
    (spine_separates_iff _ _ hlam y).2 hy, (spine_recipient _ _ hlam y).1 hy,
    fun D => (spine_scale_separates_iff _ _ D hlam y).2 hy, ⟨cantorScale ι hι⟩⟩

/-- **The same model with a settled reference: nothing separates.** With the settled
registration as its own reference, every spine start has a point recipient and no scale
registration separates its orbit; and the registration readout of `cycleSys` never separates. -/
theorem sep_fails_model {lam : ℝ} (hlam : lam ≠ 0) :
    let σ := coordPerm (Equiv.refl (Fin 3)) settledRel
    let f := replay (tau σ) (tau_skew σ) lam
    P cycleSys ∧ ¬ Separates (ToE.ReplayFixed.state cycleSys) ∧
      ∀ y : E (Fin 3), ¬ Separates (fun k => f^[k] y) ∧
        Nonempty (Recipient Nat.succ (fun k => f^[k] y) ≃ Fin 1) ∧
        ∀ {Λ' : Type} (D : ToE.ScaleSpaces.ScaleData (E (Fin 3)) Λ'),
          ¬ Separates (scaleProfile D f y) := by
  intro σ f
  have h1 : σ = 1 := by
    have : settledRel = 1 := relPerm_eq_one _ _ _ _
    simp only [σ, this]; ext i; simp [coordPerm]
  have h0 : ∀ y, tau σ y = 0 := fun y => by
    by_contra hne
    obtain ⟨a, ha⟩ := (spine_condition_iff σ y).1 hne |>.1
    exact ha (by rw [h1]; rfl)
  obtain ⟨-, -, -, -, hreg, -⟩ := registration_recipient cycleSys P_cycleSys id
  refine ⟨P_cycleSys, hreg, fun y => ⟨fun hs => (spine_separates_iff _ _ hlam y).1 hs (h0 y),
    (spine_recipient _ _ hlam y).2 (h0 y),
    fun D hs => (spine_scale_separates_iff _ _ D hlam y).1 hs (h0 y)⟩⟩

/-- In the lasting model, a start in the fixed space (here `0`) also gives the point recipient:
the start, not only the reference, decides. -/
theorem sep_fails_at_fixed_start {lam : ℝ} (hlam : lam ≠ 0) :
    let σ := coordPerm (Equiv.refl (Fin 3)) cycleRel
    let f := replay (tau σ) (tau_skew σ) lam
    ¬ Separates (fun k => f^[k] (0 : E (Fin 3))) :=
  fun hs => (spine_separates_iff _ _ hlam 0).1 hs (map_zero _)

end Independence

end ToE.RomegaRecipient
