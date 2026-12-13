import Mathlib
import Development
import ConditionNeighbourhood
import NativeGauge
import NativeComplex
import RomegaRecipient
import CarrierContingency
import LawSelection

/-!
# The initial state: what the six conditions force, what lasting structure needs, what is free

One theorem-backed account of the initial state of a system satisfying the six conditions
(form `SixConditions.P`). No premise is adopted; every "free" item is shown by models of the
six both ways. Main result: `initial_state_statement`, the conjunction of the five theorems below.

## 1. Forced (`forced`)

Every model of the six has finitely many and at least two possibilities, and one settling
replay `N` after which: the registration is constant; the relative permutation between any two
registrations is the identity; every plaquette is flat in every frame; relative to any
post-settling reference there is no motion below the registration, no lasting motion and
`J = 0`. Given a start with nothing registered, a development step occurs.

## 2. Necessary (`necessary`, `curvature_iff_change`, `lasting_needs_change`)

For a relative permutation σ and `λ ≠ 0`: lasting motion ⇔ `J ≠ 0` ⇔ σ is not an involution ⇔
a continuous symmetry (a continuous one-parameter group of burden isometries commuting with τσ,
`ContSym`) moves the lasting sector. Each needs at least three possibilities: every
permutation of at most two points is an involution. A plaquette is curved iff the registration
changed between its replays; lasting motion relative to a reference needs such a change.

## 3. Free (`free`)

Initial data, each realised both ways by models of the six: the relative permutation σ (every π
of every `n ≥ 2`), hence whether `J` exists (`n ≥ 3`), the frequency structure of `J` (order
three: `J` unique up to sign; a 3+4 cycle: a second complex structure), the dimension of the
lasting sector (`ℂ³`, `ℂ⁵`); the start at the point; the spine start (off or on `ker τσ`); the
size `|Ω|`; mode independence (`|Ω| = 2` against `3`); and the replay parameter λ, not system
data, which decides whether the cone K is a law of the τ replay (`LawSelection.replay_K_iff`:
iff `|λ| ≥ 1` at `n = 4`).

## 4. Selection (`selection`)

The dynamics does not single out the six: every σ is the native step of `rot σ` (the six
without S) and a reference relative permutation under the six; inside the six without S the
six-models are exactly the static ones. Under the six lasting motion needs a pre-settling
reference. Observable difference: curvature at arbitrarily late replays. `rot π`, π ≠ 1, is
curved between every two successive replays; every six-model is flat after settling. So an
observation of lasting motion either fixes initial data (a transient reference) under the six,
or, if curvature persists without end, excludes the six in favour of a set with S removed.

## Readout (`readout_choice_silent`, from `LawSelection`)

`LawSelection.count_not_record`: under the six no function of the registration state returns
the replay count; the count is refuted as a readout of the record.
`LawSelection.registration_readout`: record-level quantities of the registration are
regauge-invariant and constant from settling on. `LawSelection.spine_readout_invariant`:
record-level quantities of spine orbits are invariant under pairing-preserving regauging. Both
readouts exist for every model of the six and pass the native criteria tested (record level,
gauge invariance, transport by the dynamics); a readout is not system data, so no condition on
systems selects one: the choice is irreducible relative to 𝒢 (not proved for criteria beyond
these). Whether the spine recipient is ℕ or a point is contingent
(`RomegaRecipient.sep_holds_model`, `sep_fails_model`). Laws versus states
(`LawSelection.fam_closed`, `rl_moves_state`): the constraint family {K, aff K, rows,
columns} is fixed by every native relabelling while relabellings move states; the τ replay keeps
rows, columns and the affine hull for every n, σ, λ; closure cuts the law symmetry from `U(5)`
to at most `Stab(K) ∩ U(1)² × U(3)` (computed bound, `LawSelection`).

## Scope

The six select the initial state only up to the items in §3; they do not select a reference,
λ, a start, a size or a readout. Observed laws constrain these data under the six; persistent
curvature or native lasting motion would select the condition set instead.
-/

namespace ToE.InitialState

open ToE.SixConditions ToE.NullAndO ToE.GeneratorExtensions ToE.Development ToE.SpineInterface
open ToE.NativeGauge (Frame hol hol_eq_one_iff curvature_not_removable)
open ToE.NativeComplex (polarJ skew_Tσ Tσ Skew cs IsCS proj)
open ToE.SpineJoin (E tau tau_skew)
open ToE.ParityAndReversibility (replay)
open ToE.BurdenIsStatus (coordPerm)
open Function

/-! ## 0. Vocabulary -/

/-- Lasting motion of the spine replay driven by σ: a state that moves at every step with
strictly decreasing burden. -/
def Lasting {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (lam : ℝ) : Prop :=
  ∃ y : E ι, ∀ k,
    (replay (tau σ) (tau_skew σ) lam)^[k + 1] y ≠ (replay (tau σ) (tau_skew σ) lam)^[k] y ∧
    ‖(replay (tau σ) (tau_skew σ) lam)^[k + 1] y‖ < ‖(replay (tau σ) (tau_skew σ) lam)^[k] y‖

theorem lasting_iff {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) {lam : ℝ}
    (hlam : lam ≠ 0) : Lasting σ lam ↔ ∃ a, σ (σ a) ≠ a :=
  ToE.LastingDynamics.spine_lasting_iff σ hlam

theorem lasting_iff_J {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) {lam : ℝ}
    (hlam : lam ≠ 0) : Lasting σ lam ↔ polarJ (skew_Tσ σ) ≠ 0 :=
  (ToE.NativeComplex.native_complex_iff_lasting σ hlam).symm

theorem coordPerm_one {Ω n : Type} (eΩ : Ω ≃ n) : coordPerm eΩ (1 : Equiv.Perm Ω) = 1 := by
  ext i; simp [coordPerm]

/-! ## 1. Forced by the six -/

/-- **Forced.** Every system satisfying the six (form `P`) has finitely many and at least two
possibilities, and there is one settling replay `N` such that from `N` on:
the registration is constant; the relative permutation between any two registrations is the
identity; every plaquette is flat in every frame; and relative to any post-settling reference
there is no motion below the registration, no lasting motion and no native complex structure.
Given the start at the point (no registered distinction at replay 0), a development step occurs. -/
theorem forced (s : System) (hP : P s) :
    Finite s.Ω ∧ CondO s ∧
    (∃ N, (∀ x l t, N ≤ t → (s.reg x l t ↔ s.reg x l N)) ∧
      (∀ t₁ t₂, N ≤ t₁ → N ≤ t₂ → ∀ (k₁ k₂ : s.Ω → s.Λ) (h₁ : Injective k₁)
        (h₂ : Injective k₂) (hr : Set.range k₁ = Set.range k₂),
        Registers s t₁ k₁ → Registers s t₂ k₂ →
          relPerm k₁ k₂ h₁ h₂ hr = 1 ∧
          ∀ (n : Type) [Fintype n] [DecidableEq n] (eΩ : s.Ω ≃ n) (lam : ℝ),
            (∀ y : E n, replay (tau (coordPerm eΩ (relPerm k₁ k₂ h₁ h₂ hr))) (tau_skew _) lam y
              = y) ∧ ¬ Lasting (coordPerm eΩ (relPerm k₁ k₂ h₁ h₂ hr)) lam ∧
            polarJ (skew_Tσ (coordPerm eΩ (relPerm k₁ k₂ h₁ h₂ hr))) = 0) ∧
      (∀ (n : Type) (k : ℕ → s.Ω ≃ s.Λ), (∀ t, N ≤ t → Registers s t (k t)) →
        ∀ (F : Frame ℕ n s.Ω s.Λ) (i j : ℕ), N ≤ i → N ≤ j → hol k F i j = 1)) ∧
    (¬ RegDistinction s 0 → ∃ t, ¬ RegDistinction s t ∧ RegDistinction s (t + 1)) := by
  refine ⟨finite_of_P s hP, hP.1, ?_, fun h0 => development_step_of_P s h0 hP⟩
  obtain ⟨N, κ, hg, -⟩ := P_imp_Q s hP
  have hreg : ∀ t, N ≤ t → ∀ (k : s.Ω → s.Λ), Registers s t k → k = κ := fun t ht k r =>
    registers_unique r (fun x l => hg t ht x l)
  refine ⟨N, fun x l t ht => by rw [hg t ht, hg N le_rfl], ?_, ?_⟩
  · intro t₁ t₂ ht₁ ht₂ k₁ k₂ h₁ h₂ hr r₁ r₂
    have hone : relPerm k₁ k₂ h₁ h₂ hr = 1 := by
      refine Equiv.ext fun x => h₂ ?_
      rw [relPerm_spec k₁ k₂ h₁ h₂ hr, hreg t₁ ht₁ k₁ r₁, hreg t₂ ht₂ k₂ r₂]; rfl
    refine ⟨hone, fun n _ _ eΩ lam => ?_⟩
    rw [hone, coordPerm_one]
    refine ⟨fun y => ToE.LastingDynamics.identity_static lam y, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      apply (hy 0).1
      simp only [zero_add, iterate_one, iterate_zero, id_eq]
      exact ToE.LastingDynamics.identity_static lam y
    · by_contra h
      obtain ⟨a, ha⟩ := (ToE.NativeComplex.spine_J_ne_zero_iff _).1 h
      exact ha rfl
  · intro n k hk F i j hi hj
    refine (hol_eq_one_iff k F i j).2 ?_
    have e : ∀ t, N ≤ t → ∀ x, k t x = κ x := fun t ht x =>
      congrFun (hreg t ht _ (hk t ht)) x
    ext x; rw [e i hi, e j hj]

/-! ## 2. Necessary for lasting motion, a complex structure, continuous symmetry, curvature -/

/-- Every permutation of at most two points is an involution. -/
theorem involution_of_card_le_two {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (h : Fintype.card ι ≤ 2) (a : ι) : σ (σ a) = a := by
  by_contra hne
  have h1 : σ a ≠ a := fun e => hne (by rw [e, e])
  have h2 : σ (σ a) ≠ σ a := fun e => h1 (σ.injective e)
  have : ({a, σ a, σ (σ a)} : Finset ι).card = 3 :=
    Finset.card_eq_three.2 ⟨a, σ a, σ (σ a), h1.symm, Ne.symm hne, h2.symm, rfl⟩
  have := Finset.card_le_univ ({a, σ a, σ (σ a)} : Finset ι)
  omega

/-- A non-involution needs at least three points. -/
theorem three_le_card {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (h : ∃ a, σ (σ a) ≠ a) : 3 ≤ Fintype.card ι := by
  obtain ⟨a, ha⟩ := h
  by_contra hc
  exact ha (involution_of_card_le_two σ (by omega) a)

section ContSym

open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A continuous symmetry of the coupling acting on the lasting sector**: a continuous
one-parameter group of burden isometries commuting with τσ that moves some state of
`range τσ`. -/
def ContSym (σ : Equiv.Perm ι) : Prop :=
  ∃ U : ℝ → (E ι →ₗ[ℝ] E ι), U 0 = 1 ∧ (∀ a b, U (a + b) = U a * U b) ∧
    (∀ x, Continuous fun a => U a x) ∧ (∀ a, U a * Tσ σ = Tσ σ * U a) ∧
    (∀ a x, ‖U a x‖ = ‖x‖) ∧ ∃ a, ∃ x ∈ LinearMap.range (Tσ σ), U a x ≠ x

section Rot

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {T : F →ₗ[ℝ] F} (hT : Skew T)

include hT

theorem PP : proj hT * proj hT = proj hT := (ToE.NativeComplex.proj_idem hT).eq

theorem PT : proj hT * T = T * proj hT := (ToE.NativeComplex.T_fc hT _).symm

theorem PJ : proj hT * polarJ hT = polarJ hT := by
  rw [polarJ, cs, ← mul_assoc, PT hT, ToE.NativeComplex.T_proj]

theorem JP : polarJ hT * proj hT = polarJ hT := by
  have h : polarJ hT * proj hT = proj hT * polarJ hT :=
    (ToE.NativeComplex.cs_comm hT ToE.NativeComplex.gInv (PT hT)).symm
  rw [h]; exact PJ hT

theorem JJ : polarJ hT * polarJ hT = -proj hT :=
  ToE.NativeComplex.cs_sq hT (ToE.NativeComplex.isCS_gInv hT)

/-- The rotation generated by the native complex structure (identity on `ker T`). -/
noncomputable def rotJ (a : ℝ) : F →ₗ[ℝ] F :=
  1 + (Real.cos a - 1) • proj hT + Real.sin a • polarJ hT

theorem rotJ_mul (a b : ℝ) : rotJ hT (a + b) = rotJ hT a * rotJ hT b := by
  simp only [rotJ, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, PP hT,
    PJ hT, JP hT, JJ hT, smul_neg, Real.cos_add, Real.sin_add]
  module

theorem rotJ_zero : rotJ hT 0 = 1 := by simp [rotJ]

theorem rotJ_comm (a : ℝ) : rotJ hT a * T = T * rotJ hT a := by
  have hJ : polarJ hT * T = T * polarJ hT := ToE.NativeComplex.cs_comm_T hT _
  simp only [rotJ, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, PT hT, hJ]

theorem rotJ_cont (x : F) : Continuous fun a => rotJ hT a x := by
  simp only [rotJ, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
  fun_prop

omit [FiniteDimensional ℝ F] in
theorem ker_orth_range {u : F} (hu : T u = 0) {w : F} (hw : w ∈ LinearMap.range T) :
    ⟪u, w⟫_ℝ = 0 := by
  obtain ⟨z, rfl⟩ := hw
  rw [real_inner_comm, ToE.NativeComplex.skew_adj hT, hu, inner_zero_right, neg_zero]

theorem rotJ_norm (a : ℝ) (x : F) : ‖rotJ hT a x‖ = ‖x‖ := by
  set P := proj hT
  set J := polarJ hT
  set u := x - P x
  set v := P x
  have hv : v ∈ LinearMap.range T := by
    rw [← ToE.NativeComplex.range_proj hT]; exact ⟨x, rfl⟩
  have hu : T u = 0 := by
    have := congrArg (fun G => G x) (ToE.NativeComplex.T_proj hT)
    simp only [Module.End.mul_apply] at this
    show T (x - proj hT x) = 0
    rw [map_sub, this, sub_self]
  have hJx : J x = J v := by
    have := congrArg (fun G => G x) (JP hT); simp only [Module.End.mul_apply] at this
    exact this.symm
  have hJv : J v ∈ LinearMap.range T := ToE.NativeComplex.cs_mem_range hT _ v
  have e1 : rotJ hT a x = u + (Real.cos a • v + Real.sin a • J v) := by
    simp only [rotJ, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, hJx, u, v,
      P, J]
    module
  have e2 : x = u + v := by simp [u, v]
  have huv := ker_orth_range hT hu hv
  have huJ := ker_orth_range hT hu hJv
  have hvJ : ⟪v, J v⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact ToE.NativeComplex.cs_skew hT _ v
  have hJJ : ⟪J v, J v⟫_ℝ = ⟪v, v⟫_ℝ := by
    have hn : ‖J v‖ = ‖v‖ := ToE.NativeComplex.cs_norm hT (ToE.NativeComplex.isCS_gInv hT) hv
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn]
  have key : ⟪rotJ hT a x, rotJ hT a x⟫_ℝ = ⟪x, x⟫_ℝ := by
    rw [e1]
    conv_rhs => rw [e2]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have h1 : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv
    have h2 : ⟪J v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huJ
    have h3 : ⟪J v, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hvJ
    simp only [h1, h2, h3, hJJ, huv, huJ, hvJ]
    have := Real.sin_sq_add_cos_sq a
    linear_combination (⟪v, v⟫_ℝ) * this
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, key]

end Rot

/-- **Continuous symmetry ⇔ native complex structure.** -/
theorem contSym_iff_J (σ : Equiv.Perm ι) : ContSym σ ↔ polarJ (skew_Tσ σ) ≠ 0 := by
  have hT := skew_Tσ σ
  constructor
  · rintro ⟨U, -, -, -, -, -, a, x, hx, hne⟩ h0
    rw [ToE.NativeComplex.polarJ_eq_zero_iff] at h0
    obtain ⟨y, rfl⟩ := hx
    rw [h0, LinearMap.zero_apply, map_zero] at hne
    exact hne rfl
  · intro hJ
    have hT0 : Tσ σ ≠ 0 := fun h => hJ ((ToE.NativeComplex.polarJ_eq_zero_iff _).2 h)
    obtain ⟨y, hy⟩ : ∃ y, Tσ σ y ≠ 0 := by
      by_contra h; push Not at h; exact hT0 (LinearMap.ext h)
    refine ⟨rotJ hT, rotJ_zero hT, rotJ_mul hT, rotJ_cont hT, rotJ_comm hT, rotJ_norm hT,
      Real.pi / 2, Tσ σ y, ⟨y, rfl⟩, ?_⟩
    have hx : Tσ σ y ∈ LinearMap.range (Tσ σ) := ⟨y, rfl⟩
    have hP := ToE.NativeComplex.proj_range hT hx
    simp only [rotJ, Real.cos_pi_div_two, Real.sin_pi_div_two, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, hP, one_smul]
    intro h
    have h1 : polarJ hT (Tσ σ y) = Tσ σ y := by
      have : Tσ σ y + (0 - 1 : ℝ) • Tσ σ y = 0 := by module
      rw [this, zero_add] at h; exact h
    have h2 := ToE.NativeComplex.cs_range hT (ToE.NativeComplex.isCS_gInv hT) hx
    rw [← polarJ, h1, h1] at h2
    apply hy
    have : (2 : ℝ) • Tσ σ y = 0 := by rw [two_smul]; nth_rewrite 1 [h2]; simp
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero

end ContSym

/-! ### Curvature and lasting motion need a change of registration -/

theorem not_lasting_one {ι : Type} [Fintype ι] [DecidableEq ι] (lam : ℝ) :
    ¬ Lasting (1 : Equiv.Perm ι) lam := by
  rintro ⟨y, hy⟩
  apply (hy 0).1
  simp only [zero_add, iterate_one, iterate_zero, id_eq]
  exact ToE.LastingDynamics.identity_static lam y

/-- **Curvature ⇔ the registration changed.** For bijective registrations `k t` of a system, the
plaquette between replays `i` and `j` is curved (in a given, hence every, frame) iff the
registration at `i` differs from the registration at `j`. -/
theorem curvature_iff_change (s : System) (k : ℕ → s.Ω ≃ s.Λ) (hk : ∀ t, Registers s t (k t))
    {n : Type} (F : Frame ℕ n s.Ω s.Λ) (i j : ℕ) :
    hol k F i j ≠ 1 ↔ ¬ ∀ x l, (s.reg x l i ↔ s.reg x l j) := by
  rw [Ne, hol_eq_one_iff]
  refine not_congr ⟨fun h x l => by rw [hk i x l, hk j x l, h], fun H => ?_⟩
  exact Equiv.coe_fn_injective (registers_unique (fun x l => (H x l).symm.trans (hk i x l)) (hk j))

/-- **Lasting motion needs a change of registration**: if the relative permutation between the
registrations at replays `t₁` and `t₂` drives lasting motion, the registration changed between
`t₁` and `t₂`. -/
theorem lasting_needs_change (s : System) (t₁ t₂ : ℕ) (k₁ k₂ : s.Ω → s.Λ) (h₁ : Injective k₁)
    (h₂ : Injective k₂) (hr : Set.range k₁ = Set.range k₂) (r₁ : Registers s t₁ k₁)
    (r₂ : Registers s t₂ k₂) {n : Type} [Fintype n] [DecidableEq n] (eΩ : s.Ω ≃ n) (lam : ℝ)
    (hL : Lasting (coordPerm eΩ (relPerm k₁ k₂ h₁ h₂ hr)) lam) :
    ¬ ∀ x l, (s.reg x l t₁ ↔ s.reg x l t₂) := by
  intro H
  have e : k₁ = k₂ := registers_unique (fun x l => (H x l).symm.trans (r₁ x l)) r₂
  subst e
  rw [relPerm_eq_one, coordPerm_one] at hL
  exact not_lasting_one lam hL

/-- **Necessary.** For any relative permutation σ (of a reference against a settled
registration) and `λ ≠ 0`: lasting motion ⇔ a native complex structure `J ≠ 0` ⇔ σ is not an
involution ⇔ a continuous symmetry of τσ moves the lasting sector; any of these needs at least
three possibilities (every permutation of at most two points is an involution). -/
theorem necessary {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) {lam : ℝ}
    (hlam : lam ≠ 0) :
    (Lasting σ lam ↔ polarJ (skew_Tσ σ) ≠ 0) ∧
    (polarJ (skew_Tσ σ) ≠ 0 ↔ ∃ a, σ (σ a) ≠ a) ∧
    (ContSym σ ↔ polarJ (skew_Tσ σ) ≠ 0) ∧
    ((∃ a, σ (σ a) ≠ a) → 3 ≤ Fintype.card ι) ∧
    (Fintype.card ι ≤ 2 → ∀ a, σ (σ a) = a) :=
  ⟨lasting_iff_J σ hlam, ToE.NativeComplex.spine_J_ne_zero_iff σ, contSym_iff_J σ,
    three_le_card σ, involution_of_card_le_two σ⟩

/-! ### Frequency structure of J: order three (one frequency) against a 3+4 cycle (two) -/

section Freq

open ToE.NativeComplex (fc ind spec gInv)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cs_order3 (σ : Equiv.Perm ι) (h3 : σ ^ 3 = 1) (φ : ℝ → ℝ) :
    cs (skew_Tσ σ) φ = φ (-3) • Tσ σ := by
  have hT := skew_Tσ σ
  calc cs (skew_Tσ σ) φ = (Tσ σ * proj hT) * fc hT φ := by
        rw [ToE.NativeComplex.T_proj]; rfl
    _ = Tσ σ * fc hT (fun μ => ind μ * φ μ) := by
        rw [mul_assoc, proj, ← ToE.NativeComplex.fc_mul]
    _ = Tσ σ * fc hT (fun μ => φ (-3) * ind μ) := by
        rw [ToE.NativeComplex.fc_congr hT (fun μ hμ => ?_)]
        rcases ToE.NativeComplex.spec_order3 σ h3 hμ with rfl | rfl <;> simp [ind, mul_comm]
    _ = φ (-3) • Tσ σ := by
        rw [ToE.NativeComplex.fc_smul, ← proj, mul_smul_comm, ToE.NativeComplex.T_proj]

theorem gInv_three : gInv (-3) = (Real.sqrt 3)⁻¹ := by simp [gInv]

/-- **Order three: J is the only complex structure built from τσ, up to sign.** -/
theorem order3_unique (σ : Equiv.Perm ι) (h3 : σ ^ 3 = 1) (φ : ℝ → ℝ)
    (hφ : IsCS (skew_Tσ σ) φ) :
    cs (skew_Tσ σ) φ = polarJ (skew_Tσ σ) ∨ cs (skew_Tσ σ) φ = -polarJ (skew_Tσ σ) := by
  have hT := skew_Tσ σ
  have hJ : polarJ hT = (Real.sqrt 3)⁻¹ • Tσ σ := by
    rw [polarJ, cs_order3 σ h3, gInv_three]
  rw [hJ, cs_order3 σ h3]
  by_cases h : (-3 : ℝ) ∈ spec hT
  · have e := hφ _ h (by norm_num)
    have e2 : φ (-3) ^ 2 = ((Real.sqrt 3)⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with e3 | e3
    · left; rw [e3]
    · right; rw [e3, neg_smul]
  · have h0 : proj hT = 0 := by
      rw [proj, ← ToE.NativeComplex.fc_zero hT]
      refine ToE.NativeComplex.fc_congr hT fun μ hμ => ?_
      rcases ToE.NativeComplex.spec_order3 σ h3 hμ with rfl | rfl
      · simp [ind]
      · exact absurd hμ h
    have hT0 : Tσ σ = 0 := by rw [← ToE.NativeComplex.T_proj hT, h0, mul_zero]
    left; rw [hT0, smul_zero, smul_zero]

end Freq

/-- A three-cycle on {0,1,2} and a four-cycle on {3,4,5,6}. -/
def σ7 : Equiv.Perm (Fin 7) := ⟨![1, 2, 0, 4, 5, 6, 3], ![2, 0, 1, 6, 3, 4, 5], by decide, by decide⟩

/-- The coupling on integer arrays. -/
def Tz7 (v : Fin 7 × Fin 7 → ℤ) : Fin 7 × Fin 7 → ℤ :=
  fun p => v (σ7.symm p.1, σ7.symm p.2) - v (σ7 p.1, σ7 p.2)

/-- Test arrays on the three-block and on the four-block. -/
def w3 : Fin 7 × Fin 7 → ℤ := fun p => if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0
def w4 : Fin 7 × Fin 7 → ℤ := fun p => if p = (3, 3) then 1 else if p = (5, 5) then -1 else 0

theorem w3_TT : ∀ p, Tz7 (Tz7 w3) p = -3 * w3 p := by decide +kernel
theorem w4_TT : ∀ p, Tz7 (Tz7 w4) p = -4 * w4 p := by decide +kernel

noncomputable def castE7 (v : Fin 7 × Fin 7 → ℤ) : E (Fin 7) := WithLp.toLp 2 fun p => (v p : ℝ)

theorem T_castE7 (v : Fin 7 × Fin 7 → ℤ) : Tσ σ7 (castE7 v) = castE7 (Tz7 v) := by
  ext ⟨a, b⟩
  simp [ToE.NativeComplex.Tσ_apply, castE7, Tz7]

theorem eig7 (v : Fin 7 × Fin 7 → ℤ) (c : ℤ) (hv : ∀ p, Tz7 (Tz7 v) p = c * v p) :
    (Tσ σ7 * Tσ σ7) (castE7 v) = (c : ℝ) • castE7 v := by
  rw [Module.End.mul_apply, T_castE7, T_castE7]
  ext p
  simp [castE7, hv p]

theorem castE7_ne (v : Fin 7 × Fin 7 → ℤ) (p : Fin 7 × Fin 7) (hp : v p ≠ 0) : castE7 v ≠ 0 :=
  fun h => by
    have := congrArg (fun z : E (Fin 7) => z p) h
    simp [castE7] at this
    exact hp this

/-- **Two frequencies for the 3+4 cycle**: `-3` and `-4` are both in the spectrum of `(τσ)²`, so
there is a complex structure built from τσ that is neither `J` nor `-J`. -/
theorem σ7_two_frequencies :
    (-3 : ℝ) ∈ ToE.NativeComplex.spec (skew_Tσ σ7) ∧ (-4 : ℝ) ∈ ToE.NativeComplex.spec (skew_Tσ σ7) ∧
    ∃ φ : ℝ → ℝ, IsCS (skew_Tσ σ7) φ ∧ cs (skew_Tσ σ7) φ ≠ polarJ (skew_Tσ σ7) ∧
      cs (skew_Tσ σ7) φ ≠ -polarJ (skew_Tσ σ7) := by
  have h3 : (-3 : ℝ) ∈ ToE.NativeComplex.spec (skew_Tσ σ7) :=
    ToE.NativeComplex.mem_spec _ (castE7_ne w3 (0, 0) (by decide))
      (by have := eig7 w3 (-3) w3_TT; push_cast at this; exact this)
  have h4 : (-4 : ℝ) ∈ ToE.NativeComplex.spec (skew_Tσ σ7) :=
    ToE.NativeComplex.mem_spec _ (castE7_ne w4 (3, 3) (by decide))
      (by have := eig7 w4 (-4) w4_TT; push_cast at this; exact this)
  exact ⟨h3, h4, ToE.NativeComplex.two_frequencies _ h3 h4 (by norm_num) (by norm_num)
    (by norm_num)⟩

/-! ## 3. Free: initial data, each shown contingent by models of the six -/

open ToE.ConditionNeighbourhood (refSys refSys_range six_reference_any rot Sat minusS
  rot_native rot_static_iff minusS_static_iff)
open ToE.LawSelection (R)

theorem finRotate3_cube : (finRotate 3) ^ 3 = 1 := by decide

theorem finrank_finRotate3 : Module.finrank ℝ (LinearMap.range (Tσ (finRotate 3))) = 6 := by
  have h := ToE.NativeComplex.finrank_range_order3 (finRotate 3) finRotate3_cube
  have h0 : ToE.NativeComplex.fixCount (finRotate 3) = 0 := by decide
  rw [h0] at h
  simp at h
  omega

/-- The reference realisation: under the six every permutation is a relative permutation
(settled registration against the replay-0 reference). -/
theorem reference_any {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    P (refSys π⁻¹) ∧ Registers (refSys π⁻¹) 0 ⇑π⁻¹ ∧ Registers (refSys π⁻¹) 1 id ∧
      relPerm id ⇑π⁻¹ injective_id (π⁻¹).injective (refSys_range π⁻¹) = π := by
  obtain ⟨h1, h2, h3, h4⟩ := six_reference_any π⁻¹ hn
  exact ⟨h1, h2, h3, by rw [h4, inv_inv]⟩

/-- **Free.** For `λ ≠ 0`:
(1) every permutation π of `n ≥ 2` points is the relative permutation of a model of the six;
(2) for `n ≥ 3` lasting motion (equivalently `J ≠ 0`) holds for some references and fails for
others; on two points it always fails;
(3) the frequency structure of `J` is reference data: for the three-cycle every complex
structure built from τσ is `±J`, for the 3+4 cycle there is one that is neither;
(4) the dimension of the lasting sector is reference data (`ℂ³` for the three-cycle on three
points, `ℂ⁵` for `σ4` on four);
(5) the start at the point: a model of the six that starts with nothing registered, and one that
never develops;
(6) the spine start: in `cycleSys` with its replay-0 reference some start is off `ker τσ` and
the start `0` is on it;
(7) the carrier size `|Ω| = n` is free for every `n ≥ 2`;
(8) mode independence is realised for `|Ω| = 2` and refuted for `|Ω| = 3`;
(9) the replay parameter: at `n = 4` with σ4 the cone K is a law of the τ replay iff `|λ| ≥ 1`,
realised for `λ = 1` and broken for `λ = 1/2`; λ is not system data, so the six do not fix it. -/
theorem free (lam : ℝ) (hlam : lam ≠ 0) :
    (∀ n : ℕ, 2 ≤ n → ∀ π : Equiv.Perm (Fin n),
      P (refSys π⁻¹) ∧ Registers (refSys π⁻¹) 0 ⇑π⁻¹ ∧ Registers (refSys π⁻¹) 1 id ∧
      relPerm id ⇑π⁻¹ injective_id (π⁻¹).injective (refSys_range π⁻¹) = π) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ π₁ π₂ : Equiv.Perm (Fin n), Lasting π₁ lam ∧ ¬ Lasting π₂ lam) ∧
    (∀ π : Equiv.Perm (Fin 2), ¬ Lasting π lam) ∧
    ((∀ φ : ℝ → ℝ, IsCS (skew_Tσ (finRotate 3)) φ →
        cs (skew_Tσ (finRotate 3)) φ = polarJ (skew_Tσ (finRotate 3)) ∨
        cs (skew_Tσ (finRotate 3)) φ = -polarJ (skew_Tσ (finRotate 3))) ∧
      ∃ φ : ℝ → ℝ, IsCS (skew_Tσ σ7) φ ∧ cs (skew_Tσ σ7) φ ≠ polarJ (skew_Tσ σ7) ∧
        cs (skew_Tσ σ7) φ ≠ -polarJ (skew_Tσ σ7)) ∧
    (Module.finrank ℝ (LinearMap.range (Tσ (finRotate 3))) = 6 ∧
      Module.finrank ℝ (LinearMap.range (Tσ ToE.NativeComplex.σ4)) = 10) ∧
    ((P bloom ∧ ¬ RegDistinction bloom 0 ∧ RegDistinction bloom 1) ∧
      ∃ s : System, P s ∧ ∀ t, ¬ (¬ RegDistinction s t ∧ RegDistinction s (t + 1))) ∧
    (P cycleSys ∧
      (∃ y : E (Fin 3), tau (coordPerm (Equiv.refl _) ToE.RomegaRecipient.cycleRel) y ≠ 0) ∧
      tau (coordPerm (Equiv.refl _) ToE.RomegaRecipient.cycleRel) 0 = 0) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ s : System, s.Ω = Fin n ∧ P s) ∧
    ((P (canon 2) ∧ ToE.CarrierContingency.RealisesIndependent (canon 2) 2) ∧
      (P (canon 3) ∧ ∀ k, ¬ ToE.CarrierContingency.RealisesIndependent (canon 3) k)) ∧
    ((∀ l : ℝ, l ≠ 0 → ((∀ x ∈ ToE.SpineJoin.K (Fin 4), R ToE.NativeComplex.σ4 l x ∈
        ToE.SpineJoin.K (Fin 4)) ↔ 1 ≤ |l|)) ∧
      (∀ x ∈ ToE.SpineJoin.K (Fin 4), R ToE.NativeComplex.σ4 1 x ∈ ToE.SpineJoin.K (Fin 4)) ∧
      ¬ (∀ x ∈ ToE.SpineJoin.K (Fin 4), R ToE.NativeComplex.σ4 (1 / 2) x ∈
        ToE.SpineJoin.K (Fin 4))) := by
  have hind := ToE.CarrierContingency.independence_contingent
  refine ⟨fun n hn π => reference_any hn π, fun n hn => ?_, fun π => ?_, ⟨fun φ hφ =>
    order3_unique _ finRotate3_cube φ hφ, σ7_two_frequencies.2.2⟩,
    ⟨finrank_finRotate3, ToE.NativeComplex.finrank_range4⟩,
    ⟨bloom_development, start_not_entailed⟩, ⟨P_cycleSys, ?_, map_zero _⟩,
    fun n hn => ?_, ⟨⟨hind.1.1, hind.1.2.2⟩, ⟨hind.2.1, hind.2.2.2⟩⟩,
    ⟨fun l hl => ToE.LawSelection.replay_K_iff hl, (ToE.LawSelection.replay_K_iff one_ne_zero).2
      (by simp), fun h => ?_⟩⟩
  · obtain ⟨π₁, h₁⟩ := exists_non_involution (n := Fin n) (by simpa using hn)
    exact ⟨π₁, 1, (lasting_iff π₁ hlam).2 h₁, not_lasting_one lam⟩
  · rw [lasting_iff π hlam]
    rintro ⟨a, ha⟩
    exact ha (involution_of_card_le_two π (by simp) a)
  · have hmove := (ToE.SpineInterface.coordPerm_moves_iff (Equiv.refl (Fin 3)) _).2
      ToE.RomegaRecipient.cycleRel_moves
    exact ToE.LastingDynamics.exists_tau_ne_zero _
      ((ToE.LastingDynamics.tau_ne_zero_iff _).2 hmove)
  · obtain ⟨s, h1, -, h2, -⟩ := carrier_size_not_forced n hn
    exact ⟨s, h1, h2⟩
  · have := (ToE.LawSelection.replay_K_iff (lam := 1 / 2) (by norm_num)).1 h
    rw [abs_of_pos (by norm_num)] at this
    norm_num at this

/-! ## 4. Selection: the dynamics does not single out the six -/

/-- **Selection.**
(1) Every permutation π of `n ≥ 2` points is the native step of `rot π`, a model of the six
without S (no reference data), and is also a reference relative permutation of a model of the
six (`refSys π⁻¹`): the same σ, hence the same τσ dynamics, arises both ways; `rot π` satisfies
the six iff π = 1;
(2) inside the six without S, the models of the six are exactly the eventually static ones;
(3) under the six, lasting motion needs a reference from before the settling replay;
(4) `rot π` with π ≠ 1 is curved between every two successive replays, in every frame, while
every model of the six is flat from its settling replay on. -/
theorem selection :
    (∀ n : ℕ, 2 ≤ n → ∀ π : Equiv.Perm (Fin n),
      Sat minusS (rot π) ∧ (∀ t, Registers (rot π) t ⇑(π ^ t)) ∧
      (∀ t, relPerm ⇑(π ^ (t + 1)) ⇑(π ^ t) (π ^ (t + 1)).injective (π ^ t).injective
        (ToE.ConditionNeighbourhood.range_pow π _ _) = π) ∧
      (P (rot π) ↔ π = 1) ∧
      (P (refSys π⁻¹) ∧ relPerm id ⇑π⁻¹ injective_id (π⁻¹).injective (refSys_range π⁻¹) = π)) ∧
    (∀ s : System, Sat minusS s → (EventuallyStatic s ↔ P s)) ∧
    (∀ s : System, P s → ∃ N, ∀ t₁ t₂ (k₁ k₂ : s.Ω → s.Λ) (h₁ : Injective k₁)
      (h₂ : Injective k₂) (hr : Set.range k₁ = Set.range k₂),
      Registers s t₁ k₁ → Registers s t₂ k₂ → ∀ (n : Type) [Fintype n] [DecidableEq n]
        (eΩ : s.Ω ≃ n) (lam : ℝ), Lasting (coordPerm eΩ (relPerm k₁ k₂ h₁ h₂ hr)) lam →
          t₁ < N ∨ t₂ < N) ∧
    (∀ (n : ℕ) (π : Equiv.Perm (Fin n)), π ≠ 1 → ∀ (m : Type) (F : Frame ℕ m (Fin n) (Fin n))
      (t : ℕ), hol (fun t => π ^ t) F t (t + 1) ≠ 1) ∧
    (∀ s : System, P s → ∃ N, ∀ (m : Type) (k : ℕ → s.Ω ≃ s.Λ),
      (∀ t, N ≤ t → Registers s t (k t)) →
        ∀ (F : Frame ℕ m s.Ω s.Λ) (i j : ℕ), N ≤ i → N ≤ j → hol k F i j = 1) := by
  refine ⟨fun n hn π => ?_, fun s hs => minusS_static_iff hs, fun s hP => ?_, ?_,
    fun s hP => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := rot_native π hn
    obtain ⟨r1, -, -, r4⟩ := reference_any hn π
    refine ⟨h1, h2, h3, ⟨fun hP => h4.1 (P_eventually_static _ hP), fun h => ?_⟩, r1, r4⟩
    exact (minusS_static_iff h1).1 (h4.2 h)
  · obtain ⟨N, -, hrel, -⟩ := (forced s hP).2.2.1
    refine ⟨N, fun t₁ t₂ k₁ k₂ h₁ h₂ hr r₁ r₂ n _ _ eΩ lam hL => ?_⟩
    by_contra hc
    push Not at hc
    exact ((hrel t₁ t₂ hc.1 hc.2 k₁ k₂ h₁ h₂ hr r₁ r₂).2 n eΩ lam).2.1 hL
  · intro n π hπ m F t
    refine curvature_not_removable (fun t => π ^ t) t (t + 1) ?_ F
    show π ^ t ≠ π ^ (t + 1)
    intro h
    rw [pow_succ] at h
    exact hπ (mul_eq_left.1 h.symm)
  · obtain ⟨N, -, -, hflat⟩ := (forced s hP).2.2.1
    exact ⟨N, hflat⟩

/-! ## 5. The readout -/

/-- **The readout choice is silent in the generator space.** For every condition `G` on systems
and every model `s` of the six and `G`: (1) the registration readout exists (the registration
state) and every record-level quantity of it is regauge-invariant and constant from the settling
replay on (`LawSelection.registration_readout`); (2) the spine-orbit readout exists (the settled
registration is a reference of itself) and every record-level quantity of a spine orbit is
invariant under pairing-preserving regauging (`LawSelection.spine_readout_invariant`, which
mentions no system); (3) the count is not a readout of the record
(`LawSelection.count_not_record`). A readout is not system data: `G` takes a system only, so
whether `G s` holds cannot depend on the readout chosen. The choice of readout is therefore
irreducible relative to 𝒢, and the count is refuted. -/
theorem readout_choice_silent (G : System → Prop) (s : System) (hP : P s) (_ : G s) :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (Q : (n × n → ℝ) → ℝ)
      (hQ : ToE.BurdenIsStatus.RecordLevel Q),
      type_of% (ToE.LawSelection.registration_readout (n := n) s hP Q hQ)) ∧
    (∃ (N : ℕ) (κ : s.Ω → s.Λ), Injective κ ∧ ∀ t, N ≤ t → Registers s t κ) ∧
    (∀ (n : Type) [Fintype n] [DecidableEq n] (Q : (n × n → ℝ) → ℝ)
      (hQ : ToE.BurdenCoverage.IsoInvariant Q) (σ π : Equiv.Perm n) (lam : ℝ) (y : E n) (k : ℕ),
      type_of% (ToE.LawSelection.spine_readout_invariant Q hQ σ π lam y k)) ∧
    ¬ ∃ f : Set (s.Ω × s.Λ) → ℕ, ∀ t, f (ToE.ReplayFixed.state s t) = t := by
  obtain ⟨N, κ, hg, hinj, -⟩ := P_imp_Q s hP
  exact ⟨fun n _ _ Q hQ => ToE.LawSelection.registration_readout s hP Q hQ,
    ⟨N, κ, hinj, fun t ht x l => hg t ht x l⟩,
    fun n _ _ Q hQ σ π lam y k => ToE.LawSelection.spine_readout_invariant Q hQ σ π lam y k,
    ToE.LawSelection.count_not_record s hP⟩

/-! ## 6. The initial-state statement -/

/-- **The initial state, as proved.** One conjunction of `forced`, `necessary`, `free`,
`selection` and `readout_choice_silent`. -/
theorem initial_state_statement :
    type_of% @forced ∧ type_of% @necessary ∧ type_of% @free ∧ type_of% @selection ∧
      type_of% @readout_choice_silent :=
  ⟨@forced, @necessary, @free, @selection, @readout_choice_silent⟩

end ToE.InitialState
