import Mathlib
import OmegaLaw
import ConditionNeighbourhood

/-!
# Closing the chain: the SU(3) dichotomy, and neighbourhood results for every condition set

## Part 1. The SU(3) dichotomy (`n = 4`, σ the three-cycle with one fixed point)

The setting is that of `LawSelection` and `OmegaLaw`: the spine space `E (Fin 4)`, the record set
`K`, the τ replay `R σ4 λ = (1 + λ τσ)⁻¹`, the full step `ω = omegaSet σ4 c λ` and unitaries
acting by `act J4 e4 W`.

* `RecordDynamics f`: the map `f` sends K into K. A record dynamics keeps records as records.
* `su3_record_dichotomy`: for every λ > 0 exactly one of two things holds.
  (a) |λ| < 1 and the τ replay is not a record dynamics; or
  (b) |λ| ≥ 1, the τ replay is a record dynamics, the full step (no forcing) equals the replay
  on K, and the law group is exactly `U(1)² × ℤ₃`.
  The law-group clause does not depend on λ: it holds in branch (a) as well (`lawSym_iff_form`
  has no λ). It is placed in (b) only because that is how the dichotomy was asked for.
* `su3_incompatible_records`: a unitary that is the identity on the two constraint lines and
  some `V` on `ℂ³` (the `U(3)` block) is a record dynamics iff `V = ω^j · 1₃`, a cube root of
  unity times the identity. In particular `SU(3)` meets the record-keeping maps only in its
  centre `ℤ₃`.
* `su3_not_record_symmetry`: no set of unitaries that all keep records contains a non-central
  element of the `U(3)` block. The full step's symmetries, for every λ and every forcing, keep
  records, so their `U(3)`-block part is central. The τ replay at |λ| ≥ 1 is a record dynamics,
  yet it commutes with every unitary, including `W0` (block `diag(-1,-1,1)` in `SU(3)`), which
  does not keep records. So commuting with a record dynamics does not make a map record-keeping:
  the obstruction to `SU(3)` is K itself, not the dynamics (a negative result, kept).

## Part 2. Neighbourhood results that hold for every condition set

`G : System → Prop` is an arbitrary condition. None of the proofs uses isomorphism invariance,
so every statement below holds for arbitrary `G`, which includes every isomorphism-invariant
condition (`GeneratorExtensions.IsoInvariant`) and in particular the nine bounded variants of
`ConditionNeighbourhood`. `chain_closure_any_condition` collects them for an isomorphism-invariant
`G`.

* `any_superset_leaves_sigma_free`: if every model of the six satisfies `G`, then for every
  `n ≥ 2` and every permutation π of `Fin n` some model of `G` has reference relative
  permutation π. So no weakening or replacement of the conditions that keeps the six-models can
  fix σ.
* `stasis_forced`, `stasis_forced_iff`: if `G` implies eventual C and F, then the models of `G`
  are all eventually static iff they all satisfy eventual S; if `G` also implies eventual S,
  every model of `G` has an eventually constant registration.
* `native_motion_needs_not_S`: native lasting motion after settling (at arbitrarily late
  replays, two registrations whose relative permutation is not an involution) is impossible in
  any system with eventual S, C and F, hence in every model of any `G` implying them. Conversely
  `rot π` with π not an involution has it, and any `G` satisfied by such a `rot π` does not imply
  eventual S. Native lasting motion requires giving up S.
* `complex_from_sigma_only`: for every `G`, every model and every reference permutation σ
  between two of its registrations, the native complex structure `J` of σ is nonzero iff σ is not
  an involution, iff the replay has lasting motion. `G` plays no role: `J` depends only on σ.
* `complex_any_superset`: combining the two, every `G` containing the six-models has, for every
  non-involutive π, a model whose reference carries a nonzero `J`.

No premise is adopted: the three-cycle and `n = 4` are the hypotheses of Part 1, stated as such.
-/

noncomputable section

namespace ToE.ChainClosure

open ToE.SpineJoin (E K tau tau_skew)
open ToE.LawSelection (R LawSym replay_K_iff act_comm_R)
open ToE.NativeComplex (σ4 act J4 e4 ω3 polarJ skew_Tσ)
open ToE.SixConditions ToE.Development ToE.SpineInterface ToE.ConditionNeighbourhood
open ToE.GeneratorExtensions (IsoInvariant)
open ToE.ParityAndReversibility (replay)
open Function

/-! ## Part 1. The SU(3) dichotomy -/

/-- A record dynamics: the map sends every record (point of K) to a record. -/
def RecordDynamics {n : Type} [Fintype n] [DecidableEq n] (f : E n → E n) : Prop :=
  ∀ x ∈ K n, f x ∈ K n

/-- The law-group form `U(1)² × ℤ₃`: `diag(a, b) ⊕ ω^j · 1₃` (the right side of
`OmegaLaw.lawSym_iff_form`). -/
def LawForm (W : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  (∀ l, l ≠ 0 → W 0 l = 0 ∧ W l 0 = 0) ∧ (∀ l, l ≠ 1 → W 1 l = 0 ∧ W l 1 = 0) ∧
    ∃ j : Fin 3, ∀ k l, k ≠ 0 → k ≠ 1 → l ≠ 0 → l ≠ 1 →
      W k l = if k = l then ω3 ^ (j : ℕ) else 0

/-- `W` lies in the `U(3)` block: it is the identity on the two constraint lines `0, 1`. -/
def U3Block (W : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  ∀ k l, (k = 0 ∨ k = 1 ∨ l = 0 ∨ l = 1) → W k l = if k = l then 1 else 0

/-- The `ℂ³` block of `W` is a cube root of unity times the identity. -/
def CentralBlock (W : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  ∃ j : Fin 3, ∀ k l, k ≠ 0 → k ≠ 1 → l ≠ 0 → l ≠ 1 → W k l = if k = l then ω3 ^ (j : ℕ) else 0

/-- **The SU(3) dichotomy.** For every λ > 0 exactly one of:
(a) `|λ| < 1` and the τ replay `R` is not a record dynamics;
(b) `|λ| ≥ 1`, `R` is a record dynamics, the full step without forcing is single-valued and equal
to `R` at every point of K, and the law group is exactly `U(1)² × ℤ₃`.
(The law-group clause holds for every λ; see the module docstring.) -/
theorem su3_record_dichotomy {lam : ℝ} (hl : 0 < lam) :
    Xor (|lam| < 1 ∧ ¬ RecordDynamics (R σ4 lam))
      (1 ≤ |lam| ∧ RecordDynamics (R σ4 lam) ∧
        (∀ z ∈ K (Fin 4), ToE.OmegaLaw.omegaSet σ4 0 lam z = {R σ4 lam z}) ∧
        ∀ W ∈ Matrix.unitaryGroup (Fin 5) ℂ, LawSym W ↔ LawForm W) := by
  have hK := replay_K_iff hl.ne'
  have habs : |lam| = lam := abs_of_pos hl
  rcases lt_or_ge |lam| 1 with h | h
  · refine Or.inl ⟨⟨h, fun hR => absurd (hK.1 hR) (not_le.2 h)⟩, fun hb => ?_⟩
    exact absurd hb.1 (not_le.2 h)
  · refine Or.inr ⟨⟨h, hK.2 h, fun z hz => ?_, fun W hW => ToE.OmegaLaw.lawSym_iff_form hW⟩,
      fun ha => absurd h (not_le.2 ha.1)⟩
    have h1 : 1 ≤ lam := habs ▸ h
    have hmem : R σ4 lam z ∈ ToE.OmegaLaw.omegaSet σ4 0 lam z :=
      ((ToE.OmegaLaw.kappa_trivial_iff hl).2 h1) z hz
    ext x
    exact ⟨fun hx => ToE.OmegaLaw.omega_eq_R_on_K h1 hz hx, fun hx => hx ▸ hmem⟩

/-- **Records versus the `U(3)` block.** A unitary in the `U(3)` block is a record dynamics iff
its `ℂ³` block is a cube root of unity times the identity. -/
theorem su3_incompatible_records {W : Matrix (Fin 5) (Fin 5) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) (hB : U3Block W) :
    RecordDynamics (act J4 e4 W) ↔ CentralBlock W := by
  unfold RecordDynamics
  rw [ToE.OmegaLaw.stab_iff_into hW, ToE.OmegaLaw.stab_iff hW, ← ToE.OmegaLaw.comm_iff hW 0]
  exact ToE.OmegaLaw.su3_block hW 0 hB

/-- **No non-central `U(3)` element among record-keeping symmetries.**
(1) If every element of a set Γ of unitaries is a record dynamics, every `U(3)`-block element of Γ
is central; so a set containing a non-central `U(3)`-block unitary (for example the `SU(3)`
element `W0`) does not consist of record-keeping maps.
(2) For every λ and every forcing `c`, a `U(3)`-block symmetry of the full step ω is central.
(3) For `|λ| ≥ 1` the τ replay is a record dynamics and commutes with `W0` (indeed with all of
`U(5)`), but `W0`, whose block lies in `SU(3)`, is not a record dynamics. Commuting with a record
dynamics therefore does not confer record-keeping. -/
theorem su3_not_record_symmetry :
    (∀ Γ : Set (Matrix (Fin 5) (Fin 5) ℂ), Γ ⊆ Matrix.unitaryGroup (Fin 5) ℂ →
      (∀ W ∈ Γ, RecordDynamics (act J4 e4 W)) → ∀ W ∈ Γ, U3Block W → CentralBlock W) ∧
    (∀ (c : E (Fin 4)) (lam : ℝ) (W : Matrix (Fin 5) (Fin 5) ℂ),
      W ∈ Matrix.unitaryGroup (Fin 5) ℂ → U3Block W →
      ToE.OmegaLaw.Comm (ToE.OmegaLaw.omegaSet σ4 c lam) (act J4 e4 W) → CentralBlock W) ∧
    (∀ lam : ℝ, 1 ≤ |lam| →
      RecordDynamics (R σ4 lam) ∧
      (∀ x, act J4 e4 ToE.OmegaLaw.W0 (R σ4 lam x) = R σ4 lam (act J4 e4 ToE.OmegaLaw.W0 x)) ∧
      ¬ RecordDynamics (act J4 e4 ToE.OmegaLaw.W0) ∧
      (Matrix.of fun i j : Fin 3 =>
        ToE.OmegaLaw.W0 (i.natAdd 2) (j.natAdd 2)).det = 1) := by
  refine ⟨fun Γ hΓ hrec W hW hB => (su3_incompatible_records (hΓ hW) hB).1 (hrec W hW),
    fun c lam W hW hB hc => (su3_incompatible_records hW hB).1
      (ToE.OmegaLaw.comm_imp_K σ4 c lam hc), fun lam hl => ?_⟩
  have hne : lam ≠ 0 := by rintro rfl; norm_num at hl
  exact ⟨(replay_K_iff hne).2 hl, fun x => act_comm_R ToE.OmegaLaw.W0_unitary lam x,
    (ToE.OmegaLaw.W0_not_comm 0 lam).1, ToE.OmegaLaw.W0_SU3.1⟩

/-! ## Part 2. Neighbourhood results for every condition set -/

/-- `s` has reference relative permutation π: two registrations of `s` whose relative
permutation is π. -/
def HasReference (s : System) (π : Equiv.Perm s.Ω) : Prop :=
  ∃ (t₁ t₂ : ℕ) (k₁ k₂ : s.Ω → s.Λ) (h₁ : Injective k₁) (h₂ : Injective k₂)
    (hr : Set.range k₁ = Set.range k₂),
    Registers s t₁ k₁ ∧ Registers s t₂ k₂ ∧ relPerm k₁ k₂ h₁ h₂ hr = π

/-- **No condition set containing the six-models fixes σ.** If every model of the six satisfies
`G`, then for every `n ≥ 2` and every permutation π of `Fin n`, the model `refSys π⁻¹` of `G` has
reference relative permutation π. -/
theorem any_superset_leaves_sigma_free (G : System → Prop) (hG : ∀ s, Sat six s → G s)
    {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    G (refSys π⁻¹) ∧ HasReference (refSys π⁻¹) π := by
  obtain ⟨h6, r0, r1, hrel⟩ := six_reference_any π⁻¹ hn
  exact ⟨hG _ h6, 1, 0, id, ⇑π⁻¹, injective_id, π⁻¹.injective, refSys_range π⁻¹, r1, r0,
    by rw [hrel, inv_inv]⟩

/-- **Stasis is forced by eventual S, C, F, for every `G`.** -/
theorem stasis_forced (G : System → Prop)
    (hG : ∀ s, G s → Eventually (SAt s) ∧ Eventually (CAt s) ∧ Eventually (FAt s))
    {s : System} (hs : G s) : EventuallyStatic s := by
  obtain ⟨hS, hC, hF⟩ := hG s hs
  exact static_of_SCF hS hC hF

/-- **Under eventual C and F, stasis is exactly S** (every `G`): per system, and for the whole
model class of `G`. -/
theorem stasis_forced_iff (G : System → Prop)
    (hG : ∀ s, G s → Eventually (CAt s) ∧ Eventually (FAt s)) :
    (∀ s, G s → (EventuallyStatic s ↔ Eventually (SAt s))) ∧
      ((∀ s, G s → EventuallyStatic s) ↔ ∀ s, G s → Eventually (SAt s)) := by
  have h1 : ∀ s, G s → (EventuallyStatic s ↔ Eventually (SAt s)) := fun s hs =>
    ⟨ev_S_of_static, fun hS => static_of_SCF hS (hG s hs).1 (hG s hs).2⟩
  exact ⟨h1, ⟨fun h s hs => (h1 s hs).1 (h s hs), fun h s hs => (h1 s hs).2 (h s hs)⟩⟩

/-- Native lasting motion after settling: at arbitrarily late replays there are two
registrations whose relative permutation is not an involution (so, by
`LastingDynamics.spine_lasting_iff`, it drives lasting spine motion). -/
def NativeLastingMotion (s : System) : Prop :=
  ∀ N, ∃ (t₁ t₂ : ℕ) (k₁ k₂ : s.Ω → s.Λ) (h₁ : Injective k₁) (h₂ : Injective k₂)
    (hr : Set.range k₁ = Set.range k₂), N ≤ t₁ ∧ N ≤ t₂ ∧ Registers s t₁ k₁ ∧
      Registers s t₂ k₂ ∧ ∃ a, relPerm k₁ k₂ h₁ h₂ hr (relPerm k₁ k₂ h₁ h₂ hr a) ≠ a

theorem rot_ev_S_iff {n : ℕ} (π : Equiv.Perm (Fin n)) : Eventually (SAt (rot π)) ↔ π = 1 := by
  constructor
  · rintro ⟨N, hN⟩
    refine Equiv.ext fun x => (π ^ N).injective ?_
    have h : (π ^ N) x = (π ^ (N + 1)) x := hN N le_rfl x ((π ^ N) x) rfl
    rw [Equiv.Perm.one_apply, h, pow_succ, Equiv.Perm.mul_apply]
  · rintro rfl
    exact ⟨0, fun t _ x l h => by
      show l = ((1 : Equiv.Perm (Fin n)) ^ (t + 1)) x
      have h' : l = ((1 : Equiv.Perm (Fin n)) ^ t) x := h
      simpa using h'⟩

theorem rot_native_lasting {n : ℕ} (π : Equiv.Perm (Fin n)) (hπ : ∃ a, π (π a) ≠ a) :
    NativeLastingMotion (rot π) := fun N =>
  ⟨N + 1, N, _, _, (π ^ (N + 1)).injective, (π ^ N).injective, range_pow π _ _, by omega, le_rfl,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, by rw [relPerm_pow_succ]; exact hπ⟩

/-- **Native lasting motion requires giving up S.**
(1) A system with eventual S, C and F has no native lasting motion after settling; hence no model
of any `G` implying eventual S, C and F has it.
(2) For π not an involution, `rot π` has native lasting motion, and any `G` satisfied by `rot π`
does not imply eventual S. -/
theorem native_motion_needs_not_S :
    (∀ s : System, Eventually (SAt s) → Eventually (CAt s) → Eventually (FAt s) →
      ¬ NativeLastingMotion s) ∧
    (∀ G : System → Prop,
      (∀ s, G s → Eventually (SAt s) ∧ Eventually (CAt s) ∧ Eventually (FAt s)) →
      ∀ s, G s → ¬ NativeLastingMotion s) ∧
    (∀ {n : ℕ} (π : Equiv.Perm (Fin n)), (∃ a, π (π a) ≠ a) →
      NativeLastingMotion (rot π) ∧
      ∀ G : System → Prop, G (rot π) → ¬ ∀ s, G s → Eventually (SAt s)) := by
  have h1 : ∀ s : System, Eventually (SAt s) → Eventually (CAt s) → Eventually (FAt s) →
      ¬ NativeLastingMotion s := by
    intro s hS hC hF hM
    obtain ⟨N, hN⟩ := relPerm_one_of_static (static_of_SCF hS hC hF)
    obtain ⟨t₁, t₂, k₁, k₂, h₁, h₂, hr, ht₁, ht₂, r₁, r₂, a, ha⟩ := hM N
    rw [hN t₁ t₂ ht₁ ht₂ k₁ k₂ h₁ h₂ hr r₁ r₂] at ha
    exact ha rfl
  refine ⟨h1, fun G hG s hs => h1 s (hG s hs).1 (hG s hs).2.1 (hG s hs).2.2,
    fun π hπ => ⟨rot_native_lasting π hπ, fun G hG hS => ?_⟩⟩
  have h1' : π = 1 := (rot_ev_S_iff π).1 (hS _ hG)
  obtain ⟨a, ha⟩ := hπ
  exact ha (by simp [h1'])

/-- **The complex structure depends only on σ** (every `G`): for any model of any condition and
any reference permutation σ between two of its registrations (finite possibilities, λ ≠ 0), the
native complex structure `J` of σ is nonzero iff σ is not an involution, iff the τ replay has
lasting motion. -/
theorem complex_from_sigma_only :
    ∀ (G : System → Prop) (s : System) [Fintype s.Ω] [DecidableEq s.Ω], G s →
      ∀ (t₁ t₂ : ℕ) (k₁ k₂ : s.Ω → s.Λ) (h₁ : Injective k₁) (h₂ : Injective k₂)
        (hr : Set.range k₁ = Set.range k₂), Registers s t₁ k₁ → Registers s t₂ k₂ →
        ∀ {lam : ℝ}, lam ≠ 0 →
          (polarJ (skew_Tσ (relPerm k₁ k₂ h₁ h₂ hr)) ≠ 0 ↔
            ∃ a, relPerm k₁ k₂ h₁ h₂ hr (relPerm k₁ k₂ h₁ h₂ hr a) ≠ a) ∧
          (polarJ (skew_Tσ (relPerm k₁ k₂ h₁ h₂ hr)) ≠ 0 ↔
            ∃ y : E s.Ω, ∀ k,
              (replay (tau (relPerm k₁ k₂ h₁ h₂ hr)) (tau_skew _) lam)^[k + 1] y ≠
                  (replay (tau (relPerm k₁ k₂ h₁ h₂ hr)) (tau_skew _) lam)^[k] y ∧
              ‖(replay (tau (relPerm k₁ k₂ h₁ h₂ hr)) (tau_skew _) lam)^[k + 1] y‖ <
                ‖(replay (tau (relPerm k₁ k₂ h₁ h₂ hr)) (tau_skew _) lam)^[k] y‖) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlam =>
    ⟨ToE.NativeComplex.spine_J_ne_zero_iff _, ToE.NativeComplex.native_complex_iff_lasting _ hlam⟩

/-- **Every condition set containing the six-models carries a nonzero `J`** for every
non-involutive π of `Fin n`, `n ≥ 2`: some model of `G` has reference π, and `J(π) ≠ 0`. -/
theorem complex_any_superset (G : System → Prop) (hG : ∀ s, Sat six s → G s) {n : ℕ}
    (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) (hπ : ∃ a, π (π a) ≠ a) :
    G (refSys π⁻¹) ∧ HasReference (refSys π⁻¹) π ∧ polarJ (skew_Tσ π) ≠ 0 :=
  ⟨(any_superset_leaves_sigma_free G hG hn π).1, (any_superset_leaves_sigma_free G hG hn π).2,
    (ToE.NativeComplex.spine_J_ne_zero_iff π).2 hπ⟩

/-- **The neighbourhood conclusions for every isomorphism-invariant condition** (isomorphism
invariance is not used; it is the scope asked for). -/
theorem chain_closure_any_condition (G : System → Prop) (_hG : IsoInvariant G) :
    ((∀ s, Sat six s → G s) → ∀ {n : ℕ}, 2 ≤ n → ∀ π : Equiv.Perm (Fin n),
      G (refSys π⁻¹) ∧ HasReference (refSys π⁻¹) π) ∧
    ((∀ s, G s → Eventually (SAt s) ∧ Eventually (CAt s) ∧ Eventually (FAt s)) →
      ∀ s, G s → EventuallyStatic s ∧ ¬ NativeLastingMotion s) ∧
    (∀ {n : ℕ} (π : Equiv.Perm (Fin n)), (∃ a, π (π a) ≠ a) → G (rot π) →
      ¬ ∀ s, G s → Eventually (SAt s)) :=
  ⟨fun h6 _ hn π => any_superset_leaves_sigma_free G h6 hn π,
    fun hSCF s hs => ⟨stasis_forced G hSCF hs, native_motion_needs_not_S.2.1 G hSCF s hs⟩,
    fun π hπ hrot => (native_motion_needs_not_S.2.2 π hπ).2 G hrot⟩

end ToE.ChainClosure
