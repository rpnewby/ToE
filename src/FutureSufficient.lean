import Mathlib
import FutureQuotient
import BridgeFromReentry
import FramePremise

/-!
# One principle: minimal future-sufficient representation

The owner's programme proposes a single principle, *keep exactly what can affect some future
readout*, and four identifications drawn from it: observable = re-entry tower, burden independent
of τ, canonical arena, matter irreducibility. This file proves what the principle gives, and
where it does not reach, proves the gap with a countermodel.

## 1. Universal property of the future quotient

A representation of a system `(X, f, r)` is a map `π : X → Y` to a system `(Y, g, s)` with
`π ∘ f = g ∘ π` and `r = s ∘ π` (`IsRep`).
* `IsRep.futureEquiv_of_eq`, `IsRep.futureSufficient`: every representation is automatically
  future-sufficient. Its kernel lies inside future equivalence, so every function of the future
  factors through `π` (for surjective `π`). Future-sufficiency is not an extra condition.
* `recipient_isRep`, `recipient_reduced`: the recipient (the future quotient of `FutureQuotient`)
  is a surjective representation, and it is reduced (distinct points have distinct futures).
* `recipient_terminal`: for every surjective representation there is exactly one map to the
  recipient that commutes with step and readout. It is surjective and satisfies
  `φ ∘ π = mk` (`toRecipient_comp`, `toRecipient_surjective`, `factor_unique`). So the recipient
  is a quotient of every surjective representation: it is terminal among them.
* `reduced_iff_kernel`, `toRecipient_injective_iff`, `minimal_iff_reduced`: for a surjective
  representation these are equivalent. (i) It is reduced. (ii) Its kernel is exactly future
  equivalence. (iii) The canonical map to the recipient is a bijection. (iv) It is a quotient
  of the recipient, so it is minimal.
* `recipientEquiv`, `recipientEquiv_unique`: every minimal surjective representation is
  isomorphic to the recipient, by exactly one map that commutes with step and readout.

## 2. Observables

An observable is *well-defined on future classes* (`FutureFunction`) when future-equivalent
states give it equal values.
* `futureFunction_iff_factorsThrough_record`, `futureFunction_iff_exists_record`: this holds
  iff the observable is a function of the record `n ↦ r (f^[n] x)`, the infinite readout
  sequence.
* `futureFunction_iff_factors_recipient`: equivalently it factors through the recipient.
* `tower_observable_iff`, `tower_observable_iff_fut`: for a re-entry tower (`BridgeFromReentry`)
  this holds iff the observable is a function of the whole depth-indexed record
  `t ↦ T.readout t x`, the limit record of the tower. Equivalently it factors through `T.Fut`.
* `predTower`, `limit_record_needed`: the limit is needed. There is a tower and an observable
  that is well-defined on future classes but is a function of the depth-t record at no finite
  depth t.

So "observable = re-entry tower" now has a precise meaning. *A future-class observable is
exactly a function of the tower's limit record.* This is a theorem. The premise that remains is
that physical observables are future-class observables at all: that no physical quantity
separates two states whose every future readout agrees. That premise is the principle itself.
It is not derived from anything weaker here.

## 3. Burden

* `futureFunction_gauge_invariant` (a): any burden that is a function of the future class is
  invariant under every re-presentation `g` that commutes with the step and preserves the
  readout.
* (b) The owner's caveat, made exact on `Bool × Bool` with readout `Prod.fst` and two steps
  `τ₁ (a, b) = (a, ¬b)` and `τ₂ (a, b) = (b, a)`.
  * `tau_quotients_differ`: the two future quotients differ.
  * `tau_gap`: the burden `B = Prod.fst` is a future-class function for both steps and is
    conserved by `τ₁`. It is not conserved by `τ₂`.
  * `tau_class_relative`: `B' = Prod.snd` is a future-class function for `τ₂` but not for `τ₁`.
  So "equal burden on equivalent histories" is relative to τ. It does not give τ-independence
  across physically different evolutions.
* (c) What does give it.
  * `registration_burden_classFunction`: defining the burden from the registration alone
    (`B = β ∘ r`, fixed before τ is chosen) makes it a future-class function and
    gauge-invariant for every τ. That is τ-independence *of definition*.
  * `registration_burden_not_conserved`: it does not give conservation. The burden `Prod.fst`
    above is of this form and is not conserved by `τ₂`.
  * `class_burdens_conserved_iff`: the exact (weakest) condition. Every `τ₁`-class burden is
    conserved by `τ₂` iff `τ₂` keeps every state inside its own `τ₁`-future class.
    `class_burden_conserved_of_gauge`: a sufficient case is that `τ₂` commutes with `τ₁` and
    preserves the readout.
  * `conserved_iff_shiftInvariant`: a future-class burden is conserved by its own τ iff it is
    a shift-invariant function of the record.
  * `conserved_all_iff_orbit`, `tau_independent_iff`: one functional conserved by every
    admissible τ is the same thing as a function on the joint orbits of the admissible family.
    It is also the same as a τ-independent law conserved by each τ (the discrete form of
    `BurdenAdditivity.tau_independent_conserved`).

## 4. Canonical arena (`FramePremise` setting, no dynamics: "future" is the one-step readout)

* `frameReadout_preserved_iff`, `canonical_marks_are_readout_minimal`: a mark frame `T` keeps
  every possibility's readout iff it contains the marks in use. So the marks in use are exactly
  what survives removing the mark structure that no readout can detect. That is the mark
  component of the canonical frame (`FramePremise.canonical_frame`).
* `poss_quotient_not_realising`: on the possibility side the readout quotient (identify
  possibilities with the same registered marks) does not realise the registration, because it
  can change O. The canonical frame keeps every possibility. That comes from canonicity
  (symmetry), not from future-sufficiency.

## 5. Irreducibility

* `minimal_iff_cycle`: for any `f : X → X`, the minimal nonempty invariant subsets are exactly
  the periodic cycles.
* `exists_minimal_in`, `exists_minimal`: on a finite set every nonempty invariant subset
  contains one.
* `decomposition_of_injective`: for injective `f` on a finite set every invariant set is a
  union of minimal sectors. `no_decomposition`: without injectivity this fails (`const 0` on
  `Fin 2`).
* `minimalSaturated_iff`, `saturated_eq_preimage`: the sectors that are unions of future
  classes are exactly the preimages of invariant sets of the recipient. The minimal ones
  correspond to the minimal invariant sets (cycles) of the recipient.
* `exists_minimal_invariant_subspace`: a nonzero linear map's space has a nonzero minimal
  invariant subspace in finite dimension.

## What stays open

* That physical observables are future-class observables: the principle itself.
* That admissible τ's keep states inside their future classes (the weakest premise found for
  τ-independent burden). It is not implied by class-invariance (`tau_gap`).
* On the possibility side of the arena, attainment and canonicity remain premises.
* "Matter is a minimal sector" can be adopted as a definition. Minimal sectors then exist and
  are classified (cycles, or minimal invariant subspaces). That every state decomposes into
  minimal sectors needs reversible (injective) dynamics, which is a premise.
-/

namespace ToE.FutureSufficient

open Function ToE.FutureQuotient

/-! ## 1. Representations and the universal property -/

section Representation

variable {X Y O : Type*} (f : X → X) (r : X → O)

/-- A representation: a map intertwining the steps and carrying the readout. -/
structure IsRep (g : Y → Y) (s : Y → O) (π : X → Y) : Prop where
  step : ∀ x, π (f x) = g (π x)
  readout : ∀ x, r x = s (π x)

/-- The record of a state: its infinite readout sequence. -/
def record (x : X) : ℕ → O := fun n => r (f^[n] x)

/-- A function of the future: constant on future classes. -/
def FutureFunction {V : Type*} (F : X → V) : Prop := ∀ x y, futureEquiv f r x y → F x = F y

/-- Reduced: distinct points have distinct futures. -/
def Reduced (g : Y → Y) (s : Y → O) : Prop :=
  ∀ y y', (∀ n, s (g^[n] y) = s (g^[n] y')) → y = y'

variable {f r}
variable {g : Y → Y} {s : Y → O} {π : X → Y}

theorem IsRep.iterate (h : IsRep f r g s π) (n : ℕ) (x : X) : π (f^[n] x) = g^[n] (π x) :=
  (Semiconj.iterate_right (f := π) (ga := f) (gb := g) h.step n) x

theorem IsRep.record_eq (h : IsRep f r g s π) (n : ℕ) (x : X) :
    r (f^[n] x) = s (g^[n] (π x)) := by
  rw [h.readout, h.iterate]

/-- The kernel of every representation lies inside future equivalence. -/
theorem IsRep.futureEquiv_of_eq (h : IsRep f r g s π) {x y : X} (hxy : π x = π y) :
    futureEquiv f r x y := by
  intro n
  rw [h.record_eq, h.record_eq, hxy]

/-- Every surjective representation is future-sufficient: each function of the future factors
through it. -/
theorem IsRep.futureSufficient (h : IsRep f r g s π) (hπ : Surjective π) {V : Type*}
    (F : X → V) (hF : FutureFunction f r F) : ∃ G : Y → V, ∀ x, F x = G (π x) :=
  ⟨fun y => F (surjInv hπ y),
    fun x => hF _ _ (h.futureEquiv_of_eq (surjInv_eq hπ (π x)).symm)⟩

variable (f r)

theorem recipient_isRep :
    IsRep f r (Recipient.step f r) (Recipient.readout f r) (Recipient.mk f r) :=
  ⟨Recipient.step_mk f r, fun x => (Recipient.readout_mk f r x).symm⟩

theorem recipient_reduced : Reduced (Recipient.step f r) (Recipient.readout f r) :=
  Recipient.reduced f r

variable {f r}

/-- The canonical map of a surjective representation to the recipient. -/
noncomputable def toRecipient (_h : IsRep f r g s π) (hπ : Surjective π) (y : Y) :
    Recipient f r :=
  Recipient.mk f r (surjInv hπ y)

theorem toRecipient_comp (h : IsRep f r g s π) (hπ : Surjective π) (x : X) :
    toRecipient h hπ (π x) = Recipient.mk f r x :=
  (Recipient.mk_eq_iff f r _ _).2 (h.futureEquiv_of_eq (surjInv_eq hπ (π x)))

theorem toRecipient_step (h : IsRep f r g s π) (hπ : Surjective π) (y : Y) :
    toRecipient h hπ (g y) = Recipient.step f r (toRecipient h hπ y) := by
  obtain ⟨x, rfl⟩ := hπ y
  rw [← h.step, toRecipient_comp, toRecipient_comp]
  rfl

theorem toRecipient_readout (h : IsRep f r g s π) (hπ : Surjective π) (y : Y) :
    Recipient.readout f r (toRecipient h hπ y) = s y := by
  obtain ⟨x, rfl⟩ := hπ y
  rw [toRecipient_comp, Recipient.readout_mk, h.readout]

theorem toRecipient_surjective (h : IsRep f r g s π) (hπ : Surjective π) :
    Surjective (toRecipient h hπ) := by
  intro q
  obtain ⟨x, rfl⟩ := Recipient.mk_surjective f r q
  exact ⟨π x, toRecipient_comp h hπ x⟩

/-- A map commuting with step and readout carries records. -/
theorem morph_record {Z : Type*} {gz : Z → Z} {sz : Z → O} (φ : Y → Z)
    (hs : ∀ y, φ (g y) = gz (φ y)) (hr : ∀ y, sz (φ y) = s y) (n : ℕ) (y : Y) :
    sz (gz^[n] (φ y)) = s (g^[n] y) := by
  rw [← (Semiconj.iterate_right (f := φ) (ga := g) (gb := gz) hs n) y, hr]

/-- **Terminality.** For every surjective representation there is exactly one map to the
recipient commuting with step and readout. -/
theorem recipient_terminal (h : IsRep f r g s π) (hπ : Surjective π) :
    ∃! φ : Y → Recipient f r, (∀ y, φ (g y) = Recipient.step f r (φ y)) ∧
      ∀ y, Recipient.readout f r (φ y) = s y := by
  refine ⟨toRecipient h hπ, ⟨toRecipient_step h hπ, toRecipient_readout h hπ⟩, ?_⟩
  rintro φ ⟨hs, hr⟩
  funext y
  apply Recipient.reduced
  intro n
  rw [morph_record φ hs hr, morph_record _ (toRecipient_step h hπ) (toRecipient_readout h hπ)]

/-- The factorisation `φ ∘ π = mk` is unique. -/
theorem factor_unique (hπ : Surjective π) (φ ψ : Y → Recipient f r)
    (hφ : ∀ x, φ (π x) = Recipient.mk f r x) (hψ : ∀ x, ψ (π x) = Recipient.mk f r x) :
    φ = ψ := by
  funext y
  obtain ⟨x, rfl⟩ := hπ y
  rw [hφ, hψ]

/-- Reduced iff the kernel is exactly future equivalence. -/
theorem reduced_iff_kernel (h : IsRep f r g s π) (hπ : Surjective π) :
    Reduced g s ↔ ∀ x y, π x = π y ↔ futureEquiv f r x y := by
  constructor
  · intro hred x y
    refine ⟨h.futureEquiv_of_eq, fun hxy => hred _ _ fun n => ?_⟩
    rw [← h.record_eq, ← h.record_eq]
    exact hxy n
  · intro hk y y' hyy
    obtain ⟨x, rfl⟩ := hπ y
    obtain ⟨x', rfl⟩ := hπ y'
    refine (hk x x').2 fun n => ?_
    rw [h.record_eq, h.record_eq]
    exact hyy n

/-- The canonical map is injective iff the representation is reduced. -/
theorem toRecipient_injective_iff (h : IsRep f r g s π) (hπ : Surjective π) :
    Injective (toRecipient h hπ) ↔ Reduced g s := by
  constructor
  · intro hinj y y' hyy
    apply hinj
    apply Recipient.reduced
    intro n
    rw [morph_record _ (toRecipient_step h hπ) (toRecipient_readout h hπ),
      morph_record _ (toRecipient_step h hπ) (toRecipient_readout h hπ)]
    exact hyy n
  · intro hred y y' hyy
    obtain ⟨x, rfl⟩ := hπ y
    obtain ⟨x', rfl⟩ := hπ y'
    rw [toRecipient_comp, toRecipient_comp, Recipient.mk_eq_iff] at hyy
    exact ((reduced_iff_kernel h hπ).1 hred x x').2 hyy

/-- **Minimality.** A surjective representation is a quotient of the recipient iff it is
reduced. -/
theorem minimal_iff_reduced (h : IsRep f r g s π) (hπ : Surjective π) :
    (∃ ψ : Recipient f r → Y, ∀ x, ψ (Recipient.mk f r x) = π x) ↔ Reduced g s := by
  rw [reduced_iff_kernel h hπ]
  constructor
  · rintro ⟨ψ, hψ⟩ x y
    refine ⟨h.futureEquiv_of_eq, fun hxy => ?_⟩
    rw [← hψ, ← hψ, (Recipient.mk_eq_iff f r x y).2 hxy]
  · intro hk
    exact ⟨Quotient.lift π (fun x y hxy => (hk x y).2 hxy), fun _ => rfl⟩

/-- **Uniqueness up to isomorphism.** A minimal (reduced) surjective representation is
isomorphic to the recipient. -/
noncomputable def recipientEquiv (h : IsRep f r g s π) (hπ : Surjective π)
    (hred : Reduced g s) : Y ≃ Recipient f r :=
  Equiv.ofBijective (toRecipient h hπ)
    ⟨(toRecipient_injective_iff h hπ).2 hred, toRecipient_surjective h hπ⟩

theorem recipientEquiv_spec (h : IsRep f r g s π) (hπ : Surjective π) (hred : Reduced g s) :
    (∀ x, recipientEquiv h hπ hred (π x) = Recipient.mk f r x) ∧
    (∀ y, recipientEquiv h hπ hred (g y) = Recipient.step f r (recipientEquiv h hπ hred y)) ∧
    (∀ y, Recipient.readout f r (recipientEquiv h hπ hred y) = s y) :=
  ⟨toRecipient_comp h hπ, toRecipient_step h hπ, toRecipient_readout h hπ⟩

/-- ... and the isomorphism is the only map commuting with step and readout. -/
theorem recipientEquiv_unique (h : IsRep f r g s π) (hπ : Surjective π) (hred : Reduced g s)
    (φ : Y → Recipient f r) (hs : ∀ y, φ (g y) = Recipient.step f r (φ y))
    (hr : ∀ y, Recipient.readout f r (φ y) = s y) : φ = recipientEquiv h hπ hred := by
  obtain ⟨_, _, hu⟩ := recipient_terminal h hπ
  exact (hu φ ⟨hs, hr⟩).trans
    (hu _ ⟨toRecipient_step h hπ, toRecipient_readout h hπ⟩).symm

end Representation

/-! ## 2. Observables -/

section Observables

variable {X O V : Type*} (f : X → X) (r : X → O)

theorem futureEquiv_iff_record (x y : X) : futureEquiv f r x y ↔ record f r x = record f r y :=
  ⟨fun h => funext h, fun h n => congrFun h n⟩

/-- Well-defined on future classes iff a function of the record. -/
theorem futureFunction_iff_factorsThrough_record (F : X → V) :
    FutureFunction f r F ↔ FactorsThrough F (record f r) :=
  ⟨fun h x y hxy => h x y ((futureEquiv_iff_record f r x y).2 hxy),
   fun h x y hxy => h ((futureEquiv_iff_record f r x y).1 hxy)⟩

theorem futureFunction_iff_exists_record [Nonempty V] (F : X → V) :
    FutureFunction f r F ↔ ∃ Φ : (ℕ → O) → V, ∀ x, F x = Φ (record f r x) := by
  rw [futureFunction_iff_factorsThrough_record]
  constructor
  · intro h
    exact ⟨extend (record f r) F (fun _ => Classical.arbitrary V),
      fun x => (h.extend_apply _ x).symm⟩
  · rintro ⟨Φ, hΦ⟩ x y hxy
    rw [hΦ, hΦ, hxy]

theorem futureFunction_iff_factors_recipient (F : X → V) :
    FutureFunction f r F ↔ ∃ G : Recipient f r → V, ∀ x, F x = G (Recipient.mk f r x) := by
  constructor
  · intro h
    exact ⟨Quotient.lift F h, fun _ => rfl⟩
  · rintro ⟨G, hG⟩ x y hxy
    rw [hG, hG, (Recipient.mk_eq_iff f r x y).2 hxy]

open ToE.BridgeFromReentry

/-- **Observable = function of the tower's limit record.** -/
theorem tower_observable_iff {X M : Type} {V : Type*} [Nonempty V] (T : Tower X M) (F : X → V) :
    FutureFunction T.f T.ρ F ↔ ∃ Φ : (ℕ → List M) → V, ∀ x, F x = Φ (fun t => T.readout t x) := by
  constructor
  · intro h
    have hft : FactorsThrough F (fun x t => T.readout t x) := fun x y hxy =>
      h x y ((T.readout_eq_iff x y).1 (fun t => congrFun hxy t))
    exact ⟨extend (fun x t => T.readout t x) F (fun _ => Classical.arbitrary V),
      fun x => (hft.extend_apply _ x).symm⟩
  · rintro ⟨Φ, hΦ⟩ x y hxy
    rw [hΦ, hΦ]
    congr 1
    funext t
    exact (T.readout_eq_iff x y).2 hxy t

theorem tower_observable_iff_fut {X M : Type} {V : Type*} (T : Tower X M) (F : X → V) :
    FutureFunction T.f T.ρ F ↔ ∃ G : T.Fut → V, ∀ x, F x = G ⟦x⟧ := by
  constructor
  · intro h
    exact ⟨Quotient.lift F h, fun _ => rfl⟩
  · rintro ⟨G, hG⟩ x y hxy
    rw [hG, hG]
    exact congrArg G (Quotient.sound hxy)

theorem pred_iter (i n : ℕ) : Nat.pred^[i] n = n - i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', ih, Nat.pred_eq_sub_one]; omega

/-- A tower on ℕ: step `pred`, readout "is zero". -/
def predTower : Tower ℕ Bool where
  f := Nat.pred
  ρ n := decide (n = 0)
  fin := Set.toFinite _

/-- **The limit record is needed.** The identity is well-defined on future classes of
`predTower` (its futures separate states) but is a function of no finite-depth record. -/
theorem limit_record_needed :
    FutureFunction predTower.f predTower.ρ (id : ℕ → ℕ) ∧
      ∀ t, ¬ ∃ Φ : List Bool → ℕ, ∀ x, x = Φ (predTower.readout t x) := by
  refine ⟨fun x y h => ?_, fun t => ?_⟩
  · have hx := h x
    have hy := h y
    simp only [predTower, pred_iter, decide_eq_decide] at hx hy
    show x = y
    omega
  · rintro ⟨Φ, hΦ⟩
    have heq : predTower.readout t (t + 1) = predTower.readout t (t + 2) := by
      rw [Tower.readout_eq_depth]
      intro i hi
      simp only [predTower, pred_iter, decide_eq_decide]
      omega
    have h1 := hΦ (t + 1)
    have h2 := hΦ (t + 2)
    rw [heq] at h1
    omega

end Observables

/-! ## 3. Burden -/

section Burden

variable {X O V : Type*}

/-- (a) A future-class burden is invariant under every gauge re-presentation. -/
theorem futureFunction_gauge_invariant (f : X → X) (r : X → O) (B : X → V)
    (hB : FutureFunction f r B) (g : X → X) (hgf : ∀ x, g (f x) = f (g x))
    (hgr : ∀ x, r (g x) = r x) (x : X) : B (g x) = B x :=
  hB _ _ (gauge_futureEquiv f r g hgf hgr x)

/-! ### (b) The gap: two evolutions, one readout -/

/-- First evolution: keep the read coordinate, flip the other. -/
def τ₁ : Bool × Bool → Bool × Bool := fun x => (x.1, !x.2)

/-- Second evolution: swap the coordinates. -/
def τ₂ : Bool × Bool → Bool × Bool := fun x => (x.2, x.1)

theorem τ₁_iter (n : ℕ) (x : Bool × Bool) : (τ₁^[n] x).1 = x.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih

/-- The two future quotients differ. -/
theorem tau_quotients_differ :
    futureEquiv τ₁ Prod.fst (true, false) (true, true) ∧
      ¬ futureEquiv τ₂ Prod.fst (true, false) (true, true) := by
  refine ⟨fun n => by rw [τ₁_iter, τ₁_iter], fun h => ?_⟩
  have := h 1
  simp [τ₂] at this

/-- **The gap.** `Prod.fst` is a future-class burden for both evolutions and is conserved by
`τ₁`, yet it is not conserved by `τ₂`. -/
theorem tau_gap :
    FutureFunction τ₁ Prod.fst (Prod.fst : Bool × Bool → Bool) ∧
    FutureFunction τ₂ Prod.fst (Prod.fst : Bool × Bool → Bool) ∧
    (∀ x, (τ₁ x).1 = x.1) ∧ (τ₂ (true, false)).1 ≠ (true, false).1 := by
  refine ⟨fun _ _ h => h 0, fun _ _ h => h 0, fun _ => rfl, by decide⟩

/-- Class-functionhood is relative to τ: `Prod.snd` is a `τ₂`-class burden, not a `τ₁`-class
burden. -/
theorem tau_class_relative :
    FutureFunction τ₂ Prod.fst (Prod.snd : Bool × Bool → Bool) ∧
      ¬ FutureFunction τ₁ Prod.fst (Prod.snd : Bool × Bool → Bool) := by
  refine ⟨fun x y h => h 1, fun h => ?_⟩
  have := h _ _ tau_quotients_differ.1
  simp at this

/-! ### (c) What gives τ-independence -/

/-- A burden defined from the registration alone is a future-class function, and is
gauge-invariant, for every evolution. -/
theorem registration_burden_classFunction (r : X → O) (β : O → V) (τ : X → X) :
    FutureFunction τ r (β ∘ r) ∧ ∀ g : X → X, (∀ x, g (τ x) = τ (g x)) →
      (∀ x, r (g x) = r x) → ∀ x, (β ∘ r) (g x) = (β ∘ r) x :=
  ⟨fun _ _ h => congrArg β (h 0), fun _ _ hgr x => congrArg β (hgr x)⟩

/-- ... but it need not be conserved. -/
theorem registration_burden_not_conserved :
    ∃ (r : Bool × Bool → Bool) (β : Bool → Bool) (τ : Bool × Bool → Bool × Bool),
      FutureFunction τ r (β ∘ r) ∧ ¬ ∀ x, (β ∘ r) (τ x) = (β ∘ r) x :=
  ⟨Prod.fst, id, τ₂, (registration_burden_classFunction _ _ _).1,
    fun h => tau_gap.2.2.2 (h (true, false))⟩

/-- **The exact condition.** Every `τ`-class burden is conserved by `τ'` iff `τ'` keeps every
state inside its own `τ`-future class. -/
theorem class_burdens_conserved_iff (τ τ' : X → X) (r : X → O) :
    (∀ B : X → Recipient τ r, FutureFunction τ r B → ∀ x, B (τ' x) = B x) ↔
      ∀ x, futureEquiv τ r (τ' x) x := by
  constructor
  · intro h x
    exact (Recipient.mk_eq_iff τ r _ _).1
      (h (Recipient.mk τ r) (fun a b hab => (Recipient.mk_eq_iff τ r a b).2 hab) x)
  · intro h B hB x
    exact hB _ _ (h x)

theorem class_burden_conserved_of (τ τ' : X → X) (r : X → O)
    (h : ∀ x, futureEquiv τ r (τ' x) x) (B : X → V) (hB : FutureFunction τ r B) (x : X) :
    B (τ' x) = B x :=
  hB _ _ (h x)

/-- A sufficient case: `τ'` is a gauge of `τ` (commutes with it and preserves the readout). -/
theorem class_burden_conserved_of_gauge (τ τ' : X → X) (r : X → O)
    (hc : ∀ x, τ' (τ x) = τ (τ' x)) (hr : ∀ x, r (τ' x) = r x) (B : X → V)
    (hB : FutureFunction τ r B) (x : X) : B (τ' x) = B x :=
  futureFunction_gauge_invariant τ r B hB τ' hc hr x

theorem record_step (τ : X → X) (r : X → O) (x : X) :
    record τ r (τ x) = fun n => record τ r x (n + 1) := by
  funext n
  simp only [record, iterate_succ_apply]

/-- A future-class burden is conserved by its own τ iff it is a shift-invariant function of
the record. -/
theorem conserved_iff_shiftInvariant [Nonempty V] (τ : X → X) (r : X → O) (B : X → V) :
    (FutureFunction τ r B ∧ ∀ x, B (τ x) = B x) ↔
      ∃ Φ : (ℕ → O) → V, (∀ x, B x = Φ (record τ r x)) ∧
        ∀ x, Φ (fun n => record τ r x (n + 1)) = Φ (record τ r x) := by
  constructor
  · rintro ⟨hF, hc⟩
    obtain ⟨Φ, hΦ⟩ := (futureFunction_iff_exists_record τ r B).1 hF
    refine ⟨Φ, hΦ, fun x => ?_⟩
    rw [← record_step, ← hΦ, ← hΦ, hc]
  · rintro ⟨Φ, hΦ, hs⟩
    refine ⟨(futureFunction_iff_exists_record τ r B).2 ⟨Φ, hΦ⟩, fun x => ?_⟩
    rw [hΦ, hΦ, record_step, hs]

/-- One functional conserved by every admissible evolution is exactly a function on the joint
orbits. -/
theorem conserved_all_iff_orbit (Adm : Set (X → X)) (B : X → V) :
    (∀ τ ∈ Adm, ∀ x, B (τ x) = B x) ↔
      ∀ x y, Relation.EqvGen (fun a b => ∃ τ ∈ Adm, b = τ a) x y → B x = B y := by
  constructor
  · intro h x y hxy
    induction hxy with
    | rel a b hab =>
      obtain ⟨τ, hτ, rfl⟩ := hab
      exact (h τ hτ a).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h τ hτ x
    exact (h _ _ (Relation.EqvGen.rel _ _ ⟨τ, hτ, rfl⟩)).symm

/-- **Discrete τ-independence.** A τ-indexed law conserved by each τ and independent of τ is the
same thing as one functional conserved by every admissible τ. -/
theorem tau_independent_iff (Adm : Set (X → X)) (τ₀ : X → X) (h₀ : τ₀ ∈ Adm) (B : X → V) :
    (∃ law : (X → X) → X → V, (∀ τ ∈ Adm, ∀ x, law τ (τ x) = law τ x) ∧
      (∀ τ ∈ Adm, ∀ τ' ∈ Adm, law τ = law τ') ∧ law τ₀ = B) ↔
      ∀ τ ∈ Adm, ∀ x, B (τ x) = B x := by
  constructor
  · rintro ⟨law, hc, hi, rfl⟩ τ hτ x
    rw [hi τ₀ h₀ τ hτ]
    exact hc τ hτ x
  · intro h
    exact ⟨fun _ => B, h, fun _ _ _ _ => rfl, rfl⟩

end Burden

/-! ## 4. Canonical arena -/

section Arena

open ToE.SixConditions ToE.ArenaTyping ToE.FramePremise

variable {Ω Λ : Type} (r : Ω → Λ → Prop)

/-- The readout of a possibility through a mark frame `T`: the marks of `T` it registers. -/
def frameReadout (T : Set Λ) (x : Ω) : Set Λ := {l | l ∈ T ∧ r x l}

/-- A mark frame keeps every readout iff it contains the marks in use. -/
theorem frameReadout_preserved_iff (T : Set Λ) :
    (∀ x, frameReadout r T x = {l | r x l}) ↔ usedMarks r ⊆ T := by
  constructor
  · rintro h l ⟨x, hx⟩
    have : l ∈ frameReadout r T x := by rw [h x]; exact hx
    exact this.1
  · intro hT x
    ext l
    exact ⟨fun h => h.2, fun h => ⟨hT ⟨x, h⟩, h⟩⟩

/-- **The mark side of the canonical frame is the readout-minimal mark structure.** The marks in
use keep every readout, are contained in every readout-keeping mark frame, and every canonical
realising frame is (all possibilities, a readout-keeping mark frame). -/
theorem canonical_marks_are_readout_minimal :
    (∀ x, frameReadout r (usedMarks r) x = {l | r x l}) ∧
    (∀ T, (∀ x, frameReadout r T x = {l | r x l}) → usedMarks r ⊆ T) ∧
    Realises r Set.univ (usedMarks r) ∧
    (∀ S T, Realises r S T → PossSymm r S →
      S = Set.univ ∧ ∀ x, frameReadout r T x = {l | r x l}) :=
  ⟨(frameReadout_preserved_iff r _).2 subset_rfl,
    fun T h => (frameReadout_preserved_iff r T).1 h,
    (canonical_frame r).1.1,
    fun S T hR hσ => ⟨((canonical_frame r).2 S T hR hσ).1,
      (frameReadout_preserved_iff r T).2 ((canonical_frame r).2 S T hR hσ).2⟩⟩

/-- Readout equivalence of possibilities. -/
def readoutSetoid : Setoid Ω where
  r x y := ∀ l, r x l ↔ r y l
  iseqv := ⟨fun _ _ => Iff.rfl, fun {x y} (h : ∀ l, r x l ↔ r y l) l => (h l).symm,
    fun {x y z} (h : ∀ l, r x l ↔ r y l) (k : ∀ l, r y l ↔ r z l) l => (h l).trans (k l)⟩

/-- The snapshot on the readout quotient of possibilities. -/
def quotSnap (q : Quotient (readoutSetoid r)) (l : Λ) : Prop :=
  Quotient.lift (fun x => r x l) (fun x y (h : ∀ l, r x l ↔ r y l) => propext (h l)) q

/-- **The possibility side is not a quotient.** Identifying readout-equivalent possibilities
changes O, so the readout quotient does not realise the registration. -/
theorem poss_quotient_not_realising :
    ¬ sameProfile (fun (_ : Bool) (_ : Unit) => True)
      (quotSnap (fun (_ : Bool) (_ : Unit) => True)) := by
  rintro ⟨hO, -⟩
  obtain ⟨a, b, hab⟩ := hO.1 ⟨true, false, by decide⟩
  apply hab
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact Quotient.sound fun _ => Iff.rfl

end Arena

/-! ## 5. Irreducibility -/

section Sectors

variable {X : Type*} (f : X → X)

/-- An invariant set. -/
def Invariant (S : Set X) : Prop := ∀ x ∈ S, f x ∈ S

/-- A minimal sector: nonempty, invariant, with no proper nonempty invariant subset. -/
def MinimalSector (S : Set X) : Prop :=
  S.Nonempty ∧ Invariant f S ∧ ∀ T ⊆ S, T.Nonempty → Invariant f T → T = S

/-- The forward orbit. -/
def orbit (x : X) : Set X := Set.range fun n => f^[n] x

/-- A periodic point. -/
def IsPeriodic (x : X) : Prop := ∃ n, 0 < n ∧ IsPeriodicPt f n x

theorem orbit_invariant (x : X) : Invariant f (orbit f x) := by
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, iterate_succ_apply' f n x⟩

theorem self_mem_orbit (x : X) : x ∈ orbit f x := ⟨0, rfl⟩

theorem orbit_subset {S : Set X} (hS : Invariant f S) {x : X} (hx : x ∈ S) : orbit f x ⊆ S := by
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact hx
  | succ n ih => show f^[n + 1] x ∈ S; rw [iterate_succ_apply']; exact hS _ ih

/-- **Minimal sectors are exactly the periodic cycles.** -/
theorem minimal_iff_cycle (S : Set X) :
    MinimalSector f S ↔ ∃ x, IsPeriodic f x ∧ S = orbit f x := by
  constructor
  · rintro ⟨⟨x, hx⟩, hS, hmin⟩
    have hSx : orbit f x = S := hmin _ (orbit_subset f hS hx) ⟨x, self_mem_orbit f x⟩
      (orbit_invariant f x)
    have hSfx : orbit f (f x) = S := hmin _ (orbit_subset f hS (hS x hx))
      ⟨f x, self_mem_orbit f _⟩ (orbit_invariant f _)
    have : x ∈ orbit f (f x) := hSfx ▸ hx
    obtain ⟨k, hk⟩ := this
    refine ⟨x, ⟨k + 1, Nat.succ_pos k, ?_⟩, hSx.symm⟩
    show f^[k + 1] x = x
    rw [iterate_succ_apply]
    exact hk
  · rintro ⟨x, ⟨n, hn, hper⟩, rfl⟩
    refine ⟨⟨x, self_mem_orbit f x⟩, orbit_invariant f x, fun T hT ⟨y, hy⟩ hTi => ?_⟩
    refine Set.Subset.antisymm hT ?_
    obtain ⟨j, rfl⟩ := hT hy
    have hxT : x ∈ T := by
      have hmem : f^[n * j - j] (f^[j] x) ∈ T := orbit_subset f hTi hy ⟨n * j - j, rfl⟩
      have e : f^[n * j - j] (f^[j] x) = x := by
        rw [← iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hn)]
        exact (hper.mul_const j).eq
      rwa [e] at hmem
    exact orbit_subset f hTi hxT

/-- On a finite set some iterate of every point is periodic. -/
theorem exists_periodic_iterate [Finite X] (x : X) : ∃ i, IsPeriodic f (f^[i] x) := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n => f^[n] x
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨i, j - i, by omega, ?_⟩
    show f^[j - i] (f^[i] x) = f^[i] x
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact h.symm
  · refine ⟨j, i - j, by omega, ?_⟩
    show f^[i - j] (f^[j] x) = f^[j] x
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact h

/-- **Existence.** On a finite set every nonempty invariant set contains a minimal sector. -/
theorem exists_minimal_in [Finite X] {S : Set X} (hS : Invariant f S) (hne : S.Nonempty) :
    ∃ T ⊆ S, MinimalSector f T := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := exists_periodic_iterate f x
  exact ⟨orbit f (f^[i] x), orbit_subset f hS (orbit_subset f hS hx ⟨i, rfl⟩),
    (minimal_iff_cycle f _).2 ⟨_, hi, rfl⟩⟩

theorem exists_minimal [Finite X] [Nonempty X] : ∃ S, MinimalSector f S := by
  obtain ⟨T, -, hT⟩ := exists_minimal_in f (S := Set.univ) (fun _ _ => Set.mem_univ _)
    Set.univ_nonempty
  exact ⟨T, hT⟩

/-- **Decomposition under reversible dynamics.** For injective `f` on a finite set every point
of an invariant set lies in a minimal sector inside it. -/
theorem decomposition_of_injective [Finite X] (hf : Injective f) {S : Set X}
    (hS : Invariant f S) (x : X) (hx : x ∈ S) : ∃ T ⊆ S, MinimalSector f T ∧ x ∈ T := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n => f^[n] x
  have key : ∀ a b, a < b → f^[a] x = f^[b] x → IsPeriodic f x := by
    intro a b hab hab'
    refine ⟨b - a, by omega, ?_⟩
    apply hf.iterate a
    show f^[a] (f^[b - a] x) = f^[a] x
    rw [← iterate_add_apply, Nat.add_sub_cancel' hab.le]
    exact hab'.symm
  have hp : IsPeriodic f x := by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact key i j hlt h
    · exact key j i hlt h.symm
  exact ⟨orbit f x, orbit_subset f hS hx, (minimal_iff_cycle f _).2 ⟨x, hp, rfl⟩,
    self_mem_orbit f x⟩

/-- **No decomposition without reversibility.** For `const 0` on `Fin 2` the point 1 lies in no
minimal sector. -/
theorem no_decomposition :
    ¬ ∀ x : Fin 2, ∃ T, MinimalSector (fun _ : Fin 2 => (0 : Fin 2)) T ∧ x ∈ T := by
  intro h
  obtain ⟨T, hT, h1⟩ := h 1
  obtain ⟨y, ⟨n, hn, hper⟩, rfl⟩ := (minimal_iff_cycle _ T).1 hT
  have hy : y = 0 := by
    have e := hper.eq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [iterate_succ_apply'] at e
    exact e.symm
  subst hy
  obtain ⟨m, hm⟩ := h1
  cases m with
  | zero => exact absurd hm (by decide)
  | succ m =>
    change (fun _ : Fin 2 => (0 : Fin 2))^[m + 1] 0 = 1 at hm
    rw [iterate_succ_apply'] at hm; exact absurd hm (by decide)

/-! ### Sectors that are unions of future classes -/

variable {O : Type*} (r : X → O)

/-- A set that is a union of future classes. -/
def Saturated (S : Set X) : Prop := ∀ x y, futureEquiv f r x y → x ∈ S → y ∈ S

/-- A minimal saturated sector. -/
def MinimalSaturated (S : Set X) : Prop :=
  S.Nonempty ∧ Invariant f S ∧ Saturated f r S ∧
    ∀ T ⊆ S, T.Nonempty → Invariant f T → Saturated f r T → T = S

theorem saturated_eq_preimage {S : Set X} (hS : Saturated f r S) :
    S = Recipient.mk f r ⁻¹' (Recipient.mk f r '' S) := by
  ext x
  refine ⟨fun hx => ⟨x, hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, hyx⟩
  exact hS y x ((Recipient.mk_eq_iff f r y x).1 hyx) hy

theorem preimage_saturated (C : Set (Recipient f r)) :
    Saturated f r (Recipient.mk f r ⁻¹' C) := by
  intro x y hxy hx
  show Recipient.mk f r y ∈ C
  rwa [← (Recipient.mk_eq_iff f r x y).2 hxy]

theorem preimage_invariant_iff (C : Set (Recipient f r)) :
    Invariant f (Recipient.mk f r ⁻¹' C) ↔ Invariant (Recipient.step f r) C := by
  constructor
  · intro h q hq
    obtain ⟨x, rfl⟩ := Recipient.mk_surjective f r q
    exact h x hq
  · intro h x hx
    exact h _ hx

/-- **Minimal saturated sectors are the preimages of the recipient's minimal sectors.** -/
theorem minimalSaturated_iff (C : Set (Recipient f r)) :
    MinimalSaturated f r (Recipient.mk f r ⁻¹' C) ↔ MinimalSector (Recipient.step f r) C := by
  have hsurj := Recipient.mk_surjective f r
  constructor
  · rintro ⟨⟨x, hx⟩, hinv, -, hmin⟩
    refine ⟨⟨_, hx⟩, (preimage_invariant_iff f r C).1 hinv, fun D hD ⟨q, hq⟩ hDi => ?_⟩
    obtain ⟨y, rfl⟩ := hsurj q
    have := hmin (Recipient.mk f r ⁻¹' D) (Set.preimage_mono hD) ⟨y, hq⟩
      ((preimage_invariant_iff f r D).2 hDi) (preimage_saturated f r D)
    exact (Set.preimage_injective.2 hsurj) this
  · rintro ⟨⟨q, hq⟩, hinv, hmin⟩
    obtain ⟨x, rfl⟩ := hsurj q
    refine ⟨⟨x, hq⟩, (preimage_invariant_iff f r C).2 hinv, preimage_saturated f r C,
      fun T hT ⟨y, hy⟩ hTi hTs => ?_⟩
    have himg : Recipient.mk f r '' T = C := by
      refine hmin _ (Set.image_subset_iff.2 hT) ⟨_, y, hy, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨f z, hTi z hz, rfl⟩
    rw [saturated_eq_preimage f r hTs, himg]

end Sectors

/-! ### The linear case -/

/-- **A minimal invariant subspace exists** for any endomorphism of a nonzero
finite-dimensional space. -/
theorem exists_minimal_invariant_subspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (T : V →ₗ[K] V) :
    ∃ W : Submodule K V, W ≠ ⊥ ∧ (∀ v ∈ W, T v ∈ W) ∧
      ∀ W' : Submodule K V, W' ≤ W → W' ≠ ⊥ → (∀ v ∈ W', T v ∈ W') → W' = W := by
  classical
  have hP : ∃ n, ∃ W : Submodule K V, W ≠ ⊥ ∧ (∀ v ∈ W, T v ∈ W) ∧
      Module.finrank K W = n :=
    ⟨_, ⊤, top_ne_bot, fun _ _ => Submodule.mem_top, rfl⟩
  obtain ⟨W, hW, hinv, hrank⟩ := Nat.find_spec hP
  refine ⟨W, hW, hinv, fun W' hle hW' hinv' => ?_⟩
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [hrank]
  exact Nat.find_min' hP ⟨W', hW', hinv', rfl⟩

end ToE.FutureSufficient
