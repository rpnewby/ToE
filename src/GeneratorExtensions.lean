import Mathlib
import SixConditions
import NullAndO
import ContinuumBarrier

/-!
# Adding conditions from the generator space: every extension of the six is a size selection

GM's generator space 𝒢 may hold many conditions; the six (O, R, A, C, F, S) are the selection
S_GM that our reality realises. Earlier files classify *dropping* one of the six
(`GeneratorDrops`) and least-burden choices among them. This file asks what happens when a
condition is *added*.

## The formal setting

* A condition in 𝒢 is a predicate `G : System → Prop` that is invariant under isomorphism of
  registration systems (`NullAndO.Iso`: relabel possibilities and marks, keep registrations).
  This is the minimal requirement for a condition to be about registration structure rather
  than about names (`IsoInvariant`). The six conditions are in 𝒢 (`P_iso`, `RAt_iso`, …).
* Optional, stronger: `TrimInvariant G`, invariance under deleting the marks no registration
  ever uses (`NullAndO.used`). `ReentryDerived` shows the six are blind to unused marks, so a
  condition that "speaks only of registrations" should be too. It is a real restriction: "Λ is
  finite" is iso-invariant but not trim-invariant (`finiteMarks_type_iii`). Both variants are
  treated.
* `TailInvariant G`: invariance under discarding an initial stretch of replays (`shift`). The
  six in the form `P` (each from some replay on) are tail-invariant in effect, since `P`
  concerns only the eventual registration.

## What is proved

* `Settled s`: the six from birth, i.e. `Q` with settling replay 0; `settled_iff_always` shows it
  is exactly "all six at every replay". `P_iff_eventually_settled`: a system satisfies the six
  (form `P`) iff some tail of it is settled.
* Finiteness (task 4): `finite_of_P`: every S_GM-model has finitely many possibilities (via
  `ContinuumBarrier.finite_of_RAF`). The mark type Λ need not be finite (`model_infinite_marks`),
  so the cardinal data is `(|Ω| : ℕ, #unused marks : Cardinal)`, `cardData`.
* Classification (task 2): `iso_of_cardData_eq`: two settled systems with the same cardinal data
  are isomorphic; `settled_iso_model`: each is isomorphic to the canonical `model n U`;
  `realised_cardData`: the data that occur are exactly `n ≥ 2` with any cardinal of unused marks.
  For finite Λ the data is the pair `(|Ω|, |Λ| - |Ω|)` (`cardData_finite`).
* Collapse (task 3): `collapse`: every iso-invariant G, on settled systems, is a predicate of
  `cardData`. `collapse_trim`: if G is also trim-invariant, a predicate of `|Ω|` alone.
  `collapse_eventual`: on all S_GM-models (form `P`), an iso-, tail- and trim-invariant G is a
  predicate of `|Ω|`; `collapse_eventual_full`: without trim-invariance, a predicate of the
  cardinal data of a settled tail.
* The transient matters (`transient_not_collapsed`): without tail-invariance the collapse fails on
  `P`-models; "R holds at every replay" separates two `P`-models with identical cardinal data.
  The pre-settling history is extra isomorphism data.
* Types (corollary): an added condition is (i) redundant on settled models, (ii) inconsistent with
  them, or (iii) a selection of sizes. Examples: `finiteΩ_redundant`, `historySeparates_redundant`
  (type i); `traceless_inconsistent`, `notO_inconsistent` (type ii); `carrier5_type_iii`
  (|Ω| = 5, trim-invariant, a selection on |Ω|, not redundant since `carrier_size_not_forced`
  gives |Ω| = 2), `finiteMarks_type_iii` (finite Λ: a selection on the unused cardinal only).
* Other selections (task 5): replacing C by "exactly two marks per possibility" (`C2At`) or R by
  "every used mark carried by exactly two possibilities" (`R2At`) gives model classes that are
  nonempty, satisfy the other five, and are disjoint from S_GM-models, hence share no
  isomorphism type with them (`alt_C2_disjoint`, `alt_R2_disjoint`). These are labelled as other
  possible selections in 𝒢, not as physics.

## Verdict and what stays open

Every iso-invariant extension of S_GM collapses to a selection of cardinal data; if it is also
blind to unused marks and to the transient, to a selection of the single number |Ω| ≥ 2. The
carrier count read as |Ω| = 5 is exactly such a selection (type iii). The `CarrierDistinctions`
count n* = 5 is not a condition on one system at all (it ranges over registrations that fail
conditions), so it lies outside this collapse. Nothing here explains why S_GM rather than
another selection: alternative selections give disjoint, equally coherent model classes, and
which selection is realised is not decided inside 𝒢 by these means.
-/

namespace ToE.GeneratorExtensions

open ToE.SixConditions ToE.NullAndO

/-! ## Isomorphisms -/

def _root_.ToE.NullAndO.Iso.refl' (s : System) : Iso s s := ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ => Iff.rfl⟩

def _root_.ToE.NullAndO.Iso.symm' {s s' : System} (e : Iso s s') : Iso s' s :=
  ⟨e.eΩ.symm, e.eΛ.symm, fun x l t => by rw [e.reg_iff]; simp⟩

def _root_.ToE.NullAndO.Iso.trans' {s₁ s₂ s₃ : System} (e : Iso s₁ s₂) (f : Iso s₂ s₃) : Iso s₁ s₃ :=
  ⟨e.eΩ.trans f.eΩ, e.eΛ.trans f.eΛ, fun x l t => (e.reg_iff x l t).trans (f.reg_iff _ _ t)⟩

theorem _root_.ToE.NullAndO.Iso.reg_symm {s s' : System} (e : Iso s s') (x : s'.Ω) (l : s'.Λ) (t : Nat) :
    s'.reg x l t ↔ s.reg (e.eΩ.symm x) (e.eΛ.symm l) t := by
  rw [e.reg_iff]; simp

/-- A condition in the generator space 𝒢: invariant under isomorphism. -/
def IsoInvariant (G : System → Prop) : Prop :=
  ∀ s s' : System, Nonempty (Iso s s') → (G s → G s')

theorem IsoInvariant.iff {G : System → Prop} (hG : IsoInvariant G) {s s' : System}
    (e : Iso s s') : G s ↔ G s' :=
  ⟨hG s s' ⟨e⟩, hG s' s ⟨e.symm'⟩⟩

/-- Invariance under deleting the marks no registration ever uses. -/
def TrimInvariant (G : System → Prop) : Prop := ∀ s : System, G (used s) ↔ G s

/-- Discard the first `k` replays. -/
def shift (s : System) (k : Nat) : System := ⟨s.Ω, s.Λ, fun x l t => s.reg x l (t + k)⟩

/-- Invariance under discarding an initial stretch of replays. -/
def TailInvariant (G : System → Prop) : Prop := ∀ s k, G (shift s k) ↔ G s

/-! ## The six are in 𝒢 -/

section Transport
variable {s s' : System} (e : Iso s s') (t : Nat)
include e

theorem O_iso (h : CondO s) : CondO s' := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨e.eΩ a, e.eΩ b, fun h' => hab (e.eΩ.injective h')⟩

theorem RAt_iso (h : RAt s t) : RAt s' t := by
  intro x y l hx hy
  rw [e.reg_symm] at hx hy
  exact e.eΩ.symm.injective (h _ _ _ hx hy)

theorem CAt_iso (h : CAt s t) : CAt s' t := by
  intro x l m hl hm
  rw [e.reg_symm] at hl hm
  exact e.eΛ.symm.injective (h _ _ _ hl hm)

theorem FAt_iso (h : FAt s t) : FAt s' t := by
  intro x
  obtain ⟨l, hl⟩ := h (e.eΩ.symm x)
  exact ⟨e.eΛ l, by rw [e.reg_symm]; simpa using hl⟩

theorem SAt_iso (h : SAt s t) : SAt s' t := by
  intro x l hx
  rw [e.reg_symm] at hx ⊢
  exact h _ _ hx

theorem AAt_iso (h : AAt s t) : AAt s' t := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.map e.eΛ, fun x l hx => ?_⟩
  rw [e.reg_symm] at hx
  exact List.mem_map.2 ⟨_, hL _ _ hx, by simp⟩

theorem P_iso (h : P s) : P s' := by
  obtain ⟨hO, ⟨a, hR⟩, ⟨b, hA⟩, ⟨c, hC⟩, ⟨d, hF⟩, ⟨f, hS⟩⟩ := h
  exact ⟨O_iso e hO, ⟨a, fun t ht => RAt_iso e t (hR t ht)⟩, ⟨b, fun t ht => AAt_iso e t (hA t ht)⟩,
    ⟨c, fun t ht => CAt_iso e t (hC t ht)⟩, ⟨d, fun t ht => FAt_iso e t (hF t ht)⟩,
    ⟨f, fun t ht => SAt_iso e t (hS t ht)⟩⟩

end Transport

/-- The six (form `P`) define a condition in 𝒢. -/
theorem P_isoInvariant : IsoInvariant P := fun _ _ ⟨e⟩ h => P_iso e h

/-! ## Settled systems: the six from birth -/

/-- `Q` with settling replay 0: the registration is, at every replay, the graph of one injective
finite-valued κ taking two values. -/
def Settled (s : System) : Prop :=
  ∃ κ : s.Ω → s.Λ,
    (∀ x l t, s.reg x l t ↔ l = κ x) ∧
    (∀ x y, κ x = κ y → x = y) ∧
    (∃ L : List s.Λ, ∀ x, κ x ∈ L) ∧
    (∃ x y, κ x ≠ κ y)

theorem settled_iff_always (s : System) : Settled s ↔
    CondO s ∧ Always (RAt s) ∧ Always (AAt s) ∧ Always (CAt s) ∧ Always (FAt s) ∧
      Always (SAt s) := by
  constructor
  · rintro ⟨κ, hg, hinj, ⟨L, hL⟩, ⟨x, y, hxy⟩⟩
    refine ⟨⟨x, y, fun h => hxy (h ▸ rfl)⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro t a b l ha hb
      exact hinj a b (((hg a l t).1 ha) ▸ ((hg b l t).1 hb))
    · intro t
      exact ⟨L, fun a l ha => ((hg a l t).1 ha) ▸ hL a⟩
    · intro t a l m hl hm
      rw [(hg a l t).1 hl, (hg a m t).1 hm]
    · intro t a
      exact ⟨κ a, (hg a (κ a) t).2 rfl⟩
    · intro t a l ha
      exact (hg a l (t + 1)).2 ((hg a l t).1 ha)
  · rintro ⟨⟨a, b, hab⟩, hR, hA, hC, hF, hS⟩
    · obtain ⟨L, hL⟩ := hA 0
      choose κ hκ using hF 0
      have hall : ∀ t x, s.reg x (κ x) t := by
        intro t
        induction t with
        | zero => exact hκ
        | succ t ih => exact fun x => hS t x _ (ih x)
      have hinj : ∀ x y, κ x = κ y → x = y := fun x y h =>
        hR 0 x y (κ x) (hκ x) (h ▸ hκ y)
      exact ⟨κ, fun x l t => ⟨fun h => hC t x l (κ x) h (hall t x), fun h => h ▸ hall t x⟩,
        hinj, ⟨L, fun x => hL x (κ x) (hκ x)⟩, ⟨a, b, fun h => hab (hinj a b h)⟩⟩

theorem settled_imp_P (s : System) (h : Settled s) : P s := by
  obtain ⟨hO, hR, hA, hC, hF, hS⟩ := (settled_iff_always s).1 h
  exact ⟨hO, ⟨0, fun t _ => hR t⟩, ⟨0, fun t _ => hA t⟩, ⟨0, fun t _ => hC t⟩,
    ⟨0, fun t _ => hF t⟩, ⟨0, fun t _ => hS t⟩⟩

/-- A system satisfies the six (form `P`) exactly when some tail of it is settled. -/
theorem P_iff_eventually_settled (s : System) : P s ↔ ∃ N, Settled (shift s N) := by
  rw [P_iff_Q]
  constructor
  · rintro ⟨N, κ, hg, hinj, hL, hxy⟩
    exact ⟨N, κ, fun x l t => hg (t + N) (Nat.le_add_left N t) x l, hinj, hL, hxy⟩
  · rintro ⟨N, κ, hg, hinj, hL, hxy⟩
    refine ⟨N, κ, fun t ht x l => ?_, hinj, hL, hxy⟩
    have := hg x l (t - N)
    simp only [shift] at this
    rwa [Nat.sub_add_cancel ht] at this

/-! ## Finiteness: every S_GM-model has finitely many possibilities -/

theorem finite_of_P (s : System) (h : P s) : Finite s.Ω := by
  obtain ⟨_, ⟨a, hR⟩, ⟨b, hA⟩, -, ⟨d, hF⟩, -⟩ := h
  exact ToE.ContinuumBarrier.finite_of_RAF s (a + b + d) (hR _ (by omega)) (hA _ (by omega))
    (hF _ (by omega))

theorem finite_of_settled (s : System) (h : Settled s) : Finite s.Ω :=
  finite_of_P s (settled_imp_P s h)

theorem two_le_card_of_P (s : System) (h : P s) : 2 ≤ Nat.card s.Ω := by
  have := finite_of_P s h
  obtain ⟨a, b, hab⟩ := h.1
  have : Nontrivial s.Ω := ⟨⟨a, b, hab⟩⟩
  exact Finite.one_lt_card_iff_nontrivial.2 this

/-! ## Cardinal data and the classification -/

/-- A mark is issued if some possibility carries it at some replay. -/
def Issued (s : System) (l : s.Λ) : Prop := ∃ x t, s.reg x l t

/-- The marks no registration ever uses. -/
def Unused (s : System) : Type := {l : s.Λ // ¬ Issued s l}

/-- Cardinal data: number of possibilities, cardinal of unused marks. -/
noncomputable def cardData (s : System) : ℕ × Cardinal.{0} :=
  (Nat.card s.Ω, Cardinal.mk (Unused s))

/-- The canonical settled system with `n` possibilities and unused marks `U`. -/
def model (n : ℕ) (U : Type) : System := ⟨Fin n, Fin n ⊕ U, fun x l _ => l = Sum.inl x⟩

theorem settled_model (n : ℕ) (hn : 2 ≤ n) (U : Type) : Settled (model n U) := by
  refine ⟨Sum.inl, fun _ _ _ => Iff.rfl, fun x y h => Sum.inl_injective h,
    ⟨(List.finRange n).map Sum.inl, fun x => List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩⟩,
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => ?_⟩⟩
  have := congrArg Fin.val (Sum.inl_injective h)
  simp at this

/-- Every settled system is isomorphic to the canonical model of its cardinal data. -/
noncomputable def settledIsoModel (s : System) (hs : Settled s) :
    Iso s (model (Nat.card s.Ω) (Unused s)) := by
  classical
  have hs' := hs
  choose κ hg hinj _ _ using hs'
  have := finite_of_settled s hs
  have hp : ∀ l, Issued s l ↔ l ∈ Set.range κ := by
    intro l
    constructor
    · rintro ⟨x, t, h⟩; exact ⟨x, ((hg x l t).1 h).symm⟩
    · rintro ⟨x, rfl⟩; exact ⟨x, 0, (hg x _ 0).2 rfl⟩
  let eΩ : s.Ω ≃ Fin (Nat.card s.Ω) := Finite.equivFinOfCardEq rfl
  let eI : {l // Issued s l} ≃ s.Ω :=
    (Equiv.subtypeEquivRight hp).trans (Equiv.ofInjective κ (fun a b h => hinj a b h)).symm
  let eΛ : s.Λ ≃ Fin (Nat.card s.Ω) ⊕ Unused s :=
    (Equiv.sumCompl (Issued s)).symm.trans (Equiv.sumCongr (eI.trans eΩ) (Equiv.refl _))
  have hk : ∀ x, eΛ (κ x) = Sum.inl (eΩ x) := by
    intro x
    have hx : Issued s (κ x) := (hp _).2 ⟨x, rfl⟩
    have h1 : eI ⟨κ x, hx⟩ = x := by
      show (Equiv.ofInjective κ (fun a b h => hinj a b h)).symm ⟨κ x, _⟩ = x
      exact Equiv.ofInjective_symm_apply (fun a b h => hinj a b h) x
    simp only [eΛ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx]
    show Sum.inl (eΩ (eI ⟨κ x, hx⟩)) = _
    rw [h1]
  refine ⟨eΩ, eΛ, fun x l t => ?_⟩
  show s.reg x l t ↔ eΛ l = Sum.inl (eΩ x)
  rw [hg, ← hk, eΛ.apply_eq_iff_eq]

theorem settled_iso_model (s : System) (hs : Settled s) :
    Nonempty (Iso s (model (Nat.card s.Ω) (Unused s))) := ⟨settledIsoModel s hs⟩

def modelIso {a b : ℕ} (h : a = b) {U U' : Type} (e : U ≃ U') : Iso (model a U) (model b U') :=
  ⟨finCongr h, Equiv.sumCongr (finCongr h) e, fun x l t => by
    cases l with
    | inl y =>
      show Sum.inl y = Sum.inl x ↔ Sum.inl (finCongr h y) = Sum.inl (finCongr h x)
      exact ⟨fun h' => by cases Sum.inl_injective h'; rfl,
        fun h' => by cases (finCongr h).injective (Sum.inl_injective h'); rfl⟩
    | inr u =>
      show Sum.inr u = Sum.inl x ↔ Sum.inr (e u) = Sum.inl (finCongr h x)
      simp⟩

/-- **Classification.** Two settled systems with the same cardinal data are isomorphic. -/
theorem iso_of_cardData_eq (s s' : System) (hs : Settled s) (hs' : Settled s')
    (h : cardData s = cardData s') : Nonempty (Iso s s') := by
  simp only [cardData, Prod.mk.injEq] at h
  obtain ⟨hn, hU⟩ := h
  obtain ⟨eU⟩ := Cardinal.eq.1 hU
  exact ⟨(settledIsoModel s hs).trans' ((modelIso hn eU).trans' (settledIsoModel s' hs').symm')⟩

theorem cardData_iso {s s' : System} (e : Iso s s') : cardData s = cardData s' := by
  have hI : ∀ l, Issued s l ↔ Issued s' (e.eΛ l) := by
    intro l
    constructor
    · rintro ⟨x, t, h⟩; exact ⟨e.eΩ x, t, (e.reg_iff x l t).1 h⟩
    · rintro ⟨x, t, h⟩
      refine ⟨e.eΩ.symm x, t, (e.reg_iff _ _ t).2 ?_⟩
      simpa using h
  simp only [cardData, Prod.mk.injEq]
  refine ⟨Nat.card_congr e.eΩ, Cardinal.mk_congr ?_⟩
  exact e.eΛ.subtypeEquiv (fun l => not_congr (hI l))

def unusedModelEquiv (n : ℕ) (U : Type) : Unused (model n U) ≃ U where
  toFun l := match l with
    | ⟨Sum.inl a, h⟩ => (h ⟨a, 0, rfl⟩).elim
    | ⟨Sum.inr u, _⟩ => u
  invFun u := ⟨Sum.inr u, fun ⟨_, _, h⟩ => Sum.inr_ne_inl h⟩
  left_inv l := by
    rcases l with ⟨(a | u), h⟩
    · exact (h ⟨a, 0, rfl⟩).elim
    · rfl
  right_inv _ := rfl

theorem cardData_model (n : ℕ) (U : Type) : cardData (model n U) = (n, Cardinal.mk U) := by
  simp only [cardData, Prod.mk.injEq]
  exact ⟨by simp [model], Cardinal.mk_congr (unusedModelEquiv n U)⟩

/-- The cardinal data that occur on settled systems: exactly `n ≥ 2`, any unused cardinal. -/
theorem realised_cardData (d : ℕ × Cardinal.{0}) :
    (∃ s, Settled s ∧ cardData s = d) ↔ 2 ≤ d.1 := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact two_le_card_of_P s (settled_imp_P s hs)
  · intro h
    refine ⟨model d.1 d.2.out, settled_model _ h _, ?_⟩
    rw [cardData_model, Cardinal.mk_out]

/-- For finite Λ the cardinal data is the pair `(|Ω|, |Λ| - |Ω|)`. -/
theorem cardData_finite (s : System) (hs : Settled s) [Finite s.Λ] :
    cardData s = (Nat.card s.Ω, ((Nat.card s.Λ - Nat.card s.Ω : ℕ) : Cardinal)) := by
  classical
  obtain ⟨e⟩ := settled_iso_model s hs
  rw [cardData_iso e, cardData_model]
  have h1 : Nat.card s.Λ = Nat.card (Fin (Nat.card s.Ω) ⊕ Unused s) := Nat.card_congr e.eΛ
  have : Finite (Unused s) := Subtype.finite
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at h1
  simp only [Prod.mk.injEq, true_and]
  rw [h1, Nat.add_sub_cancel_left, Nat.cast_card]

/-! ## The collapse -/

/-- **Collapse.** Every condition in 𝒢, on settled systems, is a predicate of cardinal data. -/
theorem collapse (G : System → Prop) (hG : IsoInvariant G) :
    ∃ p : ℕ × Cardinal.{0} → Prop, ∀ s, Settled s → (G s ↔ p (cardData s)) := by
  refine ⟨fun d => ∃ s', Settled s' ∧ cardData s' = d ∧ G s', fun s hs => ⟨?_, ?_⟩⟩
  · exact fun h => ⟨s, hs, rfl, h⟩
  · rintro ⟨s', hs', hd, h⟩
    obtain ⟨e⟩ := iso_of_cardData_eq s' s hs' hs hd
    exact hG s' s ⟨e⟩ h

theorem settled_used (s : System) (hs : Settled s) : Settled (used s) := by
  classical
  have := finite_of_settled s hs
  have := Fintype.ofFinite s.Ω
  obtain ⟨κ, hg, hinj, -, ⟨a, b, hab⟩⟩ := hs
  let κ' : s.Ω → (used s).Λ := fun x => ⟨κ x, x, 0, (hg x _ 0).2 rfl⟩
  refine ⟨κ', fun x l t => ?_, fun x y h => hinj x y (congrArg Subtype.val h),
    ⟨(Finset.univ.toList).map κ', fun x => List.mem_map.2 ⟨x, by simp, rfl⟩⟩,
    ⟨a, b, fun h => hab (congrArg Subtype.val h)⟩⟩
  show s.reg x l.1 t ↔ l = κ' x
  rw [hg, Subtype.ext_iff]

theorem cardData_used (s : System) : (cardData (used s)).2 = 0 := by
  have : IsEmpty (Unused (used s)) := ⟨fun l => l.2 (by
    obtain ⟨x, t, h⟩ := l.1.2
    exact ⟨x, t, h⟩)⟩
  exact Cardinal.mk_eq_zero _

/-- **Collapse, trim-invariant variant.** A condition in 𝒢 blind to unused marks is, on settled
systems, a predicate of `|Ω|` alone. -/
theorem collapse_trim (G : System → Prop) (hG : IsoInvariant G) (hT : TrimInvariant G) :
    ∃ p : ℕ → Prop, ∀ s, Settled s → (G s ↔ p (Nat.card s.Ω)) := by
  refine ⟨fun n => ∃ s', Settled s' ∧ Nat.card s'.Ω = n ∧ G s', fun s hs => ⟨?_, ?_⟩⟩
  · exact fun h => ⟨s, hs, rfl, h⟩
  · rintro ⟨s', hs', hn, h⟩
    have hd : cardData (used s') = cardData (used s) := by
      ext
      · exact hn
      · rw [cardData_used, cardData_used]
    obtain ⟨e⟩ := iso_of_cardData_eq _ _ (settled_used s' hs') (settled_used s hs) hd
    exact (hT s).1 (hG _ _ ⟨e⟩ ((hT s').2 h))

/-- **Collapse on all S_GM-models.** An iso-, tail- and trim-invariant condition is, on every
system satisfying the six (form `P`), a predicate of `|Ω|`. -/
theorem collapse_eventual (G : System → Prop) (hG : IsoInvariant G) (hT : TrimInvariant G)
    (hTail : TailInvariant G) :
    ∃ p : ℕ → Prop, ∀ s, P s → (G s ↔ p (Nat.card s.Ω)) := by
  obtain ⟨p, hp⟩ := collapse_trim G hG hT
  refine ⟨p, fun s hs => ?_⟩
  obtain ⟨N, hN⟩ := (P_iff_eventually_settled s).1 hs
  rw [← hTail s N]
  exact hp _ hN

/-- Without trim-invariance: a predicate of the cardinal data of any settled tail. -/
theorem collapse_eventual_full (G : System → Prop) (hG : IsoInvariant G)
    (hTail : TailInvariant G) :
    ∃ p : ℕ × Cardinal.{0} → Prop, ∀ s N, Settled (shift s N) →
      (G s ↔ p (cardData (shift s N))) := by
  obtain ⟨p, hp⟩ := collapse G hG
  exact ⟨p, fun s N hN => (hTail s N).symm.trans (hp _ hN)⟩

/-! ## The transient is extra data -/

/-- Same eventual registration as `birthWobble`, settled from birth. -/
abbrev calm : System where
  Ω := Bool
  Λ := Nat
  reg x l _ := l = (if x then 1 else 0)

theorem issued_birthWobble (l : Nat) : Issued birthWobble l ↔ (l = 0 ∨ l = 1) := by
  constructor
  · rintro ⟨x, t, h⟩
    simp only at h
    split_ifs at h <;> cases x <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨false, 1, by simp⟩
    · exact ⟨true, 1, by simp⟩

theorem issued_calm (l : Nat) : Issued calm l ↔ (l = 0 ∨ l = 1) := by
  constructor
  · rintro ⟨x, t, h⟩
    simp only at h
    cases x <;> simp_all
  · rintro (rfl | rfl)
    · exact ⟨false, 0, by simp⟩
    · exact ⟨true, 0, by simp⟩

theorem cardData_wobble_calm : cardData birthWobble = cardData calm := by
  refine Prod.ext rfl (Cardinal.mk_congr (Equiv.subtypeEquivRight fun l => ?_))
  rw [issued_birthWobble, issued_calm]

theorem always_R_isoInvariant : IsoInvariant (fun s => Always (RAt s)) :=
  fun _ _ ⟨e⟩ h t => RAt_iso e t (h t)

/-- **The transient is not collapsed.** "R at every replay" is in 𝒢, but on `P`-models it is
not a predicate of cardinal data (nor of |Ω|): `birthWobble` and `calm` share both. -/
theorem transient_not_collapsed :
    P birthWobble ∧ P calm ∧ cardData birthWobble = cardData calm ∧
      ¬ Always (RAt birthWobble) ∧ Always (RAt calm) ∧
      ¬ ∃ p : ℕ × Cardinal.{0} → Prop, ∀ s, P s → (Always (RAt s) ↔ p (cardData s)) := by
  have hP1 : P birthWobble := Q_imp_P _ Q_birthWobble
  have hcs : Settled calm := ⟨fun x => if x then 1 else 0, fun _ _ _ => Iff.rfl,
    fun x y h => by cases x <;> cases y <;> simp_all, ⟨[0, 1], fun x => by cases x <;> simp⟩,
    ⟨false, true, by simp⟩⟩
  have hR1 : ¬ Always (RAt birthWobble) := fun h => birthWobble_fails_at_birth.1 (h 0)
  have hR2 : Always (RAt calm) := ((settled_iff_always calm).1 hcs).2.1
  refine ⟨hP1, settled_imp_P _ hcs, cardData_wobble_calm, hR1, hR2, ?_⟩
  rintro ⟨p, hp⟩
  apply hR1
  rw [hp _ hP1, cardData_wobble_calm]
  exact (hp _ (settled_imp_P _ hcs)).1 hR2

/-! ## The three types, with examples -/

/-- Type (i), redundant: finitely many possibilities. -/
theorem finiteΩ_redundant :
    IsoInvariant (fun s => Finite s.Ω) ∧ ∀ s, P s → Finite s.Ω :=
  ⟨fun _ _ ⟨e⟩ h => @Finite.of_equiv _ _ h e.eΩ, finite_of_P⟩

/-- Type (i), redundant: separation by whole history. -/
theorem historySeparates_redundant :
    IsoInvariant ToE.ContinuumBarrier.HistorySeparates ∧
      ∀ s, Settled s → ToE.ContinuumBarrier.HistorySeparates s := by
  refine ⟨fun s s' ⟨e⟩ h x y hxy => e.eΩ.symm.injective (h _ _ fun t l => ?_), ?_⟩
  · have := hxy t (e.eΛ l)
    rw [e.reg_symm, e.reg_symm] at this
    simpa using this
  · intro s hs x y hxy
    obtain ⟨hO, hR, -, -, hF, -⟩ := (settled_iff_always s).1 hs
    obtain ⟨l, hl⟩ := hF 0 x
    exact hR 0 x y l hl ((hxy 0 l).1 hl)

/-- Type (ii), inconsistent: some possibility never registered. -/
theorem traceless_inconsistent :
    IsoInvariant ToE.GeneratorDrops.Traceless ∧
      ∀ s, P s → ¬ ToE.GeneratorDrops.Traceless s := by
  refine ⟨fun s s' ⟨e⟩ ⟨x, hx⟩ => ⟨e.eΩ x, fun l t h => hx (e.eΛ.symm l) t ?_⟩, ?_⟩
  · rw [e.reg_iff]; simpa using h
  · rintro s ⟨-, -, -, -, ⟨d, hF⟩, -⟩ ⟨x, hx⟩
    obtain ⟨l, hl⟩ := hF d le_rfl x
    exact hx l d hl

/-- Type (ii), inconsistent: the negation of O. -/
theorem notO_inconsistent :
    IsoInvariant (fun s => ¬ CondO s) ∧ ∀ s, P s → ¬ ¬ CondO s :=
  ⟨fun _ _ ⟨e⟩ h h' => h (O_iso e.symm' h'), fun _ h h' => h' h.1⟩

theorem settled_canon (n : ℕ) (h : 2 ≤ n) : Settled (canon n) :=
  ⟨id, fun _ _ _ => Iff.rfl, fun _ _ h => h, ⟨List.finRange n, List.mem_finRange⟩,
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun e => by simpa using congrArg Fin.val e⟩⟩

/-- Type (iii): the carrier count read as |Ω| = 5. It is in 𝒢, blind to unused marks and to
the transient, and a proper selection of sizes: not redundant (|Ω| = 2 occurs, as in
`carrier_size_not_forced`), not inconsistent (|Ω| = 5 occurs). -/
theorem carrier5_type_iii :
    IsoInvariant (fun s => Nat.card s.Ω = 5) ∧ TrimInvariant (fun s => Nat.card s.Ω = 5) ∧
      TailInvariant (fun s => Nat.card s.Ω = 5) ∧
      (∃ s, Settled s ∧ Nat.card s.Ω ≠ 5) ∧ (∃ s, Settled s ∧ Nat.card s.Ω = 5) := by
  refine ⟨fun _ _ ⟨e⟩ h => (Nat.card_congr e.eΩ).symm.trans h, fun _ => Iff.rfl,
    fun _ _ => Iff.rfl, ⟨canon 2, settled_canon 2 le_rfl, by simp⟩,
    ⟨canon 5, settled_canon 5 (by norm_num), by simp⟩⟩

/-- A settled system with infinitely many marks: Λ is not forced finite. -/
theorem model_infinite_marks : Settled (model 2 ℕ) ∧ ¬ Finite (model 2 ℕ).Λ := by
  refine ⟨settled_model 2 le_rfl ℕ, fun h => ?_⟩
  have : Finite ℕ := @Finite.of_injective _ (Fin 2 ⊕ ℕ) h Sum.inr Sum.inr_injective
  exact not_finite ℕ

/-- Type (iii) on the unused-marks cardinal only: Λ finite. It is in 𝒢 but not trim-invariant,
and on settled systems with |Ω| = 2 it selects by the unused cardinal. -/
theorem finiteMarks_type_iii :
    IsoInvariant (fun s => Finite s.Λ) ∧ ¬ TrimInvariant (fun s => Finite s.Λ) ∧
      Settled (model 2 Empty) ∧ Finite (model 2 Empty).Λ ∧
      Settled (model 2 ℕ) ∧ ¬ Finite (model 2 ℕ).Λ := by
  refine ⟨fun _ _ ⟨e⟩ h => @Finite.of_equiv _ _ h e.eΛ, fun hT => ?_, settled_model 2 le_rfl _,
    (inferInstance : Finite (Fin 2 ⊕ Empty)), model_infinite_marks.1, model_infinite_marks.2⟩
  apply model_infinite_marks.2
  apply (hT (model 2 ℕ)).1
  have := finite_of_settled _ (settled_model 2 le_rfl ℕ)
  obtain ⟨κ, hg, -, -, -⟩ := settled_used _ (settled_model 2 le_rfl ℕ)
  refine Finite.of_surjective κ fun l => ?_
  obtain ⟨x, t, h⟩ := l.2
  exact ⟨x, ((hg x l t).1 h).symm⟩

/-! ## Other selections -/

/-- Exactly two marks per possibility (replaces C). -/
def C2At (s : System) (t : Nat) : Prop :=
  ∀ x, ∃ l m, l ≠ m ∧ ∀ k, s.reg x k t ↔ (k = l ∨ k = m)

/-- The selection with C replaced by `C2At`. -/
def PC2 (s : System) : Prop :=
  CondO s ∧ Eventually (RAt s) ∧ Eventually (AAt s) ∧ Eventually (C2At s) ∧
    Eventually (FAt s) ∧ Eventually (SAt s)

theorem PC2_mC : PC2 mC := by
  obtain ⟨hO, hR, hA, -, hF, hS, -⟩ := independence_C
  refine ⟨hO, ⟨0, fun t _ => hR t⟩, ⟨0, fun t _ => hA t⟩, ⟨0, fun t _ x => ?_⟩,
    ⟨0, fun t _ => hF t⟩, ⟨0, fun t _ => hS t⟩⟩
  cases x
  · exact ⟨0, 1, by decide, fun k => by simp [mC]⟩
  · exact ⟨2, 3, by decide, fun k => by simp [mC]⟩

/-- **Other selection, C → two marks.** Nonempty, satisfies the other five, disjoint from
S_GM-models, so no S_GM-model is isomorphic to one of its models. -/
theorem alt_C2_disjoint :
    PC2 mC ∧ (∀ s, PC2 s → ¬ P s) ∧
      ∀ s s', PC2 s → P s' → IsEmpty (Iso s s') := by
  have hd : ∀ s, PC2 s → ¬ P s := by
    rintro s ⟨⟨a, -, -⟩, -, -, ⟨N, h2⟩, -, -⟩ ⟨-, -, -, ⟨M, hC⟩, -, -⟩
    obtain ⟨l, m, hlm, hk⟩ := h2 (N + M) (by omega) a
    exact hlm (hC (N + M) (by omega) a l m ((hk l).2 (Or.inl rfl)) ((hk m).2 (Or.inr rfl)))
  exact ⟨PC2_mC, hd, fun s s' hs hs' => ⟨fun e => hd s hs (P_iso e.symm' hs')⟩⟩

/-- Every used mark carried by exactly two possibilities (replaces R). -/
def R2At (s : System) (t : Nat) : Prop :=
  ∀ l, (∃ x, s.reg x l t) → ∃ x y, x ≠ y ∧ ∀ z, s.reg z l t ↔ (z = x ∨ z = y)

def PR2 (s : System) : Prop :=
  CondO s ∧ Eventually (R2At s) ∧ Eventually (AAt s) ∧ Eventually (CAt s) ∧
    Eventually (FAt s) ∧ Eventually (SAt s)

/-- Four possibilities in two pairs, each pair sharing a mark. -/
abbrev pairs : System where
  Ω := Bool × Bool
  Λ := Bool
  reg z l _ := l = z.1

theorem PR2_pairs : PR2 pairs := by
  refine ⟨⟨(false, false), (true, false), by decide⟩, ⟨0, fun t _ l _ => ?_⟩,
    ⟨0, fun t _ => ⟨[false, true], fun _ l _ => by cases l <;> simp⟩⟩,
    ⟨0, fun t _ x l m hl hm => hl.trans hm.symm⟩, ⟨0, fun t _ x => ⟨x.1, rfl⟩⟩,
    ⟨0, fun t _ _ _ h => h⟩⟩
  refine ⟨(l, false), (l, true), by simp, fun ⟨a, b⟩ => ?_⟩
  cases a <;> cases b <;> cases l <;> simp

/-- **Other selection, R → pairs.** Nonempty, satisfies the other five, disjoint from
S_GM-models. -/
theorem alt_R2_disjoint :
    PR2 pairs ∧ (∀ s, PR2 s → ¬ P s) ∧
      ∀ s s', PR2 s → P s' → IsEmpty (Iso s s') := by
  have hd : ∀ s, PR2 s → ¬ P s := by
    rintro s ⟨⟨a, -, -⟩, ⟨N, h2⟩, -, -, ⟨K, hF⟩, -⟩ ⟨-, ⟨M, hR⟩, -, -, -, -⟩
    obtain ⟨l, hl⟩ := hF (N + M + K) (by omega) a
    obtain ⟨x, y, hxy, hz⟩ := h2 (N + M + K) (by omega) l ⟨a, hl⟩
    exact hxy (hR (N + M + K) (by omega) x y l ((hz x).2 (Or.inl rfl)) ((hz y).2 (Or.inr rfl)))
  exact ⟨PR2_pairs, hd, fun s s' hs hs' => ⟨fun e => hd s hs (P_iso e.symm' hs')⟩⟩

end ToE.GeneratorExtensions
