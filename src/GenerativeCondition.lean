import Mathlib
import SixConditions
import NullAndO
import GeneratorExtensions
import ConditionNeighbourhood

/-!
# Generative conditions: what one is, and how many there are (GCPU-01, GCPU-09)

Workstreams GCPU-01 (definition) and GCPU-09 (cardinality) of the Generative Conditions and
Possible Universes programme.

## The definition (GCPU-01)

A *registration system* (`SixConditions.System`) is a type Ω of possibilities, a type Λ of
marks and a relation `reg x l t`, "at replay t, possibility x carries mark l". Ω and Λ live in
`Type` (universe 0), so the class of systems is pinned at `Type 1`.

A *generative condition* is a predicate on systems that is invariant under isomorphism
(`NullAndO.Iso`: relabel possibilities and marks, keep the registration). This is the
generator space 𝒢 of `GeneratorExtensions` (`IsoInvariant`). The definition mentions no
space, no metric, no matter, no energy, no law and no particular condition set; in particular
it does not mention our universe or the six.

What is proved about the definition:

* `Cond`, the generative conditions, is order-isomorphic to the predicates on isomorphism
  classes (`condOrderIso`), hence a complete Boolean algebra; directly, arbitrary
  conjunctions, disjunctions and negations of generative conditions are generative
  (`isoInvariant_sInf`, `isoInvariant_sSup`, `isoInvariant_compl`, `isoInvariant_top`,
  `isoInvariant_bot`).
* The six are elements: O and each "eventually X" (`condO_mem`, `eventually_R_mem`, …),
  their conjunction P (`P_mem`), and every condition set of the neighbourhood of the six
  (`spec_mem`, citing `ConditionNeighbourhood.sat_isoInvariant`).

What the definition presupposes. The only structure beyond "two kinds of thing and a
relation" is the replay index ℕ. We ask whether ℕ smuggles in time.

* `ISystem I`: systems over an arbitrary index type `I`. The at-replay forms of R, A, C, F are
  *pointwise*: reindexing a system along any map `f : J → I` reindexes them
  (`RI_comap`, `AI_comap`, `CI_comap`, `FI_comap`), and O does not look at the index at all
  (`OI_comap`). "Always X" for a pointwise X is invariant under every surjective reindexing
  (`always_comap_surj`). These conditions use no structure on the index: not order, not
  successor, not metric.
* S (persistence) uses one more piece of structure, a successor map: it is reindexed only by
  maps commuting with successor (`SI_comap`).
* "Eventually" uses a preorder (`EvI`). On ℕ it uses less: `eventually_iff_cofinite` shows
  that "from some replay on" is exactly "at all but finitely many replays", the cofinite
  filter, which is invariant under every permutation of the replays (`eventually_perm`).
* The conjunction P uses no order at all on ℕ: `P_iff_Qcof` characterises it by the cofinite
  filter, and `P_reindex_perm` proves P invariant under every permutation of the replays. But
  the separate condition "eventually S" is not (`eventuallyS_not_perm_invariant`): order enters
  the individual condition S and is lost in the conjunction.
* Over a general index, the equivalence of the six with a retained finite count holds when the
  index is a directed preorder with an inflationary successor from which every later index is
  reached in finitely many steps (`PI_imp_QI`, `QI_imp_PI`). A well-order is not enough: on
  ω² = ℕ ×ₗ ℕ, all six hold at every index but no retained count exists (`omega2_PI`,
  `omega2_not_QI`, `omega2_wellFounded`, `omega2_not_reach`).

Stated presuppositions. The definition presupposes two types (possibilities, marks), a
binary-plus-index relation, a countably infinite discrete set of replays, and for the six,
either a successor structure (for S taken alone) or only the cofinite filter (for their
conjunction). It does not presuppose space, a metric, duration, matter, energy, conventional
laws, or our universe. Whether "replay" is *time* is a reading, not a theorem: what is proved
is that the formal content used is discreteness plus (for S) a successor, and that the
conjunction of the six is blind even to the ordering of replays.

## Cardinality (GCPU-09)

* Countable systems up to isomorphism: exactly continuum many (`card_countableClasses`). Upper
  bound by coding a countable system as a triple of subsets of ℕ, ℕ, ℕ³
  (`countableClasses_subset_range`); lower bound by encoding a subset of ℕ as the replays at
  which a one-point system is registered (`unarySys_injective`).
* Conditions on countable systems (iso-invariant, supported on countable systems):
  exactly 2^𝔠 (`card_countableCond`). The full condition space has cardinality 2^#(iso classes)
  (`card_cond`), at least 2^𝔠 (`two_pow_continuum_le_card_cond`), hence uncountable
  (`cond_uncountable`).
* The finitary fragment: finite Boolean combinations of any countable base family of
  conditions form a countable set (`finitary_countable`), so they miss almost all generative
  conditions (`finitary_ne_all`). The six (form P) are *not* finitary over the at-replay base
  (O, R_t, A_t, C_t, F_t, S_t): `P_not_finitary`. "Eventually" is an infinitary operation.
* The six generate a finite Boolean algebra: at most 2^64 conditions (`sixAlgebra_finite`,
  `sixAlgebra_card_le`); the 64 conjunction subsets give at most 64 conditions
  (`sixSubsets_card_le`). Whether all 2^64 are distinct is not settled here (it needs all 64
  truth profiles of the six to be realised; that is the subject of the separate 64-subsets
  workstream).

Classification: the condition space is uncountable (≥ 2^𝔠); a finitary fragment over a
countable base is countable; the six generate a finite Boolean algebra (≤ 2^64 elements).

No premise is adopted. Nothing here asserts that any consistent condition has a non-trivial or
unique model.
-/

namespace ToE.GenerativeCondition

open ToE.SixConditions ToE.NullAndO ToE.GeneratorExtensions
open Cardinal

/-! ## 1. Generative conditions form a complete Boolean algebra -/

/-- A generative condition: an isomorphism-invariant predicate on registration systems. -/
abbrev Cond : Type 1 := {G : System → Prop // IsoInvariant G}

theorem isoInvariant_top : IsoInvariant (fun _ => True) := fun _ _ _ h => h

theorem isoInvariant_bot : IsoInvariant (fun _ => False) := fun _ _ _ h => h

theorem isoInvariant_compl {G : System → Prop} (hG : IsoInvariant G) :
    IsoInvariant (fun s => ¬ G s) :=
  fun _ _ ⟨e⟩ h h' => h ((hG.iff e).2 h')

/-- Arbitrary conjunctions of generative conditions are generative. -/
theorem isoInvariant_sInf (F : Set (System → Prop)) (hF : ∀ G ∈ F, IsoInvariant G) :
    IsoInvariant (sInf F) := by
  intro s s' he h
  simp only [sInf_apply, iInf_Prop_eq, Subtype.forall] at h ⊢
  intro G hG
  exact hF G hG s s' he (h G hG)

/-- Arbitrary disjunctions of generative conditions are generative. -/
theorem isoInvariant_sSup (F : Set (System → Prop)) (hF : ∀ G ∈ F, IsoInvariant G) :
    IsoInvariant (sSup F) := by
  intro s s' he h
  simp only [sSup_apply, iSup_Prop_eq, Subtype.exists] at h ⊢
  obtain ⟨G, hG, h⟩ := h
  exact ⟨G, hG, hF G hG s s' he h⟩

theorem isoInvariant_compl' {G : System → Prop} (hG : IsoInvariant G) : IsoInvariant Gᶜ :=
  isoInvariant_compl hG

/-- Isomorphism of systems as a setoid. -/
def isoSetoid : Setoid System where
  r s s' := Nonempty (Iso s s')
  iseqv := ⟨fun s => ⟨Iso.refl' s⟩, fun ⟨e⟩ => ⟨e.symm'⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans' f⟩⟩

/-- Isomorphism classes of registration systems. -/
abbrev IsoClass : Type 1 := Quotient isoSetoid

/-- The class of a system. -/
abbrev cls (s : System) : IsoClass := Quotient.mk isoSetoid s

theorem cls_eq_iff (s s' : System) : cls s = cls s' ↔ Nonempty (Iso s s') :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

def toClassPred (G : Cond) : IsoClass → Prop :=
  Quotient.lift G.1 (fun _ _ (h : Nonempty (Iso _ _)) => propext (G.2.iff h.some))

def ofClassPred (p : IsoClass → Prop) : Cond :=
  ⟨fun s => p (cls s), fun s s' h hs => by
    show p (cls s'); rw [← (cls_eq_iff s s').2 h]; exact hs⟩

/-- Generative conditions are exactly predicates on isomorphism classes. -/
def condEquiv : Cond ≃ (IsoClass → Prop) where
  toFun := toClassPred
  invFun := ofClassPred
  left_inv _ := rfl
  right_inv _ := funext fun c => Quotient.inductionOn c fun _ => rfl

/-- **GCPU-01, algebra.** The generative conditions, ordered by implication, are
order-isomorphic to the complete Boolean algebra of predicates on isomorphism classes. -/
def condOrderIso : Cond ≃o (IsoClass → Prop) where
  toEquiv := condEquiv
  map_rel_iff' := by
    intro G H
    constructor
    · intro h s hs
      exact h (cls s) hs
    · intro h c
      induction c using Quotient.inductionOn with
      | h s => exact h s

/-- The target of `condOrderIso` is a complete Boolean algebra. -/
instance : CompleteBooleanAlgebra (IsoClass → Prop) := inferInstance

/-! ## 2. The six are generative conditions -/

theorem condO_mem : IsoInvariant CondO := fun _ _ ⟨e⟩ h => O_iso e h

theorem isoInvariant_eventually (c : (s : System) → ℕ → Prop)
    (hc : ∀ s s', Iso s s' → ∀ t, c s t → c s' t) :
    IsoInvariant (fun s => Eventually (c s)) :=
  fun s s' ⟨e⟩ ⟨N, hN⟩ => ⟨N, fun t ht => hc s s' e t (hN t ht)⟩

theorem eventually_R_mem : IsoInvariant (fun s => Eventually (RAt s)) :=
  isoInvariant_eventually _ fun _ _ e t => RAt_iso e t

theorem eventually_A_mem : IsoInvariant (fun s => Eventually (AAt s)) :=
  isoInvariant_eventually _ fun _ _ e t => AAt_iso e t

theorem eventually_C_mem : IsoInvariant (fun s => Eventually (CAt s)) :=
  isoInvariant_eventually _ fun _ _ e t => CAt_iso e t

theorem eventually_F_mem : IsoInvariant (fun s => Eventually (FAt s)) :=
  isoInvariant_eventually _ fun _ _ e t => FAt_iso e t

theorem eventually_S_mem : IsoInvariant (fun s => Eventually (SAt s)) :=
  isoInvariant_eventually _ fun _ _ e t => SAt_iso e t

/-- The conjunction of the six (form P): `GeneratorExtensions.P_isoInvariant`. -/
theorem P_mem : IsoInvariant P := P_isoInvariant

/-- Every condition set in the neighbourhood of the six:
`ConditionNeighbourhood.sat_isoInvariant`. -/
theorem spec_mem (G : ToE.ConditionNeighbourhood.Spec) :
    IsoInvariant (ToE.ConditionNeighbourhood.Sat G) :=
  ToE.ConditionNeighbourhood.sat_isoInvariant G

/-! ## 3. What the replay index presupposes -/

/-- A registration system over an arbitrary index type `I`. -/
structure ISystem (I : Type) where
  Ω : Type
  Λ : Type
  reg : Ω → Λ → I → Prop

/-- Systems over ℕ are the repository's systems. -/
def toI (s : System) : ISystem ℕ := ⟨s.Ω, s.Λ, s.reg⟩

def ofI (s : ISystem ℕ) : System := ⟨s.Ω, s.Λ, s.reg⟩

theorem ofI_toI (s : System) : ofI (toI s) = s := rfl

theorem toI_ofI (s : ISystem ℕ) : toI (ofI s) = s := rfl

/-- Reindex a system along a map of indices. -/
def ISystem.comap {I J : Type} (s : ISystem I) (f : J → I) : ISystem J :=
  ⟨s.Ω, s.Λ, fun x l j => s.reg x l (f j)⟩

section Pointwise
variable {I : Type} (s : ISystem I)

def OI : Prop := ∃ a b : s.Ω, a ≠ b
def RI (i : I) : Prop := ∀ (x y : s.Ω) (l : s.Λ), s.reg x l i → s.reg y l i → x = y
def AI (i : I) : Prop := ∃ L : List s.Λ, ∀ (x : s.Ω) (l : s.Λ), s.reg x l i → l ∈ L
def CI (i : I) : Prop := ∀ (x : s.Ω) (l m : s.Λ), s.reg x l i → s.reg x m i → l = m
def FI (i : I) : Prop := ∀ x : s.Ω, ∃ l : s.Λ, s.reg x l i
/-- Persistence needs a successor map on the index. -/
def SI (succ : I → I) (i : I) : Prop := ∀ (x : s.Ω) (l : s.Λ), s.reg x l i → s.reg x l (succ i)

/-- "Eventually" needs a preorder on the index. -/
def EvI [Preorder I] (p : I → Prop) : Prop := ∃ N, ∀ t, N ≤ t → p t

/-- The six over an index with preorder and successor. -/
def PI [Preorder I] (succ : I → I) : Prop :=
  OI s ∧ EvI (RI s) ∧ EvI (AI s) ∧ EvI (CI s) ∧ EvI (FI s) ∧ EvI (SI s succ)

/-- Retained finite count over an index with preorder. -/
def QI [Preorder I] : Prop :=
  ∃ (N : I) (κ : s.Ω → s.Λ),
    (∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x) ∧
    (∀ x y, κ x = κ y → x = y) ∧
    (∃ L : List s.Λ, ∀ x, κ x ∈ L) ∧
    (∃ x y, κ x ≠ κ y)

end Pointwise

/-- Over ℕ with successor `t + 1`, `PI` is the repository's `P`. -/
theorem PI_toI (s : System) : PI (toI s) Nat.succ ↔ P s := Iff.rfl

theorem QI_toI (s : System) : QI (toI s) ↔ Q s := Iff.rfl

section Comap
variable {I J : Type} (s : ISystem I) (f : J → I)

/-- O does not look at the index. -/
theorem OI_comap : OI (s.comap f) ↔ OI s := Iff.rfl
theorem RI_comap (j : J) : RI (s.comap f) j ↔ RI s (f j) := Iff.rfl
theorem AI_comap (j : J) : AI (s.comap f) j ↔ AI s (f j) := Iff.rfl
theorem CI_comap (j : J) : CI (s.comap f) j ↔ CI s (f j) := Iff.rfl
theorem FI_comap (j : J) : FI (s.comap f) j ↔ FI s (f j) := Iff.rfl

/-- S is reindexed only by maps commuting with successor. -/
theorem SI_comap (succI : I → I) (succJ : J → J) (hf : ∀ j, f (succJ j) = succI (f j)) (j : J) :
    SI (s.comap f) succJ j ↔ SI s succI (f j) := by
  simp only [SI, ISystem.comap, hf]

end Comap

/-- A pointwise condition: one that commutes with every reindexing. -/
def Pointwise (c : ∀ {I : Type}, ISystem I → I → Prop) : Prop :=
  ∀ (I J : Type) (s : ISystem I) (f : J → I) (j : J), c (s.comap f) j ↔ c s (f j)

theorem pointwise_RI : Pointwise (fun s i => RI s i) := fun _ _ _ _ _ => Iff.rfl
theorem pointwise_AI : Pointwise (fun s i => AI s i) := fun _ _ _ _ _ => Iff.rfl
theorem pointwise_CI : Pointwise (fun s i => CI s i) := fun _ _ _ _ _ => Iff.rfl
theorem pointwise_FI : Pointwise (fun s i => FI s i) := fun _ _ _ _ _ => Iff.rfl

/-- **Index-free.** "Always c" for a pointwise c is invariant under every surjective
reindexing: it uses no structure on the index. -/
theorem always_comap_surj (c : ∀ {I : Type}, ISystem I → I → Prop) (hc : Pointwise c)
    {I J : Type} (s : ISystem I) (f : J → I) (hf : Function.Surjective f) :
    (∀ j, c (s.comap f) j) ↔ ∀ i, c s i := by
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := hf i
    exact (hc I J s f j).1 (h j)
  · intro h j
    exact (hc I J s f j).2 (h (f j))

/-! ### On ℕ, "eventually" is the cofinite filter: no order is used -/

theorem eventually_iff_cofinite (p : ℕ → Prop) :
    Eventually p ↔ ∀ᶠ t in Filter.cofinite, p t := by
  rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
  rfl

theorem cofinite_perm (σ : ℕ ≃ ℕ) (p : ℕ → Prop) :
    (∀ᶠ t in Filter.cofinite, p (σ t)) ↔ ∀ᶠ t in Filter.cofinite, p t := by
  simp only [Filter.eventually_cofinite]
  constructor
  · intro h
    have := h.preimage (σ.symm.injective.injOn)
    simpa using this
  · intro h
    exact h.preimage σ.injective.injOn

/-- "Eventually" on ℕ is invariant under every permutation of the replays. -/
theorem eventually_perm (σ : ℕ ≃ ℕ) (p : ℕ → Prop) :
    Eventually (fun t => p (σ t)) ↔ Eventually p := by
  rw [eventually_iff_cofinite, eventually_iff_cofinite]
  exact cofinite_perm σ p

/-- Reindex a system on ℕ. -/
def reindex (s : System) (σ : ℕ → ℕ) : System := ⟨s.Ω, s.Λ, fun x l t => s.reg x l (σ t)⟩

/-- The retained count with "from some replay on" replaced by the cofinite filter. -/
def Qcof (s : System) : Prop :=
  ∃ κ : s.Ω → s.Λ,
    (∀ᶠ t in Filter.cofinite, ∀ x l, s.reg x l t ↔ l = κ x) ∧
    (∀ x y, κ x = κ y → x = y) ∧
    (∃ L : List s.Λ, ∀ x, κ x ∈ L) ∧
    (∃ x y, κ x ≠ κ y)

theorem Q_iff_Qcof (s : System) : Q s ↔ Qcof s := by
  constructor
  · rintro ⟨N, κ, hg, h⟩
    exact ⟨κ, (eventually_iff_cofinite _).1 ⟨N, hg⟩, h⟩
  · rintro ⟨κ, hg, h⟩
    obtain ⟨N, hN⟩ := (eventually_iff_cofinite _).2 hg
    exact ⟨N, κ, hN, h⟩

/-- The six (form P) need only the cofinite filter on the replays. -/
theorem P_iff_Qcof (s : System) : P s ↔ Qcof s := (P_iff_Q s).trans (Q_iff_Qcof s)

/-- **The conjunction of the six is blind to the order of replays.** -/
theorem P_reindex_perm (s : System) (σ : ℕ ≃ ℕ) : P (reindex s σ) ↔ P s := by
  rw [P_iff_Qcof, P_iff_Qcof]
  constructor
  · rintro ⟨κ, hg, h⟩
    exact ⟨κ, (cofinite_perm σ (fun t => ∀ x l, s.reg x l t ↔ l = κ x)).1 hg, h⟩
  · rintro ⟨κ, hg, h⟩
    exact ⟨κ, (cofinite_perm σ (fun t => ∀ x l, s.reg x l t ↔ l = κ x)).2 hg, h⟩

/-- Each of R, A, C, F taken eventually is invariant under permutations of replays. -/
theorem eventually_RACF_perm (s : System) (σ : ℕ ≃ ℕ) :
    (Eventually (RAt (reindex s σ)) ↔ Eventually (RAt s)) ∧
    (Eventually (AAt (reindex s σ)) ↔ Eventually (AAt s)) ∧
    (Eventually (CAt (reindex s σ)) ↔ Eventually (CAt s)) ∧
    (Eventually (FAt (reindex s σ)) ↔ Eventually (FAt s)) :=
  ⟨eventually_perm σ (RAt s), eventually_perm σ (AAt s), eventually_perm σ (CAt s),
    eventually_perm σ (FAt s)⟩

/-- Swap 2k and 2k+1. -/
def pairSwap : ℕ ≃ ℕ where
  toFun t := if t % 2 = 0 then t + 1 else t - 1
  invFun t := if t % 2 = 0 then t + 1 else t - 1
  left_inv t := by
    by_cases h : t % 2 = 0
    · have : (t + 1) % 2 ≠ 0 := by omega
      simp [h, this]
    · have : (t - 1) % 2 = 0 := by omega
      simp only [h, this, ↓reduceIte]
      omega
  right_inv t := by
    by_cases h : t % 2 = 0
    · have : (t + 1) % 2 ≠ 0 := by omega
      simp [h, this]
    · have : (t - 1) % 2 = 0 := by omega
      simp only [h, this, ↓reduceIte]
      omega

/-- One possibility, carrying every mark up to the current replay. -/
abbrev grow : System := ⟨Unit, ℕ, fun _ l t => l ≤ t⟩

/-- **S alone uses the order.** "Eventually S" holds for `grow` but fails after permuting
replays. -/
theorem eventuallyS_not_perm_invariant :
    Eventually (SAt grow) ∧ ¬ Eventually (SAt (reindex grow pairSwap)) := by
  refine ⟨⟨0, fun t _ x l h => Nat.le_succ_of_le h⟩, ?_⟩
  rintro ⟨N, hN⟩
  have h := hN (2 * N) (by omega) () (2 * N + 1)
  simp only [reindex, pairSwap, Equiv.coe_fn_mk] at h
  have h1 : (2 * N) % 2 = 0 := by omega
  have h2 : (2 * N + 1) % 2 ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte] at h
  have := h le_rfl
  omega

/-! ### General index: which order properties the equivalence P ⇔ Q needs -/

section General
variable {I : Type} [Preorder I]

theorem QI_imp_PI (succ : I → I) (hle : ∀ t, t ≤ succ t) (s : ISystem I) (h : QI s) :
    PI s succ := by
  obtain ⟨N, κ, hg, hinj, ⟨L, hL⟩, ⟨x, y, hxy⟩⟩ := h
  refine ⟨⟨x, y, fun h => hxy (h ▸ rfl)⟩, ⟨N, ?_⟩, ⟨N, ?_⟩, ⟨N, ?_⟩, ⟨N, ?_⟩, ⟨N, ?_⟩⟩
  · intro t ht a b l ha hb
    exact hinj a b (((hg t ht a l).1 ha) ▸ ((hg t ht b l).1 hb))
  · intro t ht
    exact ⟨L, fun a l ha => ((hg t ht a l).1 ha) ▸ hL a⟩
  · intro t ht a l m hl hm
    rw [(hg t ht a l).1 hl, (hg t ht a m).1 hm]
  · intro t ht a
    exact ⟨κ a, (hg t ht a (κ a)).2 rfl⟩
  · intro t ht a l ha
    exact (hg (succ t) (ht.trans (hle t)) a l).2 ((hg t ht a l).1 ha)

/-- **ℕ-like indices suffice.** If the preorder is directed, the successor is inflationary and
every index above `N` is reached from `N` by finitely many successor steps, the six give a
retained finite count. -/
theorem PI_imp_QI [IsDirected I (· ≤ ·)] (succ : I → I) (hle : ∀ t, t ≤ succ t)
    (hreach : ∀ N t, N ≤ t → ∃ k, succ^[k] N = t) (s : ISystem I) (h : PI s succ) : QI s := by
  classical
  obtain ⟨hO, ⟨NR, hR⟩, ⟨NA, hA⟩, ⟨NC, hC⟩, ⟨NF, hF⟩, ⟨NS, hS⟩⟩ := h
  obtain ⟨M1, h1R, h1A⟩ := directed_of (· ≤ ·) NR NA
  obtain ⟨M2, h2C, h2F⟩ := directed_of (· ≤ ·) NC NF
  obtain ⟨M3, h3S, h31⟩ := directed_of (· ≤ ·) NS M1
  obtain ⟨N, hN3, hN2⟩ := directed_of (· ≤ ·) M3 M2
  have hNR : NR ≤ N := h1R.trans (h31.trans hN3)
  have hNA : NA ≤ N := h1A.trans (h31.trans hN3)
  have hNC : NC ≤ N := h2C.trans hN2
  have hNF : NF ≤ N := h2F.trans hN2
  have hNS : NS ≤ N := h3S.trans hN3
  have hFN := hF N hNF
  let κ : s.Ω → s.Λ := fun x => Classical.choose (hFN x)
  have hκN : ∀ x, s.reg x (κ x) N := fun x => Classical.choose_spec (hFN x)
  have hmono : ∀ k, N ≤ succ^[k] N := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hle _)
  have hκ : ∀ k x, s.reg x (κ x) (succ^[k] N) := by
    intro k
    induction k with
    | zero => exact hκN
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact hS _ (hNS.trans (hmono k)) x (κ x) (ih x)
  have hκt : ∀ t, N ≤ t → ∀ x, s.reg x (κ x) t := by
    intro t ht x
    obtain ⟨k, rfl⟩ := hreach N t ht
    exact hκ k x
  have hinj : ∀ x y, κ x = κ y → x = y := by
    intro x y h
    have hy : s.reg y (κ x) N := h ▸ hκN y
    exact hR N hNR x y (κ x) (hκN x) hy
  obtain ⟨a, b, hab⟩ := hO
  obtain ⟨L, hL⟩ := hA N hNA
  refine ⟨N, κ, ?_, hinj, ⟨L, fun x => hL x (κ x) (hκN x)⟩, ⟨a, b, fun h => hab (hinj a b h)⟩⟩
  intro t ht x l
  constructor
  · intro h; exact hC t (hNC.trans ht) x l (κ x) h (hκt t ht x)
  · intro h; exact h ▸ hκt t ht x

end General

/-- ℕ satisfies the hypotheses of `PI_imp_QI`. -/
theorem nat_reach (N t : ℕ) (h : N ≤ t) : ∃ k, Nat.succ^[k] N = t :=
  ⟨t - N, by rw [Nat.succ_iterate]; omega⟩

/-! ### A well-order is not enough: ω² -/

/-- The index ω² = ℕ ×ₗ ℕ. -/
abbrev Omega2 : Type := ℕ ×ₗ ℕ

/-- Successor within a block. -/
def succ2 (p : Omega2) : Omega2 := toLex ((ofLex p).1, (ofLex p).2 + 1)

/-- Two possibilities; their marks swap at each limit step. -/
abbrev omega2Sys : ISystem Omega2 := ⟨Bool, Bool, fun x l p => l = (x != ((ofLex p).1 % 2 == 1))⟩

theorem omega2_wellFounded : WellFoundedLT Omega2 := inferInstance

theorem succ2_le (p : Omega2) : p ≤ succ2 p := by
  rcases p with ⟨a, b⟩
  show toLex (a, b) ≤ toLex (a, b + 1)
  rw [Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, by omega⟩

/-- On ω² all six hold at every index. -/
theorem omega2_PI : PI omega2Sys succ2 := by
  refine ⟨⟨false, true, Bool.false_ne_true⟩, ⟨toLex (0, 0), fun t _ => ?_⟩,
    ⟨toLex (0, 0), fun t _ => ⟨[false, true], fun _ l _ => by cases l <;> simp⟩⟩,
    ⟨toLex (0, 0), fun t _ => ?_⟩, ⟨toLex (0, 0), fun t _ x => ⟨_, rfl⟩⟩,
    ⟨toLex (0, 0), fun t _ => ?_⟩⟩
  · intro x y l (hx : l = _) (hy : l = _)
    rw [hx] at hy
    generalize ((ofLex t).1 % 2 == 1) = b at hy
    cases x <;> cases y <;> cases b <;> simp_all
  · intro x l m (hl : l = _) (hm : m = _)
    rw [hl, hm]
  · intro x l (h : l = _)
    exact h

/-- But no retained finite count exists on ω². -/
theorem omega2_not_QI : ¬ QI omega2Sys := by
  rintro ⟨N, κ, hg, -⟩
  have hle : ∀ k, N ≤ toLex ((ofLex N).1 + k + 1, 0) := by
    intro k
    rw [← toLex_ofLex N]
    rw [Prod.Lex.toLex_le_toLex]
    left
    simp
  have h1 := (hg _ (hle 0) false (κ false)).2 rfl
  have h2 := (hg _ (hle 1) false (κ false)).2 rfl
  change κ false = (false != (((ofLex N).1 + 0 + 1) % 2 == 1)) at h1
  change κ false = (false != (((ofLex N).1 + 1 + 1) % 2 == 1)) at h2
  rw [h1] at h2
  have : ((ofLex N).1 + 0 + 1) % 2 = 1 ↔ ¬ ((ofLex N).1 + 1 + 1) % 2 = 1 := by omega
  by_cases h : ((ofLex N).1 + 0 + 1) % 2 = 1 <;> simp_all

/-- Hence ω² is not ℕ-like: some index above another is not reached by successor steps. -/
theorem omega2_not_reach : ¬ ∀ N t : Omega2, N ≤ t → ∃ k, succ2^[k] N = t :=
  fun h => omega2_not_QI (PI_imp_QI succ2 succ2_le h omega2Sys omega2_PI)

/-! ## 4. Cardinality: countable systems up to isomorphism -/

/-- Codes for countable systems: images of Ω and Λ in ℕ, and the registration relation. -/
abbrev Code : Type := Set ℕ × Set ℕ × Set (ℕ × ℕ × ℕ)

/-- The system a code describes. -/
def codeSys (c : Code) : System := ⟨c.1, c.2.1, fun x l t => (x.1, l.1, t) ∈ c.2.2⟩

/-- Iso classes of systems with countable Ω and Λ. -/
def countableClasses : Set IsoClass :=
  {c | ∃ s : System, cls s = c ∧ Countable s.Ω ∧ Countable s.Λ}

theorem iso_codeSys (s : System) (hΩ : Countable s.Ω) (hΛ : Countable s.Λ) :
    ∃ c : Code, Nonempty (Iso s (codeSys c)) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat s.Ω
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat s.Λ
  refine ⟨(Set.range f, Set.range g, {p | ∃ x l, f x = p.1 ∧ g l = p.2.1 ∧ s.reg x l p.2.2}),
    ⟨Equiv.ofInjective f hf, Equiv.ofInjective g hg, fun x l t => ?_⟩⟩
  show s.reg x l t ↔ ∃ x' l', f x' = f x ∧ g l' = g l ∧ s.reg x' l' t
  constructor
  · intro h; exact ⟨x, l, rfl, rfl, h⟩
  · rintro ⟨x', l', h1, h2, h⟩
    rwa [← hf h1, ← hg h2]

theorem countableClasses_subset_range :
    countableClasses ⊆ Set.range (fun c : Code => cls (codeSys c)) := by
  rintro _ ⟨s, rfl, hΩ, hΛ⟩
  obtain ⟨c, he⟩ := iso_codeSys s hΩ hΛ
  exact ⟨c, ((cls_eq_iff _ _).2 ⟨he.some.symm'⟩)⟩

theorem card_code : #Code = 𝔠 := by
  simp only [Code, mk_prod, lift_id, mk_set, mk_nat, two_power_aleph0]
  rw [aleph0_mul_aleph0, aleph0_mul_aleph0, two_power_aleph0, continuum_mul_self,
    continuum_mul_self]

/-- One possibility, one mark, registered exactly at the replays in `A`. -/
abbrev unarySys (A : Set ℕ) : System := ⟨Unit, Unit, fun _ _ t => t ∈ A⟩

theorem unarySys_injective : Function.Injective (fun A => cls (unarySys A)) := by
  intro A B h
  obtain ⟨e⟩ := (cls_eq_iff _ _).1 h
  ext t
  exact e.reg_iff () () t

/-- **GCPU-09.** There are exactly continuum many isomorphism classes of systems with countable
Ω and Λ (over ℕ replays). -/
theorem card_countableClasses : #countableClasses = 𝔠 := by
  apply le_antisymm
  · calc #countableClasses ≤ #(Set.range (fun c : Code => cls (codeSys c))) :=
          mk_le_mk_of_subset countableClasses_subset_range
      _ ≤ 𝔠 := by
          have := mk_range_le_lift (f := fun c : Code => cls (codeSys c))
          rw [lift_uzero, card_code, lift_continuum] at this
          exact this
  · have hinj : Function.Injective (fun A : Set ℕ =>
        (⟨cls (unarySys A), unarySys A, rfl, inferInstance, inferInstance⟩ : countableClasses)) :=
      fun A B h => unarySys_injective (congrArg Subtype.val h)
    have := lift_mk_le_lift_mk_of_injective hinj
    rw [mk_set_nat, lift_continuum, lift_uzero] at this
    exact this

/-! ## 5. Cardinality of the condition space -/

theorem card_cond : #Cond = 2 ^ #IsoClass := by
  rw [mk_congr condEquiv, mk_arrow, mk_Prop]
  simp

theorem continuum_le_card_isoClass : 𝔠 ≤ #IsoClass := by
  rw [← card_countableClasses]
  exact mk_set_le _

/-- **GCPU-09.** The generative conditions number at least 2^𝔠. -/
theorem two_pow_continuum_le_card_cond : (2 : Cardinal.{1}) ^ 𝔠 ≤ #Cond := by
  rw [card_cond]
  exact power_le_power_left two_ne_zero continuum_le_card_isoClass

theorem aleph0_lt_two_pow_continuum : ℵ₀ < (2 : Cardinal.{1}) ^ 𝔠 :=
  aleph0_lt_continuum.trans (cantor _)

/-- The condition space is uncountable. -/
theorem cond_uncountable : ¬ Countable Cond := by
  intro h
  have := mk_le_aleph0_iff.2 h
  exact absurd (two_pow_continuum_le_card_cond.trans this) (not_le.2 aleph0_lt_two_pow_continuum)

/-- Conditions supported on countable systems. -/
abbrev CountableCond : Type 1 :=
  {G : Cond // ∀ s, G.1 s → Countable s.Ω ∧ Countable s.Λ}

theorem countable_of_cls {s : System} (h : cls s ∈ countableClasses) :
    Countable s.Ω ∧ Countable s.Λ := by
  obtain ⟨s', hs', hΩ, hΛ⟩ := h
  obtain ⟨e⟩ := (cls_eq_iff _ _).1 hs'
  exact ⟨e.eΩ.symm.injective.countable, e.eΛ.symm.injective.countable⟩

/-- Conditions supported on countable systems are sets of countable iso classes. -/
def countableCondEquiv : CountableCond ≃ Set countableClasses where
  toFun G := {c | toClassPred G.1 c.1}
  invFun S := ⟨ofClassPred (fun c => ∃ h : c ∈ countableClasses, ⟨c, h⟩ ∈ S),
    fun _ ⟨h, _⟩ => countable_of_cls h⟩
  left_inv G := by
    apply Subtype.ext
    apply Subtype.ext
    funext s
    apply propext
    show (∃ h : cls s ∈ countableClasses, G.1.1 s) ↔ G.1.1 s
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨s, rfl, (G.2 s h).1, (G.2 s h).2⟩, h⟩⟩
  right_inv S := by
    ext ⟨c, hc⟩
    show toClassPred (ofClassPred _) c ↔ _
    rw [show toClassPred (ofClassPred _) = _ from condEquiv.right_inv _]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hc, h⟩⟩

/-- **GCPU-09.** Conditions on countable systems number exactly 2^𝔠. -/
theorem card_countableCond : #CountableCond = 2 ^ 𝔠 := by
  rw [mk_congr countableCondEquiv, mk_set, card_countableClasses]

/-! ## 6. The finitary fragment -/

/-- Finite Boolean formulas over atoms `α`. -/
inductive BForm (α : Type) where
  | atom : α → BForm α
  | top : BForm α
  | bot : BForm α
  | neg : BForm α → BForm α
  | conj : BForm α → BForm α → BForm α
  | disj : BForm α → BForm α → BForm α
  deriving Countable

namespace BForm
variable {α : Type}

/-- Evaluate a formula over a base family of conditions. -/
def eval (base : α → System → Prop) : BForm α → System → Prop
  | atom a, s => base a s
  | top, _ => True
  | bot, _ => False
  | neg f, s => ¬ eval base f s
  | conj f g, s => eval base f s ∧ eval base g s
  | disj f g, s => eval base f s ∨ eval base g s

theorem eval_isoInvariant (base : α → System → Prop) (hb : ∀ a, IsoInvariant (base a)) :
    ∀ f : BForm α, IsoInvariant (eval base f)
  | atom a => hb a
  | top => isoInvariant_top
  | bot => isoInvariant_bot
  | neg f => isoInvariant_compl (eval_isoInvariant base hb f)
  | conj f g => fun s s' he h =>
      ⟨eval_isoInvariant base hb f s s' he h.1, eval_isoInvariant base hb g s s' he h.2⟩
  | disj f g => fun s s' he h => h.imp (eval_isoInvariant base hb f s s' he)
      (eval_isoInvariant base hb g s s' he)

/-- All atoms of `f` satisfy `q`. -/
def AllAtoms (q : α → Prop) : BForm α → Prop
  | atom a => q a
  | top => True
  | bot => True
  | neg f => AllAtoms q f
  | conj f g => AllAtoms q f ∧ AllAtoms q g
  | disj f g => AllAtoms q f ∧ AllAtoms q g

theorem eval_congr (base : α → System → Prop) (q : α → Prop) (s s' : System)
    (h : ∀ a, q a → (base a s ↔ base a s')) : ∀ f : BForm α, AllAtoms q f →
      (eval base f s ↔ eval base f s')
  | atom a, ha => h a ha
  | top, _ => Iff.rfl
  | bot, _ => Iff.rfl
  | neg f, hf => not_congr (eval_congr base q s s' h f hf)
  | conj f g, ⟨hf, hg⟩ => and_congr (eval_congr base q s s' h f hf) (eval_congr base q s s' h g hg)
  | disj f g, ⟨hf, hg⟩ => or_congr (eval_congr base q s s' h f hf) (eval_congr base q s s' h g hg)

theorem AllAtoms.mono {q q' : α → Prop} (hq : ∀ a, q a → q' a) :
    ∀ f : BForm α, AllAtoms q f → AllAtoms q' f
  | atom a, h => hq a h
  | top, _ => trivial
  | bot, _ => trivial
  | neg f, h => AllAtoms.mono hq f h
  | conj f g, ⟨hf, hg⟩ => ⟨AllAtoms.mono hq f hf, AllAtoms.mono hq g hg⟩
  | disj f g, ⟨hf, hg⟩ => ⟨AllAtoms.mono hq f hf, AllAtoms.mono hq g hg⟩

/-- Truth table of a formula. -/
def truth : BForm α → (α → Bool) → Bool
  | atom a, v => v a
  | top, _ => true
  | bot, _ => false
  | neg f, v => !(truth f v)
  | conj f g, v => truth f v && truth g v
  | disj f g, v => truth f v || truth g v

open Classical in
theorem eval_iff_truth (base : α → System → Prop) (s : System) :
    ∀ f : BForm α, eval base f s ↔ truth f (fun a => decide (base a s)) = true
  | atom a => by simp [eval, truth]
  | top => by simp [eval, truth]
  | bot => by simp [eval, truth]
  | neg f => by simp [eval, truth, eval_iff_truth base s f]
  | conj f g => by simp [eval, truth, eval_iff_truth base s f, eval_iff_truth base s g]
  | disj f g => by simp [eval, truth, eval_iff_truth base s f, eval_iff_truth base s g]

end BForm

/-- **GCPU-09, finitary fragment.** Finite Boolean combinations of a countable base family
form a countable set of conditions. -/
theorem finitary_countable {α : Type} [Countable α] (base : α → System → Prop) :
    (Set.range (BForm.eval base)).Countable :=
  Set.countable_range _

/-- The finitary fragment misses generative conditions. -/
theorem finitary_ne_all {α : Type} [Countable α] (base : α → System → Prop) :
    ∃ G : System → Prop, IsoInvariant G ∧ G ∉ Set.range (BForm.eval base) := by
  by_contra h
  have hsub : {G | IsoInvariant G} ⊆ Set.range (BForm.eval base) :=
    fun G hG => by_contra fun hn => h ⟨G, hG, hn⟩
  have hc : ({G | IsoInvariant G} : Set (System → Prop)).Countable :=
    (finitary_countable base).mono hsub
  have : #Cond ≤ ℵ₀ := le_aleph0_iff_set_countable.2 hc
  exact absurd (two_pow_continuum_le_card_cond.trans this) (not_le.2 aleph0_lt_two_pow_continuum)

/-! ### The six are not finitary over the at-replay base -/

/-- The at-replay base: O and R, A, C, F, S at each replay. -/
def atRep (p : Fin 6 × ℕ) (s : System) : Prop :=
  ![CondO s, RAt s p.2, AAt s p.2, CAt s p.2, FAt s p.2, SAt s p.2] p.1

theorem atRep_isoInvariant (p : Fin 6 × ℕ) : IsoInvariant (atRep p) := by
  obtain ⟨i, t⟩ := p
  intro s s' ⟨e⟩ h
  fin_cases i
  · exact O_iso e h
  · exact RAt_iso e t h
  · exact AAt_iso e t h
  · exact CAt_iso e t h
  · exact FAt_iso e t h
  · exact SAt_iso e t h

theorem exists_bound : ∀ f : BForm (Fin 6 × ℕ), ∃ M, f.AllAtoms (fun a => a.2 ≤ M)
  | .atom a => ⟨a.2, le_rfl⟩
  | .top => ⟨0, trivial⟩
  | .bot => ⟨0, trivial⟩
  | .neg f => exists_bound f
  | .conj f g => by
      obtain ⟨M, hM⟩ := exists_bound f
      obtain ⟨M', hM'⟩ := exists_bound g
      exact ⟨max M M', BForm.AllAtoms.mono (fun a h => le_max_of_le_left h) f hM,
        BForm.AllAtoms.mono (fun a h => le_max_of_le_right h) g hM'⟩
  | .disj f g => by
      obtain ⟨M, hM⟩ := exists_bound f
      obtain ⟨M', hM'⟩ := exists_bound g
      exact ⟨max M M', BForm.AllAtoms.mono (fun a h => le_max_of_le_left h) f hM,
        BForm.AllAtoms.mono (fun a h => le_max_of_le_right h) g hM'⟩

theorem atRep_congr {Ω Λ : Type} (r r' : Ω → Λ → ℕ → Prop) (t : ℕ)
    (h0 : ∀ x l, r x l t ↔ r' x l t) (h1 : ∀ x l, r x l (t + 1) ↔ r' x l (t + 1)) (i : Fin 6) :
    atRep (i, t) ⟨Ω, Λ, r⟩ ↔ atRep (i, t) ⟨Ω, Λ, r'⟩ := by
  fin_cases i <;> simp [atRep, CondO, RAt, AAt, CAt, FAt, SAt, h0, h1]

/-- Settled two-point system. -/
abbrev still : System := ⟨Bool, Bool, fun x l _ => l = x⟩

/-- Agrees with `still` up to replay `M + 1`, then both possibilities share one mark. -/
abbrev mergeAfter (M : ℕ) : System :=
  ⟨Bool, Bool, fun x l t => if t ≤ M + 1 then l = x else l = false⟩

theorem P_still : P still :=
  settled_imp_P _ ⟨id, fun _ _ _ => Iff.rfl, fun _ _ h => h,
    ⟨[false, true], fun x => by cases x <;> simp⟩, ⟨false, true, by decide⟩⟩

theorem not_P_mergeAfter (M : ℕ) : ¬ P (mergeAfter M) := by
  rintro ⟨-, ⟨N, hR⟩, -⟩
  have h : ¬ (N + M + 2 ≤ M + 1) := by omega
  exact Bool.false_ne_true (hR (N + M + 2) (by omega) false true false
    (by simp only [h, ↓reduceIte]) (by simp only [h, ↓reduceIte]))

/-- **The six are not finitely checkable.** No finite Boolean combination of the at-replay
conditions (O, R_t, A_t, C_t, F_t, S_t) is equivalent to the six (form P). -/
theorem P_not_finitary : ¬ ∃ f : BForm (Fin 6 × ℕ), ∀ s, P s ↔ f.eval atRep s := by
  rintro ⟨f, hf⟩
  obtain ⟨M, hM⟩ := exists_bound f
  have hagree : f.eval atRep (mergeAfter M) ↔ f.eval atRep still := by
    refine BForm.eval_congr atRep _ _ _ (fun a ha => ?_) f hM
    obtain ⟨i, t⟩ := a
    have h0 : t ≤ M + 1 := by simp at ha; omega
    have h1 : t + 1 ≤ M + 1 := by simp at ha; omega
    exact atRep_congr _ _ t (fun x l => by simp only [h0, ↓reduceIte])
      (fun x l => by simp only [h1, ↓reduceIte]) i
  exact not_P_mergeAfter M ((hf _).2 (hagree.2 ((hf _).1 P_still)))

/-! ## 7. The six generate a finite Boolean algebra -/

/-- The six, as conditions. -/
def sixBase (i : Fin 6) (s : System) : Prop :=
  ![CondO s, Eventually (RAt s), Eventually (AAt s), Eventually (CAt s), Eventually (FAt s),
    Eventually (SAt s)] i

theorem sixBase_isoInvariant (i : Fin 6) : IsoInvariant (sixBase i) := by
  fin_cases i
  · exact condO_mem
  · exact eventually_R_mem
  · exact eventually_A_mem
  · exact eventually_C_mem
  · exact eventually_F_mem
  · exact eventually_S_mem

/-- The Boolean algebra generated by the six. -/
def sixAlgebra : Set (System → Prop) := Set.range (BForm.eval sixBase)

theorem sixAlgebra_mem (G : System → Prop) (h : G ∈ sixAlgebra) : IsoInvariant G := by
  obtain ⟨f, rfl⟩ := h
  exact BForm.eval_isoInvariant _ sixBase_isoInvariant f

open Classical in
/-- Truth-profile condition. -/
noncomputable def ofTable (T : (Fin 6 → Bool) → Bool) (s : System) : Prop :=
  T (fun i => decide (sixBase i s)) = true

theorem sixAlgebra_subset : sixAlgebra ⊆ Set.range ofTable := by
  rintro _ ⟨f, rfl⟩
  exact ⟨f.truth, funext fun s => propext (BForm.eval_iff_truth sixBase s f).symm⟩

/-- **GCPU-09.** The six generate a finite Boolean algebra. -/
theorem sixAlgebra_finite : sixAlgebra.Finite :=
  (Set.finite_range ofTable).subset sixAlgebra_subset

/-- At most 2^64 elements. -/
theorem sixAlgebra_card_le : sixAlgebra.ncard ≤ 2 ^ 64 := by
  calc sixAlgebra.ncard ≤ (Set.range ofTable).ncard :=
        Set.ncard_le_ncard sixAlgebra_subset (Set.finite_range _)
    _ = Nat.card (Set.range ofTable) := (Nat.card_coe_set_eq _).symm
    _ ≤ Nat.card ((Fin 6 → Bool) → Bool) := Finite.card_range_le _
    _ = 2 ^ 64 := by simp [Nat.card_eq_fintype_card]

/-- The 64 conjunction subsets of the six. -/
def sixSubset (S : Finset (Fin 6)) (s : System) : Prop := ∀ i ∈ S, sixBase i s

theorem sixSubset_isoInvariant (S : Finset (Fin 6)) : IsoInvariant (sixSubset S) :=
  fun s s' he h i hi => sixBase_isoInvariant i s s' he (h i hi)

theorem sixSubsets_card_le : (Set.range sixSubset).ncard ≤ 64 := by
  calc (Set.range sixSubset).ncard = Nat.card (Set.range sixSubset) :=
        (Nat.card_coe_set_eq _).symm
    _ ≤ Nat.card (Finset (Fin 6)) := Finite.card_range_le _
    _ = 64 := by simp [Nat.card_eq_fintype_card, Fintype.card_finset]

end ToE.GenerativeCondition
