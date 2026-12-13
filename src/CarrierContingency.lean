import Mathlib
import FockJoin
import NativeScalar
import GeneratorExtensions

/-!
# Mode independence and the scalar sector: what the six conditions decide

`FockJoin` left one premise open: independence of the carrier's modes under joining (the record
of a join is the Fock product of the parts' records). `NativeScalar` and `YukawaScalar` left the
existence of a degree-1 boson sector and the sign needed for doublet condensation open. This file
puts each link into one state.

## 1. Mode independence

There are two precise readings, and they land in different states.

**Global reading (the `FockJoin` premise).** A code `(φ, op)` is a record of all 21 realised
augmented statuses, which range over every registration, not over one model. Whether it is
independent is a property of the code alone. `global_independence_iff_forgets_O`: a
compositional code is independent only if it gives the one-point status and its self-join one
code, a code that records O is dependent, and both kinds exist (`occ` with `∨`; `code5` with
`op5`). `global_choice_silent`: for every system, hence every model of the six and of the six
plus any further condition `G` on systems, both codes compose on the system's parts, `occ` with
independent modes and `code5` faithfully. No model realises one code rather than the other, so
the global choice is not contingent; and no condition in the generator space (predicates on
systems) touches it, since the statements hold for every system. State: **irreducible relative
to the generator space**. What it is equivalent to: whether O is among the recorded quantities.

**Model-relative reading.** A model *realises* an independent record if some record of the
statuses of its own parts (restrictions to sets of possibilities, `restrict`, `partStatus`,
which is the realised augmented status at every replay from settling on,
`partStatus_realises`, `good_of_P`) is faithful, composes under joining disjoint parts
(`partStatus_union`), and has independent modes (`RealisesIndependent`).
`three_points_refute`: three distinct possibilities refute this for any number of modes (the
parts empty, one point, two points, and two points with a third give the `bool_magma`
obstruction). `two_points_realise`: with two possibilities, existence (`∨`) and parity (`xor`)
form such a record. `realises_iff_card_two`: a model of the six realises it exactly when
|Ω| = 2. `independence_contingent`: `canon 2` realises it and `canon 3` refutes it, both models
of the six. State: **contingent**, decided by |Ω|, which the six leave free
(`SixConditions.carrier_size_not_forced`); by `GeneratorExtensions.collapse_eventual` it is a
size selection.

## 2. The scalar sector

(i) **A degree-1 boson sector.** `no_boson_on_carrier` (from `no_ccr_finite`): no pair of
operators on the 32-dimensional Fock carrier satisfies `[b, c] = 1`, so the carrier cannot host a
bosonic mode of any degree. `ccr_polynomial`: such a pair exists on an added infinite-dimensional
space (`ℂ[X]`, differentiation and multiplication by `X`). `boson_sector_contingent`: models of
the six exist, the carrier excludes the sector internally, an added sector is consistent, and
the six (predicates on systems) do not mention it. State: **refuted inside the carrier;
contingent as an addition**. Five copies of the single mode, one per component of the 5, are the
tensor-product construction; not formalised.

(ii) **The sign for condensation.** `Condenses`: a global minimum over the norms strictly below
the symmetric point. `nonneg_masses_no_condensation`: any quadratic part with nonnegative masses
forbids condensation in every direction for every quartic. `burden_no_condensation`: in
particular the burden `α ‖φ‖²` with `α ≥ 0` (sign from `BurdenSign.replay_nonincrease_iff` and
`BurdenSign.count_sign`). `native_quadratic_forbids`: a mode-relabelling-invariant mass term is
one common mass `c` times the total norm (`NativeScalar.relabel_invariant_masses_equal`), and if
it has the burden's sign then `c ≥ 0` and no quartic makes it condense.
`recordLevel_no_doublet_selection`: even with the sign reversed, a potential that is
relabelling-invariant over the five modes (any function, any signs) never selects the doublet:
from a nonzero vacuum, swapping modes gives a vacuum of equal value with any chosen dynamical
mode occupied. `modelC`: condensation into the doublet as the unique vacuum does occur with a
negative common mass and a portal quartic `L_0k = 2 > L_00 = 1`, which is not record-level.
State: **refuted natively**, with scope: every quadratic term with nonnegative masses (the burden
and every record-level mass term with the burden's sign), any quartic; and, for doublet
selection, every record-level potential of any sign. Condensation into the doublet needs two
non-native inputs: a negative mass-squared on the support direction and a potential that is not
relabelling-invariant over the modes. The first is **cited physics**: the tachyonic mass term of
the Higgs mechanism, an empirical input fixed by the measured electroweak scale. No sign is
adopted here.

Not formalised: that every native-invariant quadratic form in the scalar is a combination of
the four norms (the Schur step; the repository works in the norm parametrisation `V4`).

## 3. Summary

* Mode independence, global (`FockJoin` premise): irreducible relative to the generator space;
  equivalent to not recording O. `global_choice_silent`, `global_independence_iff_forgets_O`.
* Mode independence, realised by a model's own parts: contingent on |Ω| = 2.
  `realises_iff_card_two`, `independence_contingent`, `three_points_refute`,
  `two_points_realise`.
* Degree-1 boson sector: refuted inside the carrier, contingent as an addition.
  `no_boson_on_carrier`, `ccr_polynomial`, `boson_sector_contingent`.
* Doublet condensation from a native quadratic: refuted natively.
  `nonneg_masses_no_condensation`, `burden_no_condensation`, `native_quadratic_forbids`,
  `recordLevel_no_doublet_selection`; the non-native completion is `modelC`, whose negative mass
  is cited physics (the Higgs mechanism).
-/

namespace ToE.CarrierContingency

open ToE.SixConditions ToE.CarrierDistinctions ToE.StatusStructure ToE.OInCarrier
  ToE.CarrierComposes ToE.FockJoin

/-! ## 1. Parts of a system and their statuses -/

/-- The part of `s` on the possibilities `U`, keeping every mark. -/
def restrict (s : System) (U : Set s.Ω) : System := ⟨U, s.Λ, fun x l t => s.reg x.1 l t⟩

/-- At replay `t`, R, A, C and F hold. Every model of the six is good from its settling replay on. -/
def Good (s : System) (t : Nat) : Prop := RAt s t ∧ AAt s t ∧ CAt s t ∧ FAt s t

theorem good_of_P {s : System} (h : P s) : ∃ N, ∀ t, N ≤ t → Good s t := by
  obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, -⟩ := h
  refine ⟨max (max a b) (max c d), fun t ht => ⟨ha t ?_, hb t ?_, hc t ?_, hd t ?_⟩⟩
  · exact (le_max_left a b).trans ((le_max_left _ _).trans ht)
  · exact (le_max_right a b).trans ((le_max_left _ _).trans ht)
  · exact (le_max_left c d).trans ((le_max_right _ _).trans ht)
  · exact (le_max_right c d).trans ((le_max_right _ _).trans ht)

/-- The augmented status of a part at a good replay: E and O read from the part, R, A, C, F true. -/
def pstat (bE bO : Bool) : AStatus := ![bE, bO, true, true, true, true]

theorem restrict_realises {s : System} {t : Nat} (hg : Good s t) (U : Set s.Ω) (bE bO : Bool)
    (hE : U.Nonempty ↔ bE = true) (hO : (∃ a ∈ U, ∃ b ∈ U, a ≠ b) ↔ bO = true) :
    ARealises (restrict s U) t (pstat bE bO) := by
  obtain ⟨hR, ⟨L, hL⟩, hC, hF⟩ := hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Nonempty U ↔ bE = true
    rw [← hE]
    exact ⟨fun ⟨x⟩ => ⟨x.1, x.2⟩, fun ⟨x, hx⟩ => ⟨⟨x, hx⟩⟩⟩
  · show CondO (restrict s U) ↔ bO = true
    rw [← hO]
    constructor
    · rintro ⟨a, b, hab⟩
      exact ⟨a.1, a.2, b.1, b.2, fun h => hab (Subtype.ext h)⟩
    · rintro ⟨a, ha, b, hb, hab⟩
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩
  · show RAt (restrict s U) t ↔ true = true
    simp only [iff_true]
    intro x y l hx hy
    exact Subtype.ext (hR x.1 y.1 l hx hy)
  · show AAt (restrict s U) t ↔ true = true
    simp only [iff_true]
    exact ⟨L, fun x l h => hL x.1 l h⟩
  · show CAt (restrict s U) t ↔ true = true
    simp only [iff_true]
    intro x l m hl hm
    exact hC x.1 l m hl hm
  · show FAt (restrict s U) t ↔ true = true
    simp only [iff_true]
    intro x
    obtain ⟨l, hl⟩ := hF x.1
    exact ⟨l, hl⟩

open Classical in
/-- The status of the part on `U` (at any good replay). -/
noncomputable def partStatus (s : System) (U : Set s.Ω) : AStatus :=
  pstat (decide U.Nonempty) (decide (∃ a ∈ U, ∃ b ∈ U, a ≠ b))

/-- **The status of a part is its realised augmented status** at every good replay. -/
theorem partStatus_realises {s : System} {t : Nat} (hg : Good s t) (U : Set s.Ω) :
    ARealises (restrict s U) t (partStatus s U) :=
  restrict_realises hg U _ _ (by simp) (by simp)

theorem aokb_pstat : ∀ bE bO : Bool, (bO = true → bE = true) → aokb (pstat bE bO) = true := by
  decide

theorem partStatus_arealised (s : System) (U : Set s.Ω) : ARealised (partStatus s U) := by
  classical
  apply realised_of
  apply aokb_pstat
  intro h
  simp only [decide_eq_true_eq] at h ⊢
  obtain ⟨a, ha, -⟩ := h
  exact ⟨a, ha⟩

theorem partStatus_E (s : System) (U : Set s.Ω) : partStatus s U 0 = true ↔ U.Nonempty := by
  classical
  simp [partStatus, pstat]

theorem partStatus_O (s : System) (U : Set s.Ω) :
    partStatus s U 1 = true ↔ ∃ a ∈ U, ∃ b ∈ U, a ≠ b := by
  classical
  simp [partStatus, pstat]

theorem partStatus_OE (s : System) (U : Set s.Ω) :
    partStatus s U 1 = true → partStatus s U 0 = true := by
  classical
  intro h
  simp only [partStatus, pstat, Matrix.cons_val_one, Matrix.cons_val_zero, decide_eq_true_eq] at h ⊢
  obtain ⟨a, ha, -⟩ := h
  exact ⟨a, ha⟩

/-- **Disjoint parts join by `aop`.** -/
theorem partStatus_union (s : System) {U V : Set s.Ω} (hd : Disjoint U V) :
    partStatus s (U ∪ V) = aop (partStatus s U) (partStatus s V) := by
  classical
  have hE : (U ∪ V).Nonempty ↔ U.Nonempty ∨ V.Nonempty := Set.union_nonempty
  have hO : (∃ a ∈ U ∪ V, ∃ b ∈ U ∪ V, a ≠ b) ↔
      ((∃ a ∈ U, ∃ b ∈ U, a ≠ b) ∨ (∃ a ∈ V, ∃ b ∈ V, a ≠ b)) ∨
        (U.Nonempty ∧ V.Nonempty) := by
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl (Or.inl ⟨a, ha, b, hb, hab⟩)
      · exact Or.inr ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      · exact Or.inr ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
      · exact Or.inl (Or.inr ⟨a, ha, b, hb, hab⟩)
    · rintro ((⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩) | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩)
      · exact ⟨a, Or.inl ha, b, Or.inl hb, hab⟩
      · exact ⟨a, Or.inr ha, b, Or.inr hb, hab⟩
      · exact ⟨a, Or.inl ha, b, Or.inr hb, fun h => Set.disjoint_left.1 hd ha (h ▸ hb)⟩
  funext i
  fin_cases i
  · show decide _ = (decide _ || decide _)
    rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hE
  · show decide _ = (decide _ || decide _ || (decide _ && decide _))
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact hO
  all_goals rfl

theorem partStatus_empty (s : System) : partStatus s ∅ = eA := by
  classical
  funext i; fin_cases i <;> simp [partStatus, pstat, eA]

theorem partStatus_single (s : System) (a : s.Ω) : partStatus s {a} = uA := by
  classical
  funext i; fin_cases i <;> simp [partStatus, pstat, uA]

theorem partStatus_two (s : System) {U : Set s.Ω} {a b : s.Ω} (ha : a ∈ U) (hb : b ∈ U)
    (hab : a ≠ b) : partStatus s U = tA := by
  classical
  have h1 : U.Nonempty := ⟨a, ha⟩
  have h2 : ∃ a ∈ U, ∃ b ∈ U, a ≠ b := ⟨a, ha, b, hb, hab⟩
  funext i; fin_cases i <;> simp [partStatus, pstat, tA, h1, h2]

/-! ## 2. Realising an independent record on the parts of one model -/

section Parts

variable {k : Nat}

/-- The code of the union of two disjoint parts is `op` of the parts' codes. -/
def PartCompositional (s : System) (φ : AStatus → (Fin k → Bool))
    (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool)) : Prop :=
  ∀ U V : Set s.Ω, Disjoint U V →
    φ (partStatus s (U ∪ V)) = op (φ (partStatus s U)) (φ (partStatus s V))

/-- On the codes of disjoint parts, `op` acts mode by mode (independence of modes,
`FockJoin.independent_iff_factorwiseOn`, restricted to the parts of `s`). -/
def PartIndependent (s : System) (φ : AStatus → (Fin k → Bool))
    (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool)) : Prop :=
  ∃ h : Fin k → Bool → Bool → Bool, ∀ U V : Set s.Ω, Disjoint U V → ∀ i,
    op (φ (partStatus s U)) (φ (partStatus s V)) i =
      h i (φ (partStatus s U) i) (φ (partStatus s V) i)

/-- The code keeps apart parts with different augmented statuses. -/
def PartFaithful (s : System) (φ : AStatus → (Fin k → Bool)) : Prop :=
  ∀ U V : Set s.Ω, φ (partStatus s U) = φ (partStatus s V) → partStatus s U = partStatus s V

/-- **`s` realises an independent record** with `k` two-state modes: a faithful record of its
parts that composes under joining of disjoint parts with independent modes. -/
def RealisesIndependent (s : System) (k : Nat) : Prop :=
  ∃ (φ : AStatus → (Fin k → Bool)) (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool)),
    PartCompositional s φ op ∧ PartIndependent s φ op ∧ PartFaithful s φ

/-- **Three possibilities refute independence.** If `s` has three distinct possibilities, no
record of its parts in any number of two-state modes is faithful, compositional and
independent: such a record gives the one-point part and a two-point part the same code. -/
theorem three_points_refute (s : System) {a b c : s.Ω} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (k : Nat) : ¬ RealisesIndependent s k := by
  rintro ⟨φ, op, hc, ⟨h, hh⟩, hf⟩
  have dE : ∀ U : Set s.Ω, Disjoint (∅ : Set s.Ω) U := fun U => Set.empty_disjoint U
  have dab : Disjoint ({a} : Set s.Ω) {b} := Set.disjoint_singleton.2 hab
  have dabc : Disjoint ({a, b} : Set s.Ω) {c} := by
    rw [Set.disjoint_singleton_right]
    rintro (h | h)
    · exact hac h.symm
    · exact hbc h.symm
  have pab : partStatus s {a, b} = tA := partStatus_two s (Set.mem_insert a _) (by simp) hab
  have pabc : partStatus s ({a, b} ∪ {c}) = tA :=
    partStatus_two s (a := a) (b := b) (by simp) (by simp) hab
  have e : ∀ U V : Set s.Ω, Disjoint U V → ∀ i,
      φ (partStatus s (U ∪ V)) i = h i (φ (partStatus s U) i) (φ (partStatus s V) i) :=
    fun U V hd i => by rw [hc U V hd, hh U V hd]
  have hu : φ uA = φ tA := by
    funext j
    have e1 := e ∅ {a} (dE _) j
    have e2 := e ∅ {a, b} (dE _) j
    have e3 := e {a} {b} dab j
    have e4 := e {a, b} {c} dabc j
    rw [Set.empty_union, partStatus_empty, partStatus_single] at e1
    rw [Set.empty_union, partStatus_empty, pab] at e2
    rw [Set.singleton_union, partStatus_single, partStatus_single, pab] at e3
    rw [pabc, pab, partStatus_single] at e4
    exact bool_magma (h j) (φ eA j) _ _ e1.symm e2.symm e3.symm e4.symm
  have := hf {a} {a, b} (by rw [partStatus_single, pab]; exact hu)
  rw [partStatus_single, pab] at this
  exact absurd this (by decide)

/-- The two-mode record of a part: existence, and the parity of the number of possibilities
(`E xor O`, which on parts of at most two possibilities is "exactly one"). -/
def parityCode (v : AStatus) : Fin 2 → Bool := ![v 0, xor (v 0) (v 1)]

/-- Its combination: `∨` on the existence mode, `xor` on the parity mode (mode by mode). -/
def parityOp (c d : Fin 2 → Bool) : Fin 2 → Bool := ![c 0 || d 0, xor (c 1) (d 1)]

theorem parity_table : ∀ eU oU eV oV : Bool, (oU = true → eU = true) → (oV = true → eV = true) →
    ¬ (oU = true ∧ eV = true) →
    ¬ (eU = true ∧ oV = true) →
    parityCode (aop (pstat eU oU) (pstat eV oV)) =
      parityOp (parityCode (pstat eU oU)) (parityCode (pstat eV oV)) := by decide

theorem parity_faithful : ∀ e o e' o' : Bool,
    parityCode (pstat e o) = parityCode (pstat e' o') → pstat e o = pstat e' o' := by decide

/-- **Two possibilities realise independence.** If every possibility of `s` is `a` or `b`, the
parity record is faithful on the parts, composes under joining of disjoint parts, and its modes
are independent (`∨` and `xor`). -/
theorem two_points_realise (s : System) {a b : s.Ω} (hall : ∀ x, x = a ∨ x = b) :
    RealisesIndependent s 2 := by
  classical
  have no3 : ∀ x y z : s.Ω, x ≠ y → x ≠ z → y ≠ z → False := by
    intro x y z hxy hxz hyz
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;>
      rcases hall z with rfl | rfl <;> simp_all
  refine ⟨parityCode, parityOp, fun U V hd => ?_, ⟨![fun x y => x || y, xor], fun U V _ i => ?_⟩,
    fun U V h => parity_faithful _ _ _ _ h⟩
  · rw [partStatus_union s hd]
    apply parity_table _ _ _ _ (partStatus_OE s U) (partStatus_OE s V)
    · rw [partStatus_O, partStatus_E]
      rintro ⟨⟨x, hx, y, hy, hxy⟩, ⟨z, hz⟩⟩
      exact no3 x y z hxy (fun h => Set.disjoint_left.1 hd hx (h ▸ hz))
        (fun h => Set.disjoint_left.1 hd hy (h ▸ hz))
    · rw [partStatus_O, partStatus_E]
      rintro ⟨⟨z, hz⟩, ⟨x, hx, y, hy, hxy⟩⟩
      exact no3 x y z hxy (fun h => Set.disjoint_left.1 hd hz (h ▸ hx))
        (fun h => Set.disjoint_left.1 hd hz (h ▸ hy))
  · fin_cases i <;> rfl

end Parts

/-! ## 3. Verdict on the model-relative reading: contingent on |Ω| -/

theorem good_canon (n : Nat) (t : Nat) : Good (canon n) t :=
  ⟨fun x y l (hx : l = x) (hy : l = y) => hx.symm.trans hy,
    ⟨List.finRange n, fun _ l _ => List.mem_finRange l⟩,
    fun x l m (hl : l = x) (hm : m = x) => hl.trans hm.symm,
    fun x => ⟨x, rfl⟩⟩

/-- **For a model of the six, an independent faithful record of its parts exists exactly when
there are no three distinct possibilities**, i.e. exactly when |Ω| = 2. -/
theorem realises_iff_card_two (s : System) (hs : P s) :
    (∃ k, RealisesIndependent s k) ↔ Nat.card s.Ω = 2 := by
  have hfin := ToE.GeneratorExtensions.finite_of_P s hs
  obtain ⟨a, b, hab⟩ := hs.1
  rw [Nat.card_eq_two_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨a, b, hab, Set.eq_univ_of_forall fun x => ?_⟩
    by_contra hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    exact three_points_refute s hab (Ne.symm hx.1) (Ne.symm hx.2) k hk
  · rintro ⟨x, y, -, hxy⟩
    refine ⟨2, two_points_realise s (a := x) (b := y) fun z => ?_⟩
    have : z ∈ ({x, y} : Set s.Ω) := hxy ▸ Set.mem_univ z
    simpa using this

/-- **Mode independence of a model's own record is contingent.** The two-possibility model
`canon 2` and the three-possibility model `canon 3` both satisfy the six (and are good at every
replay); the first realises a faithful compositional record of its parts with independent modes,
the second refutes every such record, for any number of modes. -/
theorem independence_contingent :
    (P (canon 2) ∧ (∀ t, Good (canon 2) t) ∧ RealisesIndependent (canon 2) 2) ∧
    (P (canon 3) ∧ (∀ t, Good (canon 3) t) ∧ ∀ k, ¬ RealisesIndependent (canon 3) k) :=
  ⟨⟨PBirth_imp_P _ (PBirth_canon 2 le_rfl), good_canon 2,
      two_points_realise (canon 2) (a := (0 : Fin 2)) (b := 1) (by decide)⟩,
    ⟨PBirth_imp_P _ (PBirth_canon 3 (by norm_num)), good_canon 3,
      fun k => three_points_refute (canon 3) (a := (0 : Fin 3)) (b := 1) (c := 2)
        (by decide) (by decide) (by decide) k⟩⟩

/-! ## 4. Verdict on the global reading (`FockJoin`): silent and model-independent -/

/-- The Fock record `occ` as bits, combined by `∨` mode by mode. -/
def occOp (c d : Fin 5 → Bool) : Fin 5 → Bool := fun i => c i || d i

theorem occ_compositional_global : Compositional occBool occOp := fun v w _ _ => by
  rw [occBool_aop]; rfl

theorem occ_independent_global : Independent occBool occOp :=
  (independent_iff_factorwiseOn _ _).2 ⟨fun _ a b => a || b, fun _ _ _ _ _ => rfl⟩

/-- A compositional code (on all realised statuses) is compositional on the parts of every
system. -/
theorem partCompositional_of_global {k : Nat} {φ : AStatus → (Fin k → Bool)}
    {op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool)} (hc : Compositional φ op)
    (s : System) : PartCompositional s φ op := fun U V hd => by
  rw [partStatus_union s hd]
  exact hc _ _ (partStatus_arealised s U) (partStatus_arealised s V)

/-- **The six conditions, and every extension of them by a condition on systems, are silent on
the global choice.** For every system `s` (in particular every model of the six and of any added
condition `G`), both the independent Fock record `occ` (combined by `∨`) and the dependent,
O-recording record `code5` (combined by `op5`) compose on the parts of `s`; `occ` has
independent modes on them, `code5` is faithful on them. The global properties themselves,
`Independent occBool occOp` and `¬ Independent code5 op5`, mention no system. -/
theorem global_choice_silent (G : System → Prop) (s : System) (_ : P s) (_ : G s) :
    (PartCompositional s occBool occOp ∧ PartIndependent s occBool occOp) ∧
    (PartCompositional s code5 op5 ∧ PartFaithful s code5) ∧
    (Compositional occBool occOp ∧ Independent occBool occOp) ∧
    (Compositional code5 op5 ∧ ¬ Independent code5 op5) :=
  ⟨⟨partCompositional_of_global occ_compositional_global s,
      ⟨fun _ a b => a || b, fun _ _ _ _ => rfl⟩⟩,
    ⟨partCompositional_of_global code5_dependent.1 s, fun U V h =>
      code5_dependent.2.1 (partStatus_arealised s U) (partStatus_arealised s V) h⟩,
    ⟨occ_compositional_global, occ_independent_global⟩,
    ⟨code5_dependent.1, code5_dependent.2.2⟩⟩

/-- **Global independence is exactly the decision not to record O** (from `FockJoin`): a
compositional code has independent modes only if it gives the one-point status and its
self-join one code, and a code that records O is dependent; both kinds exist. -/
theorem global_independence_iff_forgets_O :
    (∀ {k : Nat} (φ : AStatus → (Fin k → Bool))
      (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool)),
      Compositional φ op → Independent φ op → φ uA = φ tA) ∧
    (∀ {k : Nat} (φ : AStatus → (Fin k → Bool))
      (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool)),
      Compositional φ op → φ uA ≠ φ tA → ¬ Independent φ op) ∧
    (Compositional occBool occOp ∧ Independent occBool occOp) ∧
    (Compositional code5 op5 ∧ code5 uA ≠ code5 tA) :=
  ⟨fun φ op hc hI => independent_forgets_O φ op hc hI,
    fun φ op hc hO => records_O_dependent φ op hc hO,
    ⟨occ_compositional_global, occ_independent_global⟩,
    ⟨code5_dependent.1, by decide⟩⟩

/-! ## 5. A degree-1 boson sector -/

/-- **No bosonic mode on any finite-dimensional space**: no two operators satisfy the canonical
commutation relation `[b, c] = 1` (trace of a commutator is 0, trace of 1 is the dimension). -/
theorem no_ccr_finite {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (b c : Module.End K V) : b * c - c * b ≠ 1 := by
  intro h
  have := congrArg (LinearMap.trace K V) h
  rw [map_sub, LinearMap.trace_mul_comm, sub_self, LinearMap.trace_one] at this
  have hpos : 0 < Module.finrank K V := Module.finrank_pos
  exact absurd this.symm (Nat.cast_ne_zero.2 hpos.ne')

open ToE.ParitySector in
/-- **The carrier hosts no boson sector**: on the 32-dimensional Fock space of the five modes no
pair of operators satisfies `[b, c] = 1`. -/
theorem no_boson_on_carrier (b c : Module.End ℂ (Fock ℂ)) : b * c - c * b ≠ 1 :=
  no_ccr_finite b c

/-- **A boson sector is consistent as an addition**: on `ℂ[X]`, differentiation and
multiplication by `X` satisfy `[∂, X] = 1`. -/
theorem ccr_polynomial :
    (Polynomial.derivative : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ) * LinearMap.mulLeft ℂ Polynomial.X -
      LinearMap.mulLeft ℂ Polynomial.X * Polynomial.derivative = 1 :=
  LinearMap.ext fun p => by simp [Polynomial.derivative_mul]

/-- **Existence of a boson sector is contingent on the carrier plus the six.** Models of the six
exist; the carrier itself hosts no canonical pair; an added infinite-dimensional sector carries
one. Nothing in the six (predicates on systems) or the carrier excludes or requires it. -/
theorem boson_sector_contingent :
    (∃ s : System, P s) ∧
    (∀ b c : Module.End ℂ (ToE.ParitySector.Fock ℂ), b * c - c * b ≠ 1) ∧
    (∃ b c : Module.End ℂ (Polynomial ℂ), b * c - c * b = 1) :=
  ⟨⟨canon 2, PBirth_imp_P _ (PBirth_canon 2 le_rfl)⟩, no_boson_on_carrier,
    ⟨_, _, ccr_polynomial⟩⟩

/-! ## 6. Native quadratic terms and condensation -/

open ToE.NativeScalar

/-- **Condensation**: a global minimum over the norms lying strictly below the symmetric point
(so the symmetric point is not a vacuum). -/
def Condenses (m : Fin 4 → ℝ) (L : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∃ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) ∧
    (∀ n' : Fin 4 → ℝ, (∀ k, 0 ≤ n' k) → V4 m L n ≤ V4 m L n') ∧ V4 m L n < V4 m L 0

/-- **Nonnegative masses forbid condensation in every direction, for every quartic.** If a
point lay strictly below the symmetric point, the quartic would be negative along it, and
doubling it would lower the potential further. -/
theorem nonneg_masses_no_condensation {m : Fin 4 → ℝ} (hm : ∀ k, 0 ≤ m k)
    (L : Fin 4 → Fin 4 → ℝ) : ¬ Condenses m L := by
  rintro ⟨n, hn, hmin, hlt⟩
  have h0 : V4 m L 0 = 0 := by simp [V4, quad]
  have hlin : 0 ≤ ∑ k, m k * n k := Finset.sum_nonneg fun k _ => mul_nonneg (hm k) (hn k)
  have e : V4 m L (fun k => 2 * n k) = 2 * (∑ k, m k * n k) + 4 * quad L n := by
    simp only [V4, quad, Fin.sum_univ_four]; ring
  have eV : V4 m L n = ∑ k, m k * n k + quad L n := rfl
  have := hmin (fun k => 2 * n k) (fun k => by linarith [hn k])
  linarith

/-- **The burden forbids condensation**: `α ‖φ‖²` with `α ≥ 0` (the sign fixed natively by
`BurdenSign.replay_nonincrease_iff` and `BurdenSign.count_sign`), for every quartic. -/
theorem burden_no_condensation {α : ℝ} (hα : 0 ≤ α) (L : Fin 4 → Fin 4 → ℝ) :
    ¬ Condenses (burdenMass α) L :=
  nonneg_masses_no_condensation (fun _ => hα) L

/-- **Every native quadratic forbids condensation.** A mass term on the five mode norms that is
record-level (invariant under relabelling the modes) has one common mass `c`
(`NativeScalar.relabel_invariant_masses_equal`); read in the four native norms it is
`burdenMass c`. If it is also nonnegative on nonnegative norms (the burden's sign), `c ≥ 0` and
no quartic whatever makes the scalar condense. -/
theorem native_quadratic_forbids (m5 : Fin 5 → ℝ)
    (hrel : ∀ σ : Equiv.Perm (Fin 5), ∀ n : Fin 5 → ℝ, ∑ i, m5 i * n (σ i) = ∑ i, m5 i * n i)
    (hnn : ∀ n : Fin 5 → ℝ, (∀ i, 0 ≤ n i) → 0 ≤ ∑ i, m5 i * n i) :
    (∀ i j, m5 i = m5 j) ∧ 0 ≤ m5 0 ∧
      (∀ x : Fin 5 → ℝ, ∑ i, m5 i * x i = m5 0 * ∑ i, x i) ∧
      ∀ L, ¬ Condenses (burdenMass (m5 0)) L := by
  have heq := relabel_invariant_masses_equal m5 hrel
  have h0 : 0 ≤ m5 0 := by
    have := hnn (Pi.single 0 1) (fun i => by by_cases hi : i = 0 <;> simp [hi])
    rwa [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same,
      mul_one] at this
  refine ⟨heq, h0, fun x => ?_, fun L => burden_no_condensation h0 L⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [heq i 0]

/-- **A record-level potential never selects the doublet, whatever its signs.** If `V` is any
function of the five mode norms invariant under relabelling the modes, and a nonzero point `x` is
a global minimum, then for every mode `r` (in particular each dynamical mode R, C, F) there is a
global minimum of the same value with that mode's norm positive. So a vacuum with the dynamical
modes empty is never the only vacuum class. -/
theorem recordLevel_no_doublet_selection (V : (Fin 5 → ℝ) → ℝ)
    (hV : ∀ σ : Equiv.Perm (Fin 5), ∀ x, V (x ∘ σ) = V x) (x : Fin 5 → ℝ) (hx : ∀ k, 0 ≤ x k)
    (hne : x ≠ 0) (hmin : ∀ y : Fin 5 → ℝ, (∀ k, 0 ≤ y k) → V x ≤ V y) (r : Fin 5) :
    ∃ y : Fin 5 → ℝ, (∀ k, 0 ≤ y k) ∧ 0 < y r ∧ V y = V x ∧
      ∀ z : Fin 5 → ℝ, (∀ k, 0 ≤ z k) → V y ≤ V z := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  refine ⟨x ∘ Equiv.swap r i, fun k => hx _, ?_, hV _ x, fun z hz => (hV _ x).symm ▸ hmin z hz⟩
  simp only [Function.comp, Equiv.swap_apply_left]
  exact lt_of_le_of_ne (hx i) (Ne.symm hi)

/-- The non-native model: the record-level quadratic with the opposite sign (`−‖φ‖²`) and a
native-invariant but not record-level quartic with portal couplings `L_0k = 2 > L_00 = 1`. -/
def mC : Fin 4 → ℝ := burdenMass (-1)

noncomputable def LC : Fin 4 → Fin 4 → ℝ :=
  ![![1, 2, 2, 2], ![2, 16, 0, 0], ![2, 0, 16, 0], ![2, 0, 0, 16]]

theorem LC_sym : Sym LC := by intro k l; fin_cases k <;> fin_cases l <;> rfl

theorem LC_psd (x : Fin 4 → ℝ) : 0 ≤ quad LC x := by
  simp only [quad, LC, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have h : ∀ a b c d : ℝ,
      1 * a * a + 2 * a * b + 2 * a * c + 2 * a * d +
        (2 * b * a + 16 * b * b + 0 * b * c + 0 * b * d) +
        (2 * c * a + 0 * c * b + 16 * c * c + 0 * c * d) +
        (2 * d * a + 0 * d * b + 0 * d * c + 16 * d * d) =
      (a + 2 * (b + c + d)) ^ 2 + 4 * ((b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2) +
        4 * (b ^ 2 + c ^ 2 + d ^ 2) := by intros; ring
  rw [h]
  positivity

theorem mC_apply (k : Fin 4) : mC k = -1 := rfl

theorem LC_00 : LC 0 0 = 1 := rfl

theorem uC : -mC 0 / (2 * LC 0 0) = 1 / 2 := by rw [mC_apply, LC_00]; norm_num

theorem effC (k : Fin 4) (hk : k ≠ 0) : effMass mC LC (1 / 2) k = 1 := by
  unfold effMass
  rw [mC_apply]
  fin_cases k
  · exact absurd rfl hk
  all_goals
    show -1 + 2 * (2 : ℝ) * (1 / 2) = 1
    norm_num

theorem VC_vac : V4 mC LC (vac (1 / 2)) = -1 / 4 := by
  unfold V4 quad
  simp only [Fin.sum_univ_four, mC_apply]
  simp only [vac, LC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  norm_num

theorem VC_zero : V4 mC LC 0 = 0 := by simp [V4, quad]

/-- **Condensation needs two non-native inputs.** With the negative common mass and the portal
quartic, `(1/2, 0, 0, 0)` is the unique vacuum and lies below the symmetric point; the quartic
is not record-level (`L_00 ≠ L_11`) and the mass has the sign opposite to the burden. -/
theorem modelC :
    Condenses mC LC ∧
    (∀ n : Fin 4 → ℝ, (∀ k, 0 ≤ n k) → V4 mC LC n = V4 mC LC (vac (1 / 2)) → n = vac (1 / 2)) ∧
    mC 0 < 0 ∧ LC 0 0 ≠ LC 1 1 := by
  have hm : mC 0 < 0 := by rw [mC_apply]; norm_num
  have hL : (0 : ℝ) < LC 0 0 := by rw [LC_00]; norm_num
  have hc := doublet_condensation LC_sym hm hL LC_psd (fun k hk => by
    rw [uC, effC k hk]; norm_num)
  rw [uC] at hc
  obtain ⟨-, hmin, huniq⟩ := hc
  have hstr : ∀ k : Fin 4, k ≠ 0 → 0 < effMass mC LC (1 / 2) k := fun k hk => by
    rw [effC k hk]; norm_num
  have hnn : ∀ k, 0 ≤ vac (1 / 2) k := fun k => by
    fin_cases k <;> simp [vac]
  refine ⟨⟨vac (1 / 2), hnn, hmin, ?_⟩, huniq hstr, hm, ?_⟩
  · rw [VC_vac, VC_zero]; norm_num
  · show (1 : ℝ) ≠ 16
    norm_num

end ToE.CarrierContingency
