import Mathlib
import OInCarrier

/-!
# The carrier composes: why the fifth mode is existence

`OInCarrier` left two readings of the five carrier modes: (a) O as the fifth mode (lossless on the
20 statuses, not compositional, blind to existence) and (b) existence as the fifth mode (`occ`:
join = union, vacuum = nothing exists, O forgotten). This file decides between them from one
structural requirement: **the carrier composes mode by mode under joins**, as a Fock carrier does.

## The requirement

A *Fock carrier* with `k` modes (`FockCarrier k`) codes each augmented status `(E, O, R, A, C, F)`
as a set of occupied modes (`Finset (Fin k)`), and for each mode `i` there is a fixed rule
`g i : Bool → Bool → Bool` with: mode `i` is occupied in the code of a join iff `g i` of its
occupation in the two parts. Section 4 says why this is the right requirement: on the Fock space
of `ParitySector` every diagonal second-quantised lift dΓ(τ) acts on a basis state through the
occupied modes, one mode at a time (`dGamma_diag_apply`), and the number operator of a mode reads
exactly that mode's occupation (`number_e`); for the joint record of two parts the composite
occupation of each mode is the `∨` of the parts' (`union_modewise`). "The carrier of a join is the
Fock product of the carriers" is taken as the explicit premise; it is not derived from the
dynamics.

## What is proved

**1. A Fock carrier cannot record O, and five modes are needed and enough.**
* `mode_self`, `mode_factors`, `FockCarrier.factors`: every mode of every Fock carrier gives a
  status and its self-join the same occupation, hence is a function of `(E, R, A, C, F)` alone.
  `FockCarrier.merges_O`, `FockCarrier.not_injective`: no Fock carrier records O.
  `FockCarrier.image_card_le`: at most 17 codes occur.
* `FockCarrier.five_le`: a Fock carrier faithful on `(E, R, A, C, F)` (`Faithful`) has at least
  five modes. `occCarrier`, `occCarrier_faithful`: reading (b) is such a carrier with five modes
  (each mode combines by `∨`). `fock_count_eq_five` packages both.

**2. Uniqueness.**
* `fock_unique`: every faithful five-mode Fock carrier is `occ` up to a permutation of the modes
  and a polarity flip per mode. Proof: a mode that separates the empty registration from
  existence is constant on existing statuses (`E_type`); every mode is a principal filter on the
  16 existing statuses (`filter_form`); faithfulness forces exactly one existence mode and four
  filter modes that are the four singletons, each once (`comb`, by counting: each must be true on
  exactly 8 of 16 statuses).
* Polarity is not fixed by composition alone: `coCarrier` (modes occupied when E fails or R, A,
  C, F hold; join = intersection) is also faithful, with vacuum code all modes
  (`coCarrier_vacuum`). `fock_unique_vacuum`: requiring the empty registration to be the vacuum
  `∅` fixes the polarity, and the carrier is `occ` up to permuting modes.

**3. What O is.**
* `O_iff_split`, `O_iff_join_possibilities`: O holds iff the possibilities split into two
  non-empty parts, i.e. are the possibilities of a join of two existing systems.
* `O_iff_status_of_join`: O holds iff the augmented status is the status of a join of two existing
  systems (for the forward direction, the self-join of the system itself).
* `shared_not_join`: not up to isomorphism of systems: two possibilities registering one shared
  mark have O but are no join of two existing systems (a join has no cross-registration).
* `occ_blind_O`: the `occ` code of a status equals that of its self-join.

## Verdict

Under the premise that the carrier composes mode by mode (Fock), with two-state modes, the carrier
records exactly `(E, R, A, C, F)`; it needs exactly five modes; and up to relabelling and
polarity it is reading (b). With the vacuum as the empty registration it is reading (b) up to
relabelling. Reading (a) is excluded: it is not compositional (`StatusStructure`) and no Fock
carrier can hold O. O is not a carrier mode: it is the statement that the possibilities split
into two existing parts (two or more existing records, the second threshold of the count in
`OInCarrier`), a property of how many carriers there are, not of which modes are occupied.

## What stays open

* The Fock premise is stated, not derived: the file shows dΓ-type operators read occupations mode
  by mode, but not that the dynamics forces the carrier of a join to be the Fock product.
* Only joins are tested as composition; products (`Bridges.prod`) do not compose the status
  (`OInCarrier.prod_not_compositional`), and sequential composition is untreated.
* O is characterised by splitting the possibilities, not by decomposing the system (registrations
  may be shared across the split).
-/

namespace ToE.CarrierComposes

open ToE.SixConditions ToE.CarrierDistinctions ToE.StatusStructure ToE.OInCarrier

/-! ## 1. Fock carriers -/

/-- Projection to the compositional data (E, R, A, C, F). -/
def proj (v : AStatus) : Bool × (Fin 4 → Bool) := (v 0, fun j => v j.succ.succ)

/-- A Fock carrier with `k` two-state modes: a code of augmented statuses as occupied-mode
sets, such that the code of a join is computed mode by mode from the codes of the parts. -/
structure FockCarrier (k : Nat) where
  code : AStatus → Finset (Fin k)
  g : Fin k → Bool → Bool → Bool
  modewise : ∀ v w, ARealised v → ARealised w → ∀ i,
    (i ∈ code (aop v w) ↔ g i (decide (i ∈ code v)) (decide (i ∈ code w)) = true)

namespace FockCarrier

variable {k : Nat} (C : FockCarrier k)

/-- Occupation of mode `i`. -/
def bit (i : Fin k) (v : AStatus) : Bool := decide (i ∈ C.code v)

theorem bit_aop {v w : AStatus} (hv : ARealised v) (hw : ARealised w) (i : Fin k) :
    C.bit i (aop v w) = C.g i (C.bit i v) (C.bit i w) := by
  rw [Bool.eq_iff_iff, bit, decide_eq_true_iff]; exact C.modewise v w hv hw i

theorem code_eq_of_bits {v w : AStatus} (h : ∀ i, C.bit i v = C.bit i w) :
    C.code v = C.code w := by
  ext i; have := h i; simp only [bit, decide_eq_decide] at this; exact this

/-- Faithful on what can be recorded: different (E, R, A, C, F) give different codes. -/
def Faithful : Prop :=
  ∀ v w, ARealised v → ARealised w → C.code v = C.code w → proj v = proj w

end FockCarrier

/-! ## 2. Every mode-wise carrier forgets O -/

theorem realised_of {v : AStatus} (h : aokb v = true) : ARealised v := (arealised_iff v).2 h
theorem aokb_of {v : AStatus} (h : ARealised v) : aokb v = true := (arealised_iff v).1 h

theorem aop_self_absorb : ∀ v : AStatus, aop (aop v v) v = aop v v := by decide

set_option maxRecDepth 20000 in
theorem proj_self : ∀ v w : AStatus, aokb v = true → aokb w = true → proj v = proj w →
    aop v v = aop w w := by decide

section Mode

variable (b : AStatus → Bool) (g : Bool → Bool → Bool)
  (hb : ∀ v w, ARealised v → ARealised w → b (aop v w) = g (b v) (b w))
include hb

/-- One mode cannot tell a realised status from its self-join. -/
theorem mode_self {v : AStatus} (hv : ARealised v) : b v = b (aop v v) := by
  have h := aokb_of hv
  have hvv : ARealised (aop v v) := realised_of (aop_closed v v h h)
  apply bool_magma g (b eA) (b v) (b (aop v v))
  · rw [← hb eA v eA_realised hv, aop_unit v h]
  · rw [← hb _ _ eA_realised hvv, aop_unit _ (aop_closed v v h h)]
  · exact (hb v v hv hv).symm
  · rw [← hb _ _ hvv hv, aop_self_absorb v]

/-- **A mode is a function of (E, R, A, C, F).** -/
theorem mode_factors {v w : AStatus} (hv : ARealised v) (hw : ARealised w)
    (h : proj v = proj w) : b v = b w := by
  rw [mode_self b g hb hv, mode_self b g hb hw, proj_self v w (aokb_of hv) (aokb_of hw) h]

end Mode

namespace FockCarrier

variable {k : Nat} (C : FockCarrier k)

/-- **Every Fock carrier is a function of (E, R, A, C, F)**: it cannot record O. -/
theorem factors {v w : AStatus} (hv : ARealised v) (hw : ARealised w) (h : proj v = proj w) :
    C.code v = C.code w :=
  C.code_eq_of_bits fun i => mode_factors (C.bit i) (C.g i) (fun _ _ ha hb => C.bit_aop ha hb i)
    hv hw h

/-- In particular the one-point status and its self-join share a code. -/
theorem merges_O : C.code uA = C.code tA := C.factors uA_realised tA_realised (by decide)

theorem not_injective : ¬ Set.InjOn C.code {v | ARealised v} := fun h =>
  absurd (h uA_realised tA_realised C.merges_O) (by decide)

/-- Representative of a value of (E, R, A, C, F). -/
def lift (p : Bool × (Fin 4 → Bool)) : AStatus := ![p.1, p.1, p.2 0, p.2 1, p.2 2, p.2 3]

theorem lift_proj : ∀ v : AStatus, aokb v = true →
    aokb (lift (proj v)) = true ∧ proj (lift (proj v)) = proj v := by decide

theorem proj_card : (arealisedSet.image proj).card = 17 := projection_counts.2.1

/-- **At most 17 codes occur.** -/
theorem image_card_le : (arealisedSet.image C.code).card ≤ 17 := by
  have : arealisedSet.image C.code = (arealisedSet.image proj).image (C.code ∘ lift) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun v hv => ?_
    have h := aokb_of (mem_arealisedSet.1 hv)
    exact C.factors (realised_of h) (realised_of (lift_proj v h).1) (lift_proj v h).2.symm
  rw [this, ← proj_card]; exact Finset.card_image_le

/-- **A faithful Fock carrier needs at least five modes.** -/
theorem five_le (hC : C.Faithful) : 5 ≤ k := by
  refine E_rest_needs_five (fun p i => decide (i ∈ C.code (lift p))) ?_
  intro p hp q hq hpq
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hq
  have hv' := aokb_of (mem_arealisedSet.1 hv)
  have hw' := aokb_of (mem_arealisedSet.1 hw)
  have e : C.code (lift (proj v)) = C.code (lift (proj w)) := by
    ext i; exact decide_eq_decide.1 (congrFun hpq i)
  have := hC _ _ (realised_of (lift_proj v hv').1) (realised_of (lift_proj w hw').1) e
  rw [(lift_proj v hv').2, (lift_proj w hw').2] at this
  exact this

end FockCarrier

/-! ### Reading (b) is a faithful five-mode Fock carrier -/

/-- `occ` as a Fock carrier: each mode combines by ∨ (join = union). -/
def occCarrier : FockCarrier 5 where
  code := occ
  g := fun _ a b => a || b
  modewise := fun v w _ _ i => by rw [occ_aop]; simp [Finset.mem_union]

theorem mem_occ (v : AStatus) (i : Fin 5) : i ∈ occ v ↔ occBool v i = true := by simp [occ]

set_option maxRecDepth 20000 in
theorem occBool_faithful : ∀ v w : AStatus, aokb v = true → aokb w = true →
    occBool v = occBool w → proj v = proj w := by decide

theorem occCarrier_faithful : occCarrier.Faithful := fun v w hv hw h => by
  refine occBool_faithful v w (aokb_of hv) (aokb_of hw) (funext fun i => ?_)
  have : i ∈ occ v ↔ i ∈ occ w := by rw [show occ v = occ w from h]
  rw [mem_occ, mem_occ] at this
  exact Bool.eq_iff_iff.2 this

theorem occ_eA : occ eA = ∅ := by decide

/-- **Exactly five modes**: no faithful Fock carrier has fewer, and `occ` has five. -/
theorem fock_count_eq_five :
    (∃ C : FockCarrier 5, C.Faithful) ∧ ∀ {k : Nat} (C : FockCarrier k), C.Faithful → 5 ≤ k :=
  ⟨⟨occCarrier, occCarrier_faithful⟩, fun C hC => C.five_le hC⟩

/-- The opposite polarity (modes occupied when E fails / R, A, C, F hold) is also a faithful
five-mode Fock carrier (join = intersection); its vacuum is not the empty registration. -/
def coCarrier : FockCarrier 5 where
  code := fun v => Finset.univ \ occ v
  g := fun _ a b => a && b
  modewise := fun v w _ _ i => by rw [occ_aop]; simp [Finset.mem_union]

theorem coCarrier_faithful : coCarrier.Faithful := fun v w hv hw h =>
  occCarrier_faithful v w hv hw (by
    have h' : Finset.univ \ occ v = Finset.univ \ occ w := h
    ext i; have := congrArg (i ∈ ·) h'
    show i ∈ occ v ↔ i ∈ occ w
    exact not_iff_not.1 (by simpa using this))

theorem coCarrier_vacuum : coCarrier.code eA = Finset.univ := by decide

/-! ## 3. Uniqueness up to mode permutation and polarity -/

/-- The point of (E, R, A, C, F) with E and the given R, A, C, F (O set, as in a self-join). -/
def pt (x : Fin 4 → Bool) : AStatus := ![true, true, x 0, x 1, x 2, x 3]

theorem pt_ok : ∀ x, aokb (pt x) = true := by decide
theorem pt_realised (x : Fin 4 → Bool) : ARealised (pt x) := realised_of (pt_ok x)

theorem pt_and : ∀ x y : Fin 4 → Bool, aop (pt x) (pt y) = pt (fun j => x j && y j) := by
  decide

theorem pt_inf (x y : Fin 4 → Bool) : aop (pt x) (pt y) = pt (x ⊓ y) := pt_and x y

theorem eA_pt (x : Fin 4 → Bool) : aop eA (pt x) = pt x := aop_unit _ (pt_ok x)

theorem proj_pt (x : Fin 4 → Bool) : proj (pt x) = (true, x) := by
  refine Prod.ext rfl (funext fun j => ?_)
  fin_cases j <;> rfl

theorem self_pt : ∀ v : AStatus, aokb v = true → v 0 = true →
    aop v v = pt (fun j => v j.succ.succ) := by decide

theorem eq_eA : ∀ v : AStatus, aokb v = true → v 0 = false → v = eA := by decide

/-- **A mode on the existing part is a filter**: `f x = f ⊤` iff `x ≥ m`. -/
theorem filter_form (f : (Fin 4 → Bool) → Bool) (g : Bool → Bool → Bool)
    (hf : ∀ x y, f (x ⊓ y) = g (f x) (f y)) (x : Fin 4 → Bool) :
    f x = f ⊤ ↔ (Finset.univ.filter (fun y => f y = f ⊤)).inf id ≤ x := by
  have htt : g (f ⊤) (f ⊤) = f ⊤ := by rw [← hf, inf_idem]
  have hm : f ((Finset.univ.filter (fun y => f y = f ⊤)).inf id) = f ⊤ := by
    refine Finset.inf_induction (p := fun y => f y = f ⊤) rfl ?_ ?_
    · intro a ha c hc; rw [hf, ha, hc, htt]
    · intro y hy; exact (Finset.mem_filter.1 hy).2
  constructor
  · intro hx; exact Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)
  · intro hle
    have h1 := hf ((Finset.univ.filter (fun y => f y = f ⊤)).inf id) x
    rw [inf_eq_left.2 hle, hm] at h1
    have h2 := hf ⊤ x
    rw [top_inf_eq] at h2
    rw [h2, ← h1]

theorem bool3 : ∀ a c d : Bool, a ≠ c → d ≠ c → a = d := by decide

/-- **A mode that separates the vacuum from existence is the existence mode**: it is constant on
the existing statuses. -/
theorem E_type (b : AStatus → Bool) (g : Bool → Bool → Bool)
    (hb : ∀ v w, ARealised v → ARealised w → b (aop v w) = g (b v) (b w))
    (h : b eA ≠ b (pt ⊤)) (x : Fin 4 → Bool) : b (pt x) = b (pt ⊤) := by
  by_contra hx
  have e1 : b (pt ⊤) = g (b eA) (b (pt ⊤)) := by
    rw [← hb _ _ eA_realised (pt_realised ⊤), eA_pt]
  have e2 : b (pt x) = g (b (pt x)) (b (pt ⊤)) := by
    rw [← hb _ _ (pt_realised x) (pt_realised ⊤), pt_inf, inf_top_eq]
  rw [bool3 _ _ _ hx h, ← e1] at e2
  exact h e2

/-! ### Counting -/

/-- `m ≤ x`, as a Boolean. -/
def le4 (m x : Fin 4 → Bool) : Bool := decide (∀ j, m j = true → x j = true)

theorem le_iff_le4 (m x : Fin 4 → Bool) : m ≤ x ↔ le4 m x = true := by
  simp only [le4, decide_eq_true_eq, Pi.le_def]
  exact forall_congr' fun j => by cases m j <;> cases x j <;> decide

/-- The singleton `{j}`. -/
def sing (j : Fin 4) : Fin 4 → Bool := fun k => decide (k = j)

theorem card8_sing : ∀ m : Fin 4 → Bool,
    (Finset.univ.filter (fun x => le4 m x = true)).card = 8 → ∃ j, m = sing j := by decide

theorem le4_sing : ∀ (j : Fin 4) (x : Fin 4 → Bool), le4 (sing j) x = x j := by decide

theorem le4_sing_false : ∀ j : Fin 4, le4 (sing j) (fun _ => false) = false := by decide

theorem S_card : ∀ e : Fin 5,
    (Finset.univ.filter (fun y : Fin 5 → Bool => y e = true)).card = 16 := by decide

theorem S_half : ∀ e i : Fin 5, e ≠ i →
    ((Finset.univ.filter (fun y : Fin 5 → Bool => y e = true)).filter
      (fun y => y i = true)).card = 8 := by decide

/-- **Combinatorial core.** Five filter modes on the 16 existing statuses, one of them constant,
injective: the other four are the four singletons, each used once. -/
theorem comb (m : Fin 5 → Fin 4 → Bool) (ie : Fin 5) (he : ∀ x, le4 (m ie) x = true)
    (hinj : Function.Injective (fun x : Fin 4 → Bool => fun i => le4 (m i) x)) :
    ∃ J : Fin 5 → Fin 4, (∀ i, i ≠ ie → m i = sing (J i)) ∧
      ∀ i i', i ≠ ie → i' ≠ ie → J i = J i' → i = i' := by
  classical
  have himg : Finset.univ.image (fun x : Fin 4 → Bool => fun i => le4 (m i) x) =
      Finset.univ.filter (fun y : Fin 5 → Bool => y ie = true) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, he x⟩
    · rw [Finset.card_image_of_injective _ hinj, S_card]; simp
  have h8 : ∀ i, i ≠ ie → (Finset.univ.filter (fun x => le4 (m i) x = true)).card = 8 := by
    intro i hi
    have := S_half ie i (Ne.symm hi)
    rw [← himg, Finset.filter_image, Finset.card_image_of_injective _ hinj] at this
    exact this
  refine ⟨fun i => if h : i = ie then 0 else (card8_sing (m i) (h8 i h)).choose,
    fun i hi => ?_, fun i i' hi hi' hJ => ?_⟩
  · simp only [hi, dite_false]; exact (card8_sing (m i) (h8 i hi)).choose_spec
  · by_contra hne
    simp only [hi, hi', dite_false] at hJ
    have hmi : m i = m i' := by
      rw [(card8_sing (m i) (h8 i hi)).choose_spec, (card8_sing (m i') (h8 i' hi')).choose_spec,
        hJ]
    have hy : (fun k : Fin 5 => decide (k ≠ i')) ∈
        Finset.univ.filter (fun y : Fin 5 → Bool => y ie = true) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hi'.symm⟩
    rw [← himg] at hy
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hy
    have a1 := congrFun hx i
    have a2 := congrFun hx i'
    simp only [hmi] at a1
    rw [a1] at a2
    simp [hne] at a2

theorem bool_iff_eq : ∀ a b c : Bool, (a = c ↔ b = c) → a = b := by decide

/-- **Uniqueness up to mode permutation and polarity.** Every faithful five-mode Fock carrier is
`occ` (reading (b)) after relabelling the modes by a permutation `ρ` and flipping the
polarity of the modes with `p i = true`. -/
theorem fock_unique (C : FockCarrier 5) (hC : C.Faithful) :
    ∃ (ρ : Fin 5 ≃ Fin 5) (p : Fin 5 → Bool), ∀ v, ARealised v → ∀ i,
      decide (i ∈ C.code v) = xor (p i) (decide (ρ i ∈ occ v)) := by
  classical
  -- the mode functions on the existing part
  let f : Fin 5 → (Fin 4 → Bool) → Bool := fun i x => C.bit i (pt x)
  have hb : ∀ i, ∀ v w, ARealised v → ARealised w →
      C.bit i (aop v w) = C.g i (C.bit i v) (C.bit i w) := fun i v w hv hw => C.bit_aop hv hw i
  have hf : ∀ i x y, f i (x ⊓ y) = C.g i (f i x) (f i y) := fun i x y => by
    simp only [f, ← pt_inf]; exact hb i _ _ (pt_realised x) (pt_realised y)
  let m : Fin 5 → Fin 4 → Bool := fun i =>
    (Finset.univ.filter (fun y => f i y = f i ⊤)).inf id
  have hm : ∀ i x, f i x = f i ⊤ ↔ le4 (m i) x = true := fun i x => by
    rw [← le_iff_le4]; exact filter_form (f i) (C.g i) (hf i) x
  -- an existence mode
  obtain ⟨ie, hie⟩ : ∃ ie, C.bit ie eA ≠ C.bit ie (pt ⊤) := by
    by_contra h
    simp only [not_exists, not_not] at h
    have := hC _ _ eA_realised (pt_realised ⊤) (C.code_eq_of_bits h)
    rw [proj_pt] at this
    exact absurd this (by decide)
  have hEe : ∀ x, f ie x = f ie ⊤ := E_type (C.bit ie) (C.g ie) (hb ie) hie
  have he : ∀ x, le4 (m ie) x = true := fun x => (hm ie x).1 (hEe x)
  have hinj : Function.Injective (fun x : Fin 4 → Bool => fun i => le4 (m i) x) := by
    intro x y hxy
    have hcode : C.code (pt x) = C.code (pt y) := C.code_eq_of_bits fun i => by
      have h := congrFun hxy i
      exact bool_iff_eq _ _ (f i ⊤) (by
        show f i x = f i ⊤ ↔ f i y = f i ⊤
        rw [hm, hm]; exact Iff.of_eq (congrArg (· = true) h))
    have := hC _ _ (pt_realised x) (pt_realised y) hcode
    rw [proj_pt, proj_pt] at this
    exact (Prod.ext_iff.1 this).2
  obtain ⟨J, hJ, hJinj⟩ := comb m ie he hinj
  -- the other modes do not separate the vacuum
  have hvac : ∀ i, i ≠ ie → C.bit i eA = f i ⊤ := fun i hi => by
    by_contra h
    have := (hm i _).1 (E_type (C.bit i) (C.g i) (hb i) h (fun _ => false))
    rw [hJ i hi, le4_sing_false] at this
    exact Bool.false_ne_true this
  -- the relabelling
  let ρf : Fin 5 → Fin 5 := fun i => if i = ie then 0 else (J i).succ
  have hρ : Function.Injective ρf := by
    intro i i' h
    by_cases hi : i = ie <;> by_cases hi' : i' = ie <;>
      simp only [ρf, hi, hi', ↓reduceIte] at h
    · rw [hi, hi']
    · exact absurd h.symm (Fin.succ_ne_zero _)
    · exact absurd h (Fin.succ_ne_zero _)
    · exact hJinj i i' hi hi' (Fin.succ_injective _ h)
  let ρ : Fin 5 ≃ Fin 5 := Equiv.ofBijective ρf (Finite.injective_iff_bijective.1 hρ)
  refine ⟨ρ, fun i => if i = ie then !(f ie ⊤) else f i ⊤, fun v hv i => ?_⟩
  have hok := aokb_of hv
  show C.bit i v = _
  have hmem : decide (ρ i ∈ occ v) = occBool v (ρf i) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact mem_occ v _
  rw [hmem]
  cases h0 : v 0
  · rw [eq_eA v hok h0]
    have hocc : ∀ k, occBool eA k = false := by decide
    rw [hocc]
    by_cases hi : i = ie
    · subst hi
      simp only [↓reduceIte, Bool.xor_false]
      revert hie; show C.bit i eA ≠ f i ⊤ → _
      cases C.bit i eA <;> cases f i ⊤ <;> simp
    · simp only [hi, ↓reduceIte, Bool.xor_false]
      exact hvac i hi
  · have hv' : C.bit i v = f i (fun j => v j.succ.succ) := by
      rw [mode_self (C.bit i) (C.g i) (hb i) hv, self_pt v hok h0]
    rw [hv']
    by_cases hi : i = ie
    · subst hi
      have : occBool v 0 = v 0 := rfl
      simp only [ρf, ↓reduceIte, this, h0, hEe]
      cases f i ⊤ <;> rfl
    · have hocc : occBool v (J i).succ = !v (J i).succ.succ := by
        generalize J i = j; fin_cases j <;> rfl
      simp only [ρf, hi, ↓reduceIte, hocc]
      have key := hm i (fun j => v j.succ.succ)
      rw [hJ i hi, le4_sing] at key
      revert key
      generalize f i (fun j => v j.succ.succ) = a
      generalize f i ⊤ = c
      cases a <;> cases c <;> cases v (J i).succ.succ <;> simp

/-- **With the vacuum as the empty registration the polarity is fixed**: a faithful five-mode
Fock carrier whose code of the empty registration is the vacuum `∅` is `occ` up to a
permutation of the modes. -/
theorem fock_unique_vacuum (C : FockCarrier 5) (hC : C.Faithful) (hvac : C.code eA = ∅) :
    ∃ ρ : Fin 5 ≃ Fin 5, ∀ v, ARealised v → ∀ i, (i ∈ C.code v ↔ ρ i ∈ occ v) := by
  obtain ⟨ρ, p, h⟩ := fock_unique C hC
  have hp : ∀ i, p i = false := fun i => by
    have := h eA eA_realised i
    rw [hvac, occ_eA] at this
    simpa using this.symm
  refine ⟨ρ, fun v hv i => ?_⟩
  have := h v hv i
  rw [hp, Bool.false_xor] at this
  exact decide_eq_decide.1 this


/-! ## 4. Why the carrier must compose mode by mode

On the five-mode Fock space of `ParitySector`, every second-quantised lift of a diagonal
one-particle operator, dΓ(τ) = Σ_p τ_p a_p† a_p, acts on each basis state by the sum over its
occupied modes (when the creation/annihilation signs are normalised, a_p† a_p is the number
operator). So the dynamics reads a carrier state only through which modes are occupied, one mode
at a time. The premise used above, that the carrier of a join is computed mode by mode from the
carriers of the parts, is the statement that the carrier of a composite is the Fock product of
the carriers; for the joint record the occupation of mode p in the composite is "p occupied in
either part" (union), which is what `occCarrier` does. -/

section Number

variable {K : Type*} [Field K]

open ToE.ParitySector in
/-- a_p† a_p multiplies the component at `T` by its sign factor when `p ∈ T`, else kills it. -/
theorem number_apply (σc σa : State → K) (p : Fin 5) (f : Fock K) (T : State) :
    (creation σc p * annihilation σa p) f T =
      if p ∈ T then σc T * σa (T.erase p) * f T else 0 := by
  simp only [Module.End.mul_apply, creation, annihilation, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.notMem_erase, ↓reduceIte]
  split_ifs with h
  · rw [Finset.insert_erase h, mul_assoc]
  · rfl

open ToE.ParitySector in
/-- **A diagonal second-quantised lift counts occupied modes**: with normalised signs,
dΓ(diag τ) multiplies the component at `T` by `Σ_{p ∈ T} τ_p`. -/
theorem dGamma_diag_apply (σc σa : State → K)
    (hσ : ∀ p T, p ∈ T → σc T * σa (T.erase p) = 1) (τ : Fin 5 → K) (f : Fock K) (T : State) :
    (BilinearLift.dGamma (fun p => annihilation σa p) (fun p => creation σc p)
      (fun p q => if p = q then τ p else 0)) f T = (∑ p ∈ T, τ p) * f T := by
  simp only [BilinearLift.dGamma, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h0 : ∑ p ∈ Finset.univ.filter (fun p => p ∉ T), (τ p • (creation σc p *
      annihilation σa p)) f T = 0 := Finset.sum_eq_zero fun p hp => by
    rw [LinearMap.smul_apply, Pi.smul_apply, number_apply]
    simp [(Finset.mem_filter.1 hp).2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, number_apply]
  simp [hp, hσ p T hp]

open ToE.ParitySector in
/-- On a basis state the number operator of mode `p` has eigenvalue 1 if `p` is occupied and 0
otherwise: the occupation of each mode is read independently of the others. -/
theorem number_e (σc σa : State → K) (hσ : ∀ p T, p ∈ T → σc T * σa (T.erase p) = 1)
    (p : Fin 5) (S : State) :
    (BilinearLift.dGamma (fun q => annihilation σa q) (fun q => creation σc q)
      (fun q r => if q = r then (if q = p then (1 : K) else 0) else 0)) (ToE.ParitySector.e S) =
      (if p ∈ S then (1 : K) else 0) • ToE.ParitySector.e S := by
  funext T
  rw [dGamma_diag_apply σc σa hσ, Finset.sum_ite_eq', Pi.smul_apply, smul_eq_mul]
  simp only [ToE.ParitySector.e]
  split_ifs with h1 h2 h2 <;> simp_all

/-- The joint record of two parts: the occupation of each mode of the composite is the `∨` of the
parts' occupations of that mode (union of occupied sets), so every number operator of the
composite is read from the same mode of the parts. -/
theorem union_modewise (S T : ToE.ParitySector.State) (p : Fin 5) :
    p ∈ S ∪ T ↔ (decide (p ∈ S) || decide (p ∈ T)) = true := by
  simp [Finset.mem_union]

end Number

/-! ## 5. What O is under reading (b) -/

/-- **O is exactly a split of the possibilities into two existing parts.** -/
theorem O_iff_split (s : System) :
    CondO s ↔ ∃ (α β : Type) (_ : Nonempty α) (_ : Nonempty β), Nonempty (s.Ω ≃ α ⊕ β) := by
  classical
  constructor
  · rintro ⟨a, b, hab⟩
    exact ⟨{x // x = a}, {x // ¬ x = a}, ⟨⟨a, rfl⟩⟩, ⟨⟨b, fun h => hab h.symm⟩⟩,
      ⟨(Equiv.sumCompl (fun x => x = a)).symm⟩⟩
  · rintro ⟨α, β, ⟨x⟩, ⟨y⟩, ⟨φ⟩⟩
    exact ⟨φ.symm (.inl x), φ.symm (.inr y), fun h => by
      have := congrArg φ h; simp at this⟩

/-- The same, with the parts as systems: O holds iff the possibilities of `s` are those of a join
of two existing systems. -/
theorem O_iff_join_possibilities (s : System) :
    CondO s ↔ ∃ s₁ s₂ : System, CondE s₁ ∧ CondE s₂ ∧ Nonempty (s.Ω ≃ (join s₁ s₂).Ω) := by
  rw [O_iff_split]
  constructor
  · rintro ⟨α, β, hα, hβ, hφ⟩
    exact ⟨⟨α, Empty, fun _ _ _ => False⟩, ⟨β, Empty, fun _ _ _ => False⟩, hα, hβ, hφ⟩
  · rintro ⟨s₁, s₂, h₁, h₂, hφ⟩
    exact ⟨s₁.Ω, s₂.Ω, h₁, h₂, hφ⟩

theorem aop_self_of_O : ∀ v : AStatus, v 1 = true → aop v v = v := by decide

/-- **Status level: O holds iff the status is that of a join of two existing systems.** -/
theorem O_iff_status_of_join {s : System} {t : Nat} {v : AStatus} (hs : ARealises s t v) :
    CondO s ↔ ∃ s₁ s₂ : System, CondE s₁ ∧ CondE s₂ ∧ ARealises (join s₁ s₂) t v := by
  constructor
  · intro hO
    refine ⟨s, s, E_of_O hO, E_of_O hO, ?_⟩
    have := aug_compositional hs hs
    rwa [aop_self_of_O v (hs.2.1.1 hO)] at this
  · rintro ⟨s₁, s₂, h₁, h₂, h⟩
    exact hs.2.1.2 (h.2.1.1 (O_join_of_nonempty h₁ h₂))

/-- Isomorphism of systems: possibilities and marks matched, registration preserved. -/
structure SysIso (s s' : System) where
  eΩ : s.Ω ≃ s'.Ω
  eΛ : s.Λ ≃ s'.Λ
  reg : ∀ a l t, s.reg a l t ↔ s'.reg (eΩ a) (eΛ l) t

/-- Two possibilities sharing one mark. -/
def shared : System := ⟨Bool, Unit, fun _ _ _ => True⟩

theorem shared_O : CondO shared := ⟨true, false, fun h => Bool.noConfusion h⟩

/-- **But not up to isomorphism**: `shared` has O, yet is isomorphic to no join of two existing
systems (a join registers no mark from both sides). So O is a split of the possibilities, not a
decomposition of the system. -/
theorem shared_not_join :
    ¬ ∃ s₁ s₂ : System, CondE s₁ ∧ CondE s₂ ∧ Nonempty (SysIso shared (join s₁ s₂)) := by
  rintro ⟨s₁, s₂, ⟨a₁⟩, ⟨a₂⟩, ⟨φ⟩⟩
  have h1 := (φ.reg (φ.eΩ.symm (.inl a₁)) () 0).1 trivial
  have h2 := (φ.reg (φ.eΩ.symm (.inr a₂)) () 0).1 trivial
  erw [φ.eΩ.apply_symm_apply] at h1 h2
  cases hl : φ.eΛ () with
  | inl l => rw [hl] at h2; exact h2
  | inr l => rw [hl] at h1; exact h1

/-- Reading (b) does not see O: a status and its self-join, which differ exactly in O when the
status has one possibility, have the same `occ` code; O is the second threshold of the count of
existing parts (`OInCarrier.E_O_of_count`). -/
theorem occ_blind_O : ∀ v : AStatus, aokb v = true → occ (aop v v) = occ v := by
  intro v _; rw [occ_aop, Finset.union_self]

end ToE.CarrierComposes
