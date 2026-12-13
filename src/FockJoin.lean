import Mathlib
import CarrierComposes

/-!
# Why the carrier of a join is computed mode by mode, and what blocks deriving it

`CarrierComposes` proved that a *Fock carrier* (mode `i` of a join's code is a fixed function of
mode `i` of the parts' codes) cannot record O, needs exactly five modes, and is `occ` up to
relabelling and polarity. Its premise, that the carrier of a join is computed mode by mode, was
stated, not derived. This file locates that premise exactly.

## What is proved

**1. Records of single coordinates compose mode by mode.**
* `aop_coord`: every coordinate other than O composes under joins by a function of that same
  coordinate of the parts (E by `∨`, R, A, C, F by `∧`). `O_join_reads_E`, `O_not_coordwise`:
  O does not; its join value reads E as well.
* `LocalRecord`, `LocalCarrier`: a mode is a *mode-local record* when on realised statuses it is a
  single coordinate, possibly negated. `LocalCarrier.toFock`: a carrier all of whose modes are
  mode-local records of non-O coordinates **is** a Fock carrier.
* `O_record_not_modewise`: a mode recording O composes by no rule on that mode.
* `fock_is_local`: conversely every faithful five-mode Fock carrier is such a carrier (from
  `CarrierComposes.fock_unique`). So among faithful five-mode carriers, "Fock" and "every mode is
  a mode-local record of a non-O coordinate" coincide.
* Combined modes: `RA_modewise`, `RA_not_local`: `R ∧ A` composes mode by mode but records no
  single coordinate, so mode-by-mode composition alone does not force single coordinates (only
  faithfulness with five modes does). `RxorC_not_modewise`: `R xor C` composes by no rule.

**2. The dichotomy: independent modes cannot record O; dependent ones can.**
* `Compositional φ op`: the code of a join is `op` of the parts' codes. `Independent φ op`: the
  occupation of mode `i` in the joint code does not depend on the other modes' occupations in the
  parts. `FactorwiseOn φ op`: `op` acts on the realised codes as a product of maps
  `Bool × Bool → Bool`, one per mode (a factorwise map on the tensor factors of `Bool^k`).
* `independent_iff_factorwiseOn`: independence is exactly factorwise action.
  `fock_of_independent`: a compositional independent code is a Fock carrier.
* `independent_forgets_O`: an independent compositional code gives the one-point status and its
  self-join the same code, for any number of modes.
* `code5_dependent`: `OInCarrier.code5` with `op5` is compositional, faithful on all 21 augmented
  statuses (so records O) with five modes, and not independent.
* `dichotomy`: both together. A compositional code records O only if its combination is not
  factorwise; such codes exist with five modes.

**3. Number operators do not supply independence.**
* `numOp`, `occN`, `occN_eq`: the diagonal entry of the number operator N_p on the basis state
  `e S` is `1` if `p ∈ S`, else `0` (from `CarrierComposes.number_e`).
* `fock_of_numberLocal`: if the N_p-reading of the joint record is a function of the N_p-readings
  of the parts' records (for each `p`), the record is a Fock carrier; hence
  `numberLocal_forgets_O`, and with faithfulness it is `occ` up to relabelling and polarity
  (`numberLocal_unique`).
* `number_blind`, `code5_not_numberLocal`: but every basis state is an eigenstate of every N_p
  whatever the combination map is, and the O-recording code `code5` (transported to Fock basis
  states, `c5`, with its combination `comb5`) has every joint record an N_p-eigenstate while
  failing number locality. So the commuting number operators and `dGamma_diag_apply` constrain
  how a state is *read*, not how two records are *combined*.

## Verdict

Mode-by-mode composition is derived from one premise: **independence of the modes under joining**
(the occupation of mode `i` in the joint record is fixed by mode `i` of the parts). Equivalently:
every mode records one coordinate of the augmented status that is itself local under joins. The
coordinates E, R, A, C, F are local (`aop_coord`); O is not (its join reads E). With
independence the carrier is Fock, cannot record O, and is `occ`. Without independence O can be
recorded (`code5`). Nothing in the repository's operator results (`number_e`,
`dGamma_diag_apply`, commuting number operators) forces independence: they hold equally for the
dependent combination `comb5` (`number_blind`). Independence remains a premise: it is the
statement that the joint record is the Fock (tensor) product of the parts' records, i.e. that
joining acts factorwise on the five two-state factors.
-/

namespace ToE.FockJoin

open ToE.SixConditions ToE.CarrierDistinctions ToE.StatusStructure ToE.OInCarrier
  ToE.CarrierComposes

theorem realised_aop {v w : AStatus} (hv : ARealised v) (hw : ARealised w) :
    ARealised (aop v w) :=
  realised_of (aop_closed v w (aokb_of hv) (aokb_of hw))

/-! ## 1. Coordinates and their join rules -/

/-- The join rule of a coordinate: E (index 0) by `∨`, every other index by `∧`. (For index 1, O,
no rule is correct: `O_not_coordwise`.) -/
def coordOp (j : Fin 6) : Bool → Bool → Bool := if j = 0 then (· || ·) else (· && ·)

/-- **Every coordinate except O composes coordinatewise under joins.** -/
theorem aop_coord (j : Fin 6) (hj : j ≠ 1) (v w : AStatus) :
    aop v w j = coordOp j (v j) (w j) := by
  fin_cases j
  · rfl
  · exact absurd rfl hj
  all_goals rfl

/-- O of a join reads E of the parts. -/
theorem O_join_reads_E (v w : AStatus) : aop v w 1 = (v 1 || w 1 || (v 0 && w 0)) := rfl

/-- **O composes by no rule on O alone**: the empty status and the one-point status both have
O false, but joining the one-point status with the empty one keeps O false while joining it with
itself makes O true. -/
theorem O_not_coordwise : ¬ ∃ g : Bool → Bool → Bool,
    ∀ v w, ARealised v → ARealised w → aop v w 1 = g (v 1) (w 1) := by
  rintro ⟨g, hg⟩
  have h1 := hg uA uA uA_realised uA_realised
  have h2 := hg eA uA eA_realised uA_realised
  rw [aop_facts.2.2.1] at h1
  rw [aop_facts.1] at h2
  have e1 : tA 1 = true := rfl
  have e2 : uA 1 = false := rfl
  have e3 : eA 1 = false := rfl
  rw [e1, e2] at h1
  rw [e2, e3] at h2
  exact absurd (h1.trans h2.symm) (by decide)

/-! ### Mode-local records -/

/-- Mode `b` records coordinate `c` with polarity `p`: on realised statuses it is `c` (if `p` is
false) or its negation (if `p` is true). -/
def LocalRecord (b : AStatus → Bool) (c : Fin 6) (p : Bool) : Prop :=
  ∀ v, ARealised v → b v = xor p (v c)

theorem xor_xor_self (p x : Bool) : xor p (xor p x) = x := by cases p <;> cases x <;> rfl

/-- A mode-local record of a non-O coordinate combines by a rule on that mode alone. -/
theorem LocalRecord.aop {b : AStatus → Bool} {c : Fin 6} {p : Bool} (h : LocalRecord b c p)
    (hc : c ≠ 1) {v w : AStatus} (hv : ARealised v) (hw : ARealised w) :
    b (aop v w) = xor p (coordOp c (xor p (b v)) (xor p (b w))) := by
  rw [h _ (realised_aop hv hw), h v hv, h w hw, aop_coord c hc, xor_xor_self, xor_xor_self]

/-- **A mode recording O is not a mode-wise mode**: no rule on that mode computes it on joins. -/
theorem O_record_not_modewise {b : AStatus → Bool} {p : Bool} (h : LocalRecord b 1 p) :
    ¬ ∃ g : Bool → Bool → Bool, ∀ v w, ARealised v → ARealised w →
      b (aop v w) = g (b v) (b w) := by
  rintro ⟨g, hg⟩
  have hs := mode_self b g hg uA_realised
  rw [aop_facts.2.2.1, h uA uA_realised, h tA tA_realised] at hs
  have e1 : tA 1 = true := rfl
  have e2 : uA 1 = false := rfl
  rw [e1, e2] at hs
  cases p <;> exact absurd hs (by decide)

/-- A carrier each of whose modes is a mode-local record of some coordinate. -/
structure LocalCarrier (k : Nat) where
  code : AStatus → Finset (Fin k)
  coord : Fin k → Fin 6
  pol : Fin k → Bool
  record : ∀ i, LocalRecord (fun v => decide (i ∈ code v)) (coord i) (pol i)

/-- **A carrier of mode-local records of non-O coordinates is a Fock carrier.** -/
def LocalCarrier.toFock {k : Nat} (L : LocalCarrier k) (hL : ∀ i, L.coord i ≠ 1) :
    FockCarrier k where
  code := L.code
  g := fun i a b => xor (L.pol i) (coordOp (L.coord i) (xor (L.pol i) a) (xor (L.pol i) b))
  modewise := fun v w hv hw i => by
    rw [← (L.record i).aop (hL i) hv hw]
    simp

theorem LocalCarrier.toFock_code {k : Nat} (L : LocalCarrier k) (hL : ∀ i, L.coord i ≠ 1) :
    (L.toFock hL).code = L.code := rfl

/-- Coordinate read by mode `j` of `occ`, and its polarity. -/
def occCoord : Fin 5 → Fin 6 := ![0, 2, 3, 4, 5]
def occPol : Fin 5 → Bool := ![false, true, true, true, true]

theorem occBool_coord : ∀ (v : AStatus) (j : Fin 5), occBool v j = xor (occPol j) (v (occCoord j)) :=
  by decide

theorem occCoord_ne : ∀ j, occCoord j ≠ 1 := by decide

/-- **Every faithful five-mode Fock carrier is a carrier of mode-local records of non-O
coordinates.** -/
theorem fock_is_local (C : FockCarrier 5) (hC : C.Faithful) :
    ∃ (coord : Fin 5 → Fin 6) (pol : Fin 5 → Bool), (∀ i, coord i ≠ 1) ∧
      ∀ i, LocalRecord (fun v => decide (i ∈ C.code v)) (coord i) (pol i) := by
  obtain ⟨ρ, p, h⟩ := fock_unique C hC
  refine ⟨fun i => occCoord (ρ i), fun i => xor (p i) (occPol (ρ i)), fun i => occCoord_ne _,
    fun i v hv => ?_⟩
  have hmem : decide (ρ i ∈ occ v) = occBool v (ρ i) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact mem_occ v _
  show decide (i ∈ C.code v) = _
  rw [h v hv i, hmem, occBool_coord, Bool.xor_assoc]

/-! ### Combined modes -/

/-- The mode `R ∧ A`. -/
def rAndA (v : AStatus) : Bool := v 2 && v 3

/-- **`R ∧ A` composes mode by mode** (by `∧`), on all statuses. -/
theorem RA_modewise (v w : AStatus) : rAndA (aop v w) = (rAndA v && rAndA w) := by
  simp only [rAndA, aop]
  show (v 2 && w 2 && (v 3 && w 3)) = (v 2 && v 3 && (w 2 && w 3))
  cases v 2 <;> cases w 2 <;> cases v 3 <;> cases w 3 <;> rfl

theorem RA_not_local_aux : ∀ (c : Fin 6) (p : Bool),
    ¬ ∀ v : AStatus, aokb v = true → rAndA v = xor p (v c) := by decide

/-- **…but `R ∧ A` records no single coordinate.** So mode-by-mode composition does not by
itself force modes to be single coordinates; faithfulness with five modes does
(`fock_is_local`). -/
theorem RA_not_local (c : Fin 6) (p : Bool) : ¬ LocalRecord rAndA c p := fun h =>
  RA_not_local_aux c p fun v hv => h v (realised_of hv)

/-- The mode `R xor C`. -/
def rXorC (v : AStatus) : Bool := xor (v 2) (v 4)

/-- **`R xor C` composes by no rule on that mode.** -/
theorem RxorC_not_modewise : ¬ ∃ g : Bool → Bool → Bool, ∀ v w, ARealised v → ARealised w →
    rXorC (aop v w) = g (rXorC v) (rXorC w) := by
  rintro ⟨g, hg⟩
  let x : Fin 4 → Bool := ![true, false, false, false]
  let y : Fin 4 → Bool := ![false, false, true, false]
  have h1 := hg (pt x) (pt y) (pt_realised x) (pt_realised y)
  have h2 := hg (pt x) (pt x) (pt_realised x) (pt_realised x)
  have a1 : rXorC (aop (pt x) (pt y)) = false := by decide
  have a2 : rXorC (aop (pt x) (pt x)) = true := by decide
  have bx : rXorC (pt x) = true := by decide
  have by' : rXorC (pt y) = true := by decide
  rw [a1, bx, by'] at h1
  rw [a2, bx] at h2
  exact absurd (h1.trans h2.symm) (by decide)

/-! ## 2. Independence of modes and the dichotomy -/

section Codes

variable {k : Nat}

/-- The code of a join is `op` of the parts' codes. -/
def Compositional (φ : AStatus → (Fin k → Bool)) (op : (Fin k → Bool) → (Fin k → Bool) →
    (Fin k → Bool)) : Prop :=
  ∀ v w, ARealised v → ARealised w → φ (aop v w) = op (φ v) (φ w)

/-- On the realised codes, `op` is a product of maps `Bool × Bool → Bool`, one per mode. -/
def FactorwiseOn (φ : AStatus → (Fin k → Bool)) (op : (Fin k → Bool) → (Fin k → Bool) →
    (Fin k → Bool)) : Prop :=
  ∃ h : Fin k → Bool → Bool → Bool, ∀ v w, ARealised v → ARealised w → ∀ i,
    op (φ v) (φ w) i = h i (φ v i) (φ w i)

/-- **Independence of modes**: the occupation of mode `i` in the combined code depends only on the
occupations of mode `i` in the two codes, not on any other mode. -/
def Independent (φ : AStatus → (Fin k → Bool)) (op : (Fin k → Bool) → (Fin k → Bool) →
    (Fin k → Bool)) : Prop :=
  ∀ v w v' w', ARealised v → ARealised w → ARealised v' → ARealised w' → ∀ i,
    φ v i = φ v' i → φ w i = φ w' i → op (φ v) (φ w) i = op (φ v') (φ w') i

/-- **Independence is exactly factorwise action.** -/
theorem independent_iff_factorwiseOn (φ : AStatus → (Fin k → Bool))
    (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool)) :
    Independent φ op ↔ FactorwiseOn φ op := by
  classical
  constructor
  · intro hI
    let P : Fin k → Bool → Bool → Prop := fun i a b =>
      ∃ q : AStatus × AStatus, ARealised q.1 ∧ ARealised q.2 ∧ φ q.1 i = a ∧ φ q.2 i = b
    refine ⟨fun i a b => if hx : P i a b then op (φ hx.choose.1) (φ hx.choose.2) i else false,
      fun v w hv hw i => ?_⟩
    have hx : P i (φ v i) (φ w i) := ⟨(v, w), hv, hw, rfl, rfl⟩
    dsimp only
    split
    · next hx' =>
      obtain ⟨h1, h2, h3, h4⟩ := hx'.choose_spec
      exact hI v w _ _ hv hw h1 h2 i h3.symm h4.symm
    · exact absurd hx ‹_›
  · rintro ⟨h, hh⟩ v w v' w' hv hw hv' hw' i e1 e2
    rw [hh v w hv hw, hh v' w' hv' hw', e1, e2]

/-- Bits to occupied-mode sets. -/
def toSet (c : Fin k → Bool) : Finset (Fin k) := Finset.univ.filter (fun i => c i = true)

theorem decide_mem_toSet (c : Fin k → Bool) (i : Fin k) : decide (i ∈ toSet c) = c i := by
  simp [toSet]

/-- **A compositional code with independent modes is a Fock carrier.** -/
noncomputable def fock_of_independent (φ : AStatus → (Fin k → Bool))
    (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool))
    (hc : Compositional φ op) (hI : Independent φ op) : FockCarrier k where
  code := fun v => toSet (φ v)
  g := ((independent_iff_factorwiseOn φ op).1 hI).choose
  modewise := fun v w hv hw i => by
    rw [decide_mem_toSet, decide_mem_toSet, ← ((independent_iff_factorwiseOn φ op).1 hI).choose_spec
      v w hv hw i, ← hc v w hv hw, ← decide_mem_toSet (φ (aop v w)) i, decide_eq_true_iff]

/-- Conversely a Fock carrier, read as bits, has independent modes for any compositional
combination of its codes. -/
theorem independent_of_fock (C : FockCarrier k)
    (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool))
    (hc : Compositional (fun v i => C.bit i v) op) :
    Independent (fun v i => C.bit i v) op := by
  intro v w v' w' hv hw hv' hw' i e1 e2
  rw [← hc v w hv hw, ← hc v' w' hv' hw']
  show C.bit i (aop v w) = C.bit i (aop v' w')
  rw [C.bit_aop hv hw, C.bit_aop hv' hw']
  exact congrArg₂ _ e1 e2

/-- **Independent modes cannot record O**: an independent compositional code, with any number of
modes, gives the one-point status and its self-join the same code. -/
theorem independent_forgets_O (φ : AStatus → (Fin k → Bool))
    (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool))
    (hc : Compositional φ op) (hI : Independent φ op) : φ uA = φ tA := by
  obtain ⟨h, hh⟩ := (independent_iff_factorwiseOn φ op).1 hI
  obtain ⟨f1, f2, f3, f4⟩ := aop_facts
  funext j
  have e1 := hh eA uA eA_realised uA_realised j
  have e2 := hh eA tA eA_realised tA_realised j
  have e3 := hh uA uA uA_realised uA_realised j
  have e4 := hh tA uA tA_realised uA_realised j
  rw [← hc _ _ eA_realised uA_realised, f1] at e1
  rw [← hc _ _ eA_realised tA_realised, f2] at e2
  rw [← hc _ _ uA_realised uA_realised, f3] at e3
  rw [← hc _ _ tA_realised uA_realised, f4] at e4
  exact bool_magma (h j) (φ eA j) _ _ e1.symm e2.symm e3.symm e4.symm

/-- So a compositional code that records O (separates the one-point status from its self-join)
has dependent modes. -/
theorem records_O_dependent (φ : AStatus → (Fin k → Bool))
    (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool))
    (hc : Compositional φ op) (hO : φ uA ≠ φ tA) : ¬ Independent φ op :=
  fun hI => hO (independent_forgets_O φ op hc hI)

end Codes

/-- **`code5` records all six coordinates with five modes, compositionally, with dependent
modes.** -/
theorem code5_dependent :
    Compositional code5 op5 ∧ Set.InjOn code5 {v | ARealised v} ∧ ¬ Independent code5 op5 := by
  obtain ⟨hinj, hc⟩ := aug_five_suffice
  refine ⟨hc, hinj, records_O_dependent code5 op5 hc fun h => ?_⟩
  exact absurd (hinj uA_realised tA_realised h) (by decide)

/-- **The dichotomy.** (i) For any number of modes, a compositional code whose modes are
independent (equivalently, whose combination acts factorwise on the two-state modes) is a Fock
carrier and cannot record O. (ii) Dropping independence, O can be recorded: `code5` is a faithful
five-mode compositional code of all 21 augmented statuses. -/
theorem dichotomy :
    (∀ {k : Nat} (φ : AStatus → (Fin k → Bool))
      (op : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool)),
      Compositional φ op → (Independent φ op ↔ FactorwiseOn φ op) ∧
        (Independent φ op → φ uA = φ tA)) ∧
    (Compositional code5 op5 ∧ Set.InjOn code5 {v | ARealised v} ∧ ¬ Independent code5 op5) :=
  ⟨fun φ op hc => ⟨independent_iff_factorwiseOn φ op, independent_forgets_O φ op hc⟩,
    code5_dependent⟩

/-! ## 3. Number operators read states; they do not combine records -/

section Number

variable {K : Type*} [Field K]

open ToE.ParitySector

/-- The number operator of mode `p` as the diagonal second-quantised lift. -/
noncomputable def numOp (σc σa : State → K) (p : Fin 5) : Module.End K (Fock K) :=
  BilinearLift.dGamma (fun q => annihilation σa q) (fun q => creation σc q)
    (fun q r => if q = r then (if q = p then (1 : K) else 0) else 0)

/-- The reading of mode `p` on the basis state `e S`: the diagonal entry of N_p. -/
noncomputable def occN (σc σa : State → K) (p : Fin 5) (S : State) : K :=
  numOp σc σa p (e S) S

theorem occN_eq (σc σa : State → K) (hσ : ∀ p T, p ∈ T → σc T * σa (T.erase p) = 1)
    (p : Fin 5) (S : State) : occN σc σa p S = if p ∈ S then 1 else 0 := by
  rw [occN, numOp, number_e σc σa hσ]
  simp [e]

theorem occN_eq_one_iff (σc σa : State → K) (hσ : ∀ p T, p ∈ T → σc T * σa (T.erase p) = 1)
    (p : Fin 5) (S : State) : occN σc σa p S = 1 ↔ p ∈ S := by
  rw [occN_eq σc σa hσ]; split_ifs with h <;> simp [h]

/-- Number locality: for each mode `p`, the N_p-reading of the joint record is a function of the
N_p-readings of the parts' records. -/
def NumberLocal (σc σa : State → K) (code : AStatus → State) : Prop :=
  ∀ p : Fin 5, ∃ G : K → K → K, ∀ v w, ARealised v → ARealised w →
    occN σc σa p (code (aop v w)) = G (occN σc σa p (code v)) (occN σc σa p (code w))

open Classical in
/-- **Number locality makes the record a Fock carrier.** -/
noncomputable def fock_of_numberLocal (σc σa : State → K)
    (hσ : ∀ p T, p ∈ T → σc T * σa (T.erase p) = 1) (code : AStatus → State)
    (hN : NumberLocal σc σa code) : FockCarrier 5 where
  code := code
  g := fun p a b => decide ((hN p).choose (if a then 1 else 0) (if b then 1 else 0) = 1)
  modewise := fun v w hv hw p => by
    have h := (hN p).choose_spec v w hv hw
    rw [occN_eq σc σa hσ, occN_eq σc σa hσ, occN_eq σc σa hσ] at h
    rw [decide_eq_true_iff]
    simp only [decide_eq_true_eq]
    rw [← h]
    split_ifs with h1 <;> simp [h1]

theorem numberLocal_forgets_O (σc σa : State → K)
    (hσ : ∀ p T, p ∈ T → σc T * σa (T.erase p) = 1) (code : AStatus → State)
    (hN : NumberLocal σc σa code) : code uA = code tA :=
  (fock_of_numberLocal σc σa hσ code hN).merges_O

/-- **With faithfulness, a number-local record is `occ` up to relabelling and polarity.** -/
theorem numberLocal_unique (σc σa : State → K)
    (hσ : ∀ p T, p ∈ T → σc T * σa (T.erase p) = 1) (code : AStatus → State)
    (hN : NumberLocal σc σa code)
    (hF : ∀ v w, ARealised v → ARealised w → code v = code w → proj v = proj w) :
    ∃ (ρ : Fin 5 ≃ Fin 5) (p : Fin 5 → Bool), ∀ v, ARealised v → ∀ i,
      decide (i ∈ code v) = xor (p i) (decide (ρ i ∈ occ v)) :=
  fock_unique (fock_of_numberLocal σc σa hσ code hN) hF

/-- **Number operators are blind to the combination**: whatever map `comb` combines records, the
joint record's basis state is an eigenstate of every N_p, with eigenvalue its occupation. -/
theorem number_blind (σc σa : State → K) (hσ : ∀ p T, p ∈ T → σc T * σa (T.erase p) = 1)
    (comb : State → State → State) (S T : State) (p : Fin 5) :
    numOp σc σa p (e (comb S T)) = (if p ∈ comb S T then (1 : K) else 0) • e (comb S T) :=
  number_e σc σa hσ p (comb S T)

/-- `code5` on Fock basis states. -/
def c5 (v : AStatus) : State := toSet (code5 v)

/-- The combination `op5`, on Fock basis states. -/
def comb5 (S T : State) : State :=
  toSet (op5 (fun i => decide (i ∈ S)) (fun i => decide (i ∈ T)))

theorem bits_toSet (c : Fin 5 → Bool) : (fun i => decide (i ∈ toSet c)) = c :=
  funext fun i => decide_mem_toSet c i

theorem c5_compositional (v w : AStatus) (hv : ARealised v) (hw : ARealised w) :
    c5 (aop v w) = comb5 (c5 v) (c5 w) := by
  rw [c5, comb5, c5, c5, bits_toSet, bits_toSet, aug_five_suffice.2 v w hv hw]

/-- **The blocker.** The O-recording code `c5`, combined by `comb5`, composes, separates the
one-point status from its self-join, and every joint record is an eigenstate of every number
operator; yet it is not number-local. So the number operators (`number_e`,
`dGamma_diag_apply`) do not force mode-by-mode composition: independence is an extra premise. -/
theorem code5_not_numberLocal (σc σa : State → K)
    (hσ : ∀ p T, p ∈ T → σc T * σa (T.erase p) = 1) :
    (∀ v w, ARealised v → ARealised w → c5 (aop v w) = comb5 (c5 v) (c5 w)) ∧
    c5 uA ≠ c5 tA ∧
    (∀ v w (p : Fin 5), numOp σc σa p (e (comb5 (c5 v) (c5 w))) =
      (if p ∈ comb5 (c5 v) (c5 w) then (1 : K) else 0) • e (comb5 (c5 v) (c5 w))) ∧
    ¬ NumberLocal σc σa c5 :=
  ⟨c5_compositional, by decide, fun v w p => number_blind σc σa hσ comb5 _ _ p,
    fun hN => absurd (numberLocal_forgets_O σc σa hσ c5 hN) (by decide)⟩

/-- Normalised signs exist (all signs `1`), so the statements above are not vacuous. -/
theorem signs_one : ∀ p (T : State), p ∈ T → (fun _ => (1 : K)) T * (fun _ => (1 : K))
    (T.erase p) = 1 := fun _ _ _ => mul_one 1

/-- `occ` with union is number-local. -/
theorem occ_numberLocal (σc σa : State → K) (hσ : ∀ p T, p ∈ T → σc T * σa (T.erase p) = 1) :
    NumberLocal σc σa occ := fun p =>
  ⟨fun a b => 1 - (1 - a) * (1 - b), fun v w _ _ => by
    simp only [occN_eq σc σa hσ, occ_aop, Finset.mem_union]
    by_cases h1 : p ∈ occ v <;> by_cases h2 : p ∈ occ w <;> simp [h1, h2]⟩

end Number

end ToE.FockJoin
