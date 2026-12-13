import Mathlib
import StatusStructure
import NullAndO
import ParitySector
import Bridges

/-!
# Where O sits: a carrier mode, or the existence threshold outside the modes?

`StatusStructure` shows that joining registrations side by side (`CarrierDistinctions.join`)
composes R, A, C, F by ∧ but does not compose O: the empty registration and one point carrying
one mark share the status `(0,1,1,1,1)` while their self-joins differ in O. This file locates the
missing information and decides which carrier reading is consistent.

## What is proved

**1. Composition becomes a function once existence is recorded.** With `CondE s := Nonempty s.Ω`:
* `E_join`: E of a join is E of either part. `O_join_iff`: O of a join holds iff O holds on either
  part, or both parts exist. (Checked against the definition of `join`: possibilities are
  `s₁.Ω ⊕ s₂.Ω`.)
* `aug_compositional`, `aug_join_function`: the augmented status `(E, O, R, A, C, F)` of a join is
  `aop` of the parts' augmented statuses, with
  `aop = (E ∨ E', O ∨ O' ∨ (E ∧ E'), R ∧ R', A ∧ A', C ∧ C', F ∧ F')`. Composition is a function.
* `arealised_iff`, `card_arealised`, `card_arealised_split`: exactly **21** augmented statuses are
  realised: 1 without existence (the empty registration, `(0,0,1,1,1,1)`: no possibility forces
  ¬O and R, A, C, F vacuously), 4 with existence but no O (one possibility), 16 with O.
  `aop_closed`, `aop_unit`: the 21 are closed under `aop`, with the empty status as unit.
  `aop_uA`: the law is not idempotent (one point joined with itself gains O).

**2. Minimal compositional encodings.**
* `aug_compositional_count_eq_five`: an injective Boolean code of the 21 that turns joins into a
  fixed operation on codes needs exactly **5** coordinates: at least 5 because 21 > 16
  (`aug_lower_bound`), and 5 suffice (`code5`: `(O, R-or-E, A, C, F)`; when O fails R holds
  automatically and its slot carries E). The induced operation on codes (`op5`) is not
  coordinatewise.
* `no_modewise_encoding`: no code in any number of **two-state** modes, each mode combining by its
  own operation on `Bool`, is injective: every such mode merges the one-point status with its
  self-join. In particular no ∧- or ∨-code exists (`no_inf_encoding`).
* `ternary_modewise`, `count_three_values`, `E_O_of_count`: E and O together are one
  **three-state** mode, the capped count of possibilities (0, 1, ≥2), combining by capped
  addition; with four two-state modes for R, A, C, F (∧) the code is faithful and mode-wise.
  E is `count ≥ 1`, O is `count ≥ 2`.
* `O_not_function_of_E_rest`: O is not redundant: one point and two points (each one mark) agree
  on E, R, A, C, F and differ in O. `E_not_function_of_status`: E is not a function of
  `(O, R, A, C, F)` either. `projection_counts`: the 21 project to 20 values of
  `(O, R, A, C, F)`, 17 of `(E, R, A, C, F)`, 16 of `(R, A, C, F)`, 3 of `(E, O)`.
  So O is determined by E plus composition history only for joins (`O_join_iff`), not in general.

**3. Fock readings** (32-state space on `Finset (Fin 5)`, vacuum `∅`, as in `ParitySector`).
* `fock4_too_small`: four modes (16 states) cannot hold the 20 statuses, the 21 augmented
  statuses, or even the 17 values of (E, R, A, C, F). `E_rest_needs_five`: the last needs five.
* Reading (b), existence as a mode (`occ`: mode 0 occupied iff E, modes 1–4 occupied iff R, A, C,
  F fail): the join is **union** of occupied modes (`occ_aop`, `occ_compositional`); the
  **vacuum is exactly non-existence** (`occ_vacuum_iff`); the realised codes are the vacuum plus
  the 16 states containing mode 0 (`occ_image`, 17 codes); it is faithful on (E, R, A, C, F)
  (`occ_faithful_E_rest`) and forgets exactly O (`occ_merges_O`).
* Reading (a), O as the fifth mode: lossless on the 20 statuses with exactly five modes
  (`CarrierDistinctions.nstar_eq_five`), but not compositional
  (`StatusStructure.no_compositional_encoding`), and it cannot see existence
  (`E_not_function_of_status`), so "vacuum = nothing exists" has no meaning in it.

**4. Other native compositions.**
* `O_withNull`, `E_withNull`: adding NULL makes O equal to existence (from `NullAndO`).
* `E_prod`, `O_prod`, `count_prod_law`: under the product of systems (`Bridges.prod`) (E, O)
  composes too, as capped multiplication of the count. But `prod_not_compositional`: under the
  product the augmented status as a whole does not compose (R of a product depends on whether
  a factor registers anything).

## Verdict (premises explicit)

* O is not an independent two-state mode under composition. Composition-preserving records
  see (E, O) as one three-state occupancy count (none / one / many); E is its first threshold
  and O its second.
* **Five two-state modes** arise in two inequivalent ways:
  (a) record `(O, R, A, C, F)` losslessly: five modes, not compositional, blind to existence;
  (b) record `(E, R, A, C, F)` compositionally: five modes (existence + four failure modes),
  join = union, vacuum = nothing exists, 17 realised codes, O forgotten.
  Recording all of (E, O, R, A, C, F) needs five Boolean coordinates by count alone, but then
  composition is not mode by mode; mode by mode it needs four two-state modes plus one
  three-state mode.
* So "five" survives every reading, but what the fifth mode is depends on the premise: it is O
  iff the carrier must record the single-replay status losslessly; it is existence (with the
  vacuum as nothing) iff the carrier must compose mode by mode with two-state modes and records
  only compositional data. "Four modes plus existence outside the modes" is reading (b); counting
  existence as a mode gives five.

## What stays open

* Which premise (lossless status vs mode-wise composition) the carrier must satisfy is not
  decided here; it is the bridge.
* Reading (b) puts failures, not truths, of R, A, C, F in the occupied modes so that the vacuum
  is the empty registration; the all-true reading makes the join an intersection instead.
* Sequential composition over replays was not found as a native operation on systems and is not
  tested.
-/

namespace ToE.OInCarrier

open ToE.SixConditions ToE.CarrierDistinctions ToE.StatusStructure

/-! ## 1. Existence and the join -/

/-- Existence: at least one possibility. -/
def CondE (s : System) : Prop := Nonempty s.Ω

theorem E_join (s₁ s₂ : System) : CondE (join s₁ s₂) ↔ CondE s₁ ∨ CondE s₂ :=
  nonempty_sum

theorem E_of_O {s : System} (h : CondO s) : CondE s := ⟨h.choose⟩

/-- **O on a join**: either part has O, or both parts exist. -/
theorem O_join_iff (s₁ s₂ : System) :
    CondO (join s₁ s₂) ↔ CondO s₁ ∨ CondO s₂ ∨ (CondE s₁ ∧ CondE s₂) := by
  constructor
  · rintro ⟨a | a, b | b, h⟩
    · exact .inl ⟨a, b, fun e => h (congrArg _ e)⟩
    · exact .inr (.inr ⟨⟨a⟩, ⟨b⟩⟩)
    · exact .inr (.inr ⟨⟨b⟩, ⟨a⟩⟩)
    · exact .inr (.inl ⟨a, b, fun e => h (congrArg _ e)⟩)
  · rintro (h | h | ⟨h₁, h₂⟩)
    · exact O_join _ _ h
    · exact O_join_right h
    · exact O_join_of_nonempty h₁ h₂

/-! ## The augmented status `(E, O, R, A, C, F)` -/

/-- Augmented status: index 0 is E, indices 1..5 are O, R, A, C, F. -/
abbrev AStatus := Fin 6 → Bool

def ARealises (s : System) (t : Nat) (v : AStatus) : Prop :=
  (CondE s ↔ v 0 = true) ∧ Realises s t (Fin.tail v)

def ARealised (v : AStatus) : Prop := ∃ (s : System) (t : Nat), ARealises s t v

/-- The composition law on augmented statuses. -/
def aop (v w : AStatus) : AStatus :=
  ![v 0 || w 0, v 1 || w 1 || (v 0 && w 0), v 2 && w 2, v 3 && w 3, v 4 && w 4, v 5 && w 5]

/-- **The augmented status composes**: the join of registrations with augmented statuses `v`,
`w` has augmented status `aop v w`. -/
theorem aug_compositional {s₁ s₂ : System} {t : Nat} {v w : AStatus}
    (h₁ : ARealises s₁ t v) (h₂ : ARealises s₂ t w) : ARealises (join s₁ s₂) t (aop v w) := by
  obtain ⟨e₁, o₁, r₁, a₁, c₁, f₁⟩ := h₁
  obtain ⟨e₂, o₂, r₂, a₂, c₂, f₂⟩ := h₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show _ ↔ (v 0 || w 0) = true
    rw [E_join, Bool.or_eq_true]; exact or_congr e₁ e₂
  · show _ ↔ (v 1 || w 1 || (v 0 && w 0)) = true
    rw [O_join_iff, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, or_assoc]
    exact or_congr o₁ (or_congr o₂ (and_congr e₁ e₂))
  · show _ ↔ (v 2 && w 2) = true
    rw [R_join, Bool.and_eq_true]; exact and_congr r₁ r₂
  · show _ ↔ (v 3 && w 3) = true
    rw [A_join, Bool.and_eq_true]; exact and_congr a₁ a₂
  · show _ ↔ (v 4 && w 4) = true
    rw [C_join, Bool.and_eq_true]; exact and_congr c₁ c₂
  · show _ ↔ (v 5 && w 5) = true
    rw [F_join, Bool.and_eq_true]; exact and_congr f₁ f₂

theorem ARealises.unique {s : System} {t : Nat} {v w : AStatus}
    (hv : ARealises s t v) (hw : ARealises s t w) : v = w := by
  obtain ⟨e₁, o₁, r₁, a₁, c₁, f₁⟩ := hv
  obtain ⟨e₂, o₂, r₂, a₂, c₂, f₂⟩ := hw
  have k : ∀ {P : Prop} {a b : Bool}, (P ↔ a = true) → (P ↔ b = true) → a = b := by
    intro P a b ha hb; rw [Bool.eq_iff_iff, ← ha, ← hb]
  funext i
  fin_cases i
  · exact k e₁ e₂
  · exact k o₁ o₂
  · exact k r₁ r₂
  · exact k a₁ a₂
  · exact k c₁ c₂
  · exact k f₁ f₂

/-- So composition is a function on augmented statuses. -/
theorem aug_join_function {s₁ s₂ : System} {t : Nat} {v w u : AStatus}
    (h₁ : ARealises s₁ t v) (h₂ : ARealises s₂ t w) (h : ARealises (join s₁ s₂) t u) :
    u = aop v w :=
  h.unique (aug_compositional h₁ h₂)

/-! ## 2. The realised augmented statuses -/

/-- Explicit test: the empty status; or E without O (R holds, C forces A, ¬C forces F);
or E with O. -/
def aokb (v : AStatus) : Bool :=
  (!v 0 && !v 1 && v 2 && v 3 && v 4 && v 5) ||
  (v 0 && !v 1 && v 2 && (!v 4 || v 3) && (v 4 || v 5)) ||
  (v 0 && v 1)

/-- With no possibility, O fails and R, A, C, F hold vacuously. -/
theorem empty_status {s : System} (hE : ¬ CondE s) (t : Nat) :
    ¬ CondO s ∧ RAt s t ∧ AAt s t ∧ CAt s t ∧ FAt s t := by
  have : IsEmpty s.Ω := not_nonempty_iff.1 hE
  exact ⟨fun h => hE (E_of_O h), fun x => isEmptyElim x, ⟨[], fun x => isEmptyElim x⟩,
    fun x => isEmptyElim x, fun x => isEmptyElim x⟩

theorem nil_E : ¬ CondE nil := fun ⟨x⟩ => x.elim
theorem uOne_E : CondE uOne := ⟨()⟩

theorem empty_realises_e0 {s : System} (hE : ¬ CondE s) (t : Nat) : Realises s t e0 := by
  obtain ⟨o, r, a, c, f⟩ := empty_status hE t
  exact ⟨iff_of_false o (by decide), iff_of_true r rfl, iff_of_true a rfl, iff_of_true c rfl,
    iff_of_true f rfl⟩

theorem realises_unique {s : System} {t : Nat} {v w : Status}
    (hv : Realises s t v) (hw : Realises s t w) : v = w := by
  obtain ⟨o₁, r₁, a₁, c₁, f₁⟩ := hv
  obtain ⟨o₂, r₂, a₂, c₂, f₂⟩ := hw
  have k : ∀ {P : Prop} {a b : Bool}, (P ↔ a = true) → (P ↔ b = true) → a = b := by
    intro P a b ha hb; rw [Bool.eq_iff_iff, ← ha, ← hb]
  funext i
  fin_cases i
  · exact k o₁ o₂
  · exact k r₁ r₂
  · exact k a₁ a₂
  · exact k c₁ c₂
  · exact k f₁ f₂

theorem arealised_imp {v : AStatus} (h : ARealised v) : aokb v = true := by
  obtain ⟨s, t, hE, h5⟩ := h
  have hok := realised_imp_ok ⟨s, t, h5⟩
  have hOE : v 1 = true → v 0 = true := fun h1 => hE.1 (E_of_O (h5.1.2 h1))
  have hne : v 0 = false →
      v 1 = false ∧ v 2 = true ∧ v 3 = true ∧ v 4 = true ∧ v 5 = true := by
    intro h0
    have hnE : ¬ CondE s := fun h => by rw [hE.1 h] at h0; exact Bool.noConfusion h0
    have e := realises_unique h5 (empty_realises_e0 hnE t)
    have k : ∀ v : AStatus, Fin.tail v = e0 →
        v 1 = false ∧ v 2 = true ∧ v 3 = true ∧ v 4 = true ∧ v 5 = true := by decide
    exact k v e
  have key : ∀ v : AStatus, okb (Fin.tail v) = true → (v 1 = true → v 0 = true) →
      (v 0 = false → v 1 = false ∧ v 2 = true ∧ v 3 = true ∧ v 4 = true ∧ v 5 = true) →
      aokb v = true := by decide
  exact key v hok hOE hne

/-- The empty registration's augmented status. -/
def eA : AStatus := ![false, false, true, true, true, true]
/-- One possibility carrying one mark. -/
def uA : AStatus := ![true, false, true, true, true, true]
/-- The all-true augmented status, `aop uA uA`. -/
def tA : AStatus := fun _ => true

theorem nil_arealises : ARealises nil 0 eA :=
  ⟨iff_of_false nil_E (by decide), by
    have : Fin.tail eA = e0 := by decide
    rw [this]; exact nil_realises⟩

theorem uOne_arealises : ARealises uOne 0 uA :=
  ⟨iff_of_true uOne_E rfl, by
    have : Fin.tail uA = e0 := by decide
    rw [this]; exact uOne_realises⟩

theorem imp_arealised {v : AStatus} (h : aokb v = true) : ARealised v := by
  have k5 : ∀ v : AStatus, aokb v = true → okb (Fin.tail v) = true := by decide
  obtain ⟨s, t, hs⟩ := ok_imp_realised (k5 v h)
  cases h0 : v 0
  · have k0 : ∀ v : AStatus, aokb v = true → v 0 = false → v = eA := by decide
    rw [k0 v h h0]
    exact ⟨nil, 0, nil_arealises⟩
  · by_cases hE : CondE s
    · exact ⟨s, t, iff_of_true hE h0, hs⟩
    · have e : Fin.tail v = e0 := realises_unique hs (empty_realises_e0 hE t)
      refine ⟨uOne, 0, iff_of_true uOne_E h0, ?_⟩
      rw [e]; exact uOne_realises

/-- **The realised augmented statuses.** -/
theorem arealised_iff (v : AStatus) : ARealised v ↔ aokb v = true :=
  ⟨arealised_imp, imp_arealised⟩

def arealisedSet : Finset AStatus := Finset.univ.filter (fun v => aokb v = true)

theorem mem_arealisedSet {v : AStatus} : v ∈ arealisedSet ↔ ARealised v := by
  simp [arealisedSet, arealised_iff]

/-- **Exactly 21 augmented statuses are realised.** -/
theorem card_arealised : arealisedSet.card = 21 := by decide

/-- 1 without existence (the empty registration), 4 with existence but no O, 16 with O. -/
theorem card_arealised_split :
    (arealisedSet.filter (fun v => v 0 = false)).card = 1 ∧
    (arealisedSet.filter (fun v => v 0 = true ∧ v 1 = false)).card = 4 ∧
    (arealisedSet.filter (fun v => v 1 = true)).card = 16 := by decide

set_option maxRecDepth 20000 in
/-- The realised set is closed under the composition law, and the empty status is its unit. -/
theorem aop_closed : ∀ v w : AStatus, aokb v = true → aokb w = true → aokb (aop v w) = true := by
  decide

theorem aop_unit : ∀ v : AStatus, aokb v = true → aop eA v = v := by decide

/-- The law is not idempotent: `uA ⊔ uA = tA ≠ uA`. -/
theorem aop_uA : aop uA uA = tA ∧ uA ≠ tA := by decide

/-! ## 3. Encodings that turn joins into an operation on codes -/

/-- A set of more than 16 values needs at least five Boolean coordinates. -/
theorem five_le_of_card {α : Type} {k : Nat} (S : Finset α) (hS : 16 < S.card)
    (φ : α → (Fin k → Bool)) (hφ : Set.InjOn φ S) : 5 ≤ k := by
  have h := Finset.card_le_card_of_injOn φ (s := S) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hφ
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  by_contra hk
  have : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Lower bound**: any injective Boolean code of the 21 realised augmented statuses has at
least five coordinates. -/
theorem aug_lower_bound {k : Nat} (φ : AStatus → (Fin k → Bool))
    (hφ : Set.InjOn φ {v | ARealised v}) : 5 ≤ k :=
  five_le_of_card arealisedSet (by rw [card_arealised]; norm_num) φ
    (fun a ha b hb h => hφ (mem_arealisedSet.1 ha) (mem_arealisedSet.1 hb) h)

/-- A five-bit code: `(O, R or E, A, C, F)`. When O holds, R is stored; when O fails R holds
automatically, and the slot stores E instead. -/
def code5 (v : AStatus) : Fin 5 → Bool := ![v 1, if v 1 then v 2 else v 0, v 3, v 4, v 5]

def decode5 (c : Fin 5 → Bool) : AStatus :=
  if c 0 then ![true, true, c 1, c 2, c 3, c 4] else ![c 1, false, true, c 2, c 3, c 4]

theorem decode_code5 : ∀ v : AStatus, aokb v = true → decode5 (code5 v) = v := by decide

/-- The operation on codes induced by the join (it is not coordinatewise). -/
def op5 (c d : Fin 5 → Bool) : Fin 5 → Bool := code5 (aop (decode5 c) (decode5 d))

/-- **Five Boolean coordinates suffice** for an injective code that turns joins into a fixed
operation on codes. -/
theorem aug_five_suffice :
    Set.InjOn code5 {v | ARealised v} ∧
    ∀ v w, ARealised v → ARealised w → code5 (aop v w) = op5 (code5 v) (code5 w) := by
  refine ⟨fun v hv w hw h => ?_, fun v w hv hw => ?_⟩
  · rw [← decode_code5 v ((arealised_iff v).1 hv), ← decode_code5 w ((arealised_iff w).1 hw), h]
  · rw [op5, decode_code5 v ((arealised_iff v).1 hv), decode_code5 w ((arealised_iff w).1 hw)]

/-- **Minimal compositional Boolean code: exactly five coordinates.** -/
theorem aug_compositional_count_eq_five :
    (∃ (φ : AStatus → (Fin 5 → Bool)) (op : (Fin 5 → Bool) → (Fin 5 → Bool) → (Fin 5 → Bool)),
      Set.InjOn φ {v | ARealised v} ∧
      ∀ v w, ARealised v → ARealised w → φ (aop v w) = op (φ v) (φ w)) ∧
    ∀ {k : Nat} (φ : AStatus → (Fin k → Bool)), Set.InjOn φ {v | ARealised v} → 5 ≤ k :=
  ⟨⟨code5, op5, aug_five_suffice⟩, fun φ hφ => aug_lower_bound φ hφ⟩

theorem eA_realised : ARealised eA := ⟨_, _, nil_arealises⟩
theorem uA_realised : ARealised uA := ⟨_, _, uOne_arealises⟩
theorem tA_realised : ARealised tA := (arealised_iff _).2 (by decide)

theorem aop_facts : aop eA uA = uA ∧ aop eA tA = tA ∧ aop uA uA = tA ∧ aop tA uA = tA := by
  decide

/-- On a two-element set, no operation has a unit `i` with `p ∘ p = q`, `q ∘ p = q` and
`p ≠ q`. -/
theorem bool_magma : ∀ (f : Bool → Bool → Bool) (i p q : Bool),
    f i p = p → f i q = q → f p p = q → f q p = q → p = q := by decide

/-- **No mode-wise Boolean code.** If each of `k` two-state coordinates combines under joins by
its own operation on `Bool` (whatever the operations), the code merges the one-point status
`uA` with its self-join `tA`: it cannot record O. So the augmented status has no faithful
carrier of two-state modes composing mode by mode, for any number of modes. -/
theorem no_modewise_encoding {k : Nat} (φ : AStatus → (Fin k → Bool))
    (op : Fin k → Bool → Bool → Bool)
    (hφ : ∀ v w, ARealised v → ARealised w → ∀ j, φ (aop v w) j = op j (φ v j) (φ w j)) :
    ¬ Set.InjOn φ {v | ARealised v} := by
  intro hinj
  obtain ⟨f1, f2, f3, f4⟩ := aop_facts
  have h : φ uA = φ tA := funext fun j => by
    have e1 := hφ eA uA eA_realised uA_realised j
    have e2 := hφ eA tA eA_realised tA_realised j
    have e3 := hφ uA uA uA_realised uA_realised j
    have e4 := hφ tA uA tA_realised uA_realised j
    rw [f1] at e1; rw [f2] at e2; rw [f3] at e3; rw [f4] at e4
    exact bool_magma (op j) (φ eA j) _ _ e1.symm e2.symm e3.symm e4.symm
  exact absurd (hinj uA_realised tA_realised h) (by decide)

/-- In particular componentwise ∧ (or ∨) codes are impossible. -/
theorem no_inf_encoding {k : Nat} (φ : AStatus → (Fin k → Bool))
    (hφ : ∀ v w, ARealised v → ARealised w → φ (aop v w) = φ v ⊓ φ w) :
    ¬ Set.InjOn φ {v | ARealised v} :=
  no_modewise_encoding φ (fun _ a b => a && b) fun v w hv hw j => by
    rw [hφ v w hv hw]; rfl

/-! ### One three-state mode for (E, O) -/

/-- Occupancy count of possibilities, capped at two: 0 (none), 1 (one), 2 (two or more). -/
def count (v : AStatus) : Fin 3 := if v 1 then 2 else if v 0 then 1 else 0

/-- Capped addition. -/
def capAdd (a b : Fin 3) : Fin 3 := ⟨min (a.val + b.val) 2, by omega⟩

/-- E is `count ≥ 1`, O is `count ≥ 2` (on realised statuses). -/
theorem E_O_of_count : ∀ v : AStatus, aokb v = true →
    (v 0 = decide (1 ≤ (count v).val)) ∧ (v 1 = decide (2 ≤ (count v).val)) := by decide

/-- The code: one three-state mode (the capped count) and four two-state modes (R, A, C, F). -/
def ternEnc (v : AStatus) : Fin 3 × (Fin 4 → Bool) := (count v, fun i => v i.succ.succ)

set_option maxRecDepth 20000 in
theorem ternEnc_hom_aux : ∀ v w : AStatus, aokb v = true → aokb w = true →
    ternEnc (aop v w) = (capAdd (ternEnc v).1 (ternEnc w).1, (ternEnc v).2 ⊓ (ternEnc w).2) := by
  decide

set_option maxRecDepth 20000 in
theorem ternEnc_inj_aux : ∀ v w : AStatus, aokb v = true → aokb w = true →
    ternEnc v = ternEnc w → v = w := by decide

/-- **One three-state mode plus four two-state modes compose mode by mode and are faithful**:
the count combines by capped addition, R, A, C, F by ∧. -/
theorem ternary_modewise :
    Set.InjOn ternEnc {v | ARealised v} ∧
    ∀ v w, ARealised v → ARealised w →
      ternEnc (aop v w) = (capAdd (ternEnc v).1 (ternEnc w).1, (ternEnc v).2 ⊓ (ternEnc w).2) :=
  ⟨fun v hv w hw h => ternEnc_inj_aux v w ((arealised_iff v).1 hv) ((arealised_iff w).1 hw) h,
   fun v w hv hw => ternEnc_hom_aux v w ((arealised_iff v).1 hv) ((arealised_iff w).1 hw)⟩

/-- The count mode really needs three states: all three values occur. -/
theorem count_three_values : count eA = 0 ∧ count uA = 1 ∧ count tA = 2 := by decide

/-! ### O is not redundant -/

theorem join_uOne_arealises : ARealises (join uOne uOne) 0 tA :=
  aop_facts.2.2.1 ▸ aug_compositional uOne_arealises uOne_arealises

/-- **O is not a function of E and (R, A, C, F)**: one point and two points carrying one mark
each agree on E, R, A, C, F and differ in O. -/
theorem O_not_function_of_E_rest :
    ARealises uOne 0 uA ∧ ARealises (join uOne uOne) 0 tA ∧ uA 0 = tA 0 ∧
      (∀ i : Fin 4, uA i.succ.succ = tA i.succ.succ) ∧ uA 1 ≠ tA 1 :=
  ⟨uOne_arealises, join_uOne_arealises, rfl, by decide, by decide⟩

/-- **E is not a function of the five-component status**: the empty registration and one point
carrying one mark both have status `(0,1,1,1,1)`. -/
theorem E_not_function_of_status :
    ARealises nil 0 eA ∧ ARealises uOne 0 uA ∧ Fin.tail eA = Fin.tail uA ∧ eA 0 ≠ uA 0 :=
  ⟨nil_arealises, uOne_arealises, by decide, by decide⟩

/-- Counting the projections of the 21: `(O, R, A, C, F)` takes 20 values, `(E, R, A, C, F)`
takes 17, `(R, A, C, F)` takes 16, `(E, O)` takes 3. -/
theorem projection_counts :
    (arealisedSet.image Fin.tail).card = 20 ∧
    (arealisedSet.image (fun v => (v 0, fun i : Fin 4 => v i.succ.succ))).card = 17 ∧
    (arealisedSet.image (fun v => fun i : Fin 4 => v i.succ.succ)).card = 16 ∧
    (arealisedSet.image (fun v => (v 0, v 1))).card = 3 := by decide

/-! ## 4. Fock readings -/

/-- No injective map from a finite set into a smaller type. -/
theorem not_injOn_of_card {α β : Type} [Fintype β] (S : Finset α) (h : Fintype.card β < S.card)
    (φ : α → β) : ¬ Set.InjOn φ S := fun hφ => by
  have := Finset.card_le_card_of_injOn φ (s := S) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hφ
  rw [Finset.card_univ] at this
  omega

theorem card_fock4 : Fintype.card (Finset (Fin 4)) = 16 := by simp

/-- **A four-mode Fock space (16 states) cannot hold the 20 statuses, nor the 21 augmented
statuses, nor even the 17 values of (E, R, A, C, F).** -/
theorem fock4_too_small :
    (∀ φ : Status → Finset (Fin 4), ¬ Set.InjOn φ realisedSet) ∧
    (∀ φ : AStatus → Finset (Fin 4), ¬ Set.InjOn φ arealisedSet) ∧
    (∀ φ : Bool × (Fin 4 → Bool) → Finset (Fin 4), ¬ Set.InjOn φ
      (arealisedSet.image (fun v => (v 0, fun i : Fin 4 => v i.succ.succ)))) := by
  refine ⟨fun φ => not_injOn_of_card _ ?_ φ, fun φ => not_injOn_of_card _ ?_ φ,
    fun φ => not_injOn_of_card _ ?_ φ⟩ <;> rw [card_fock4]
  · rw [card_realised]; norm_num
  · rw [card_arealised]; norm_num
  · rw [projection_counts.2.1]; norm_num

/-- Even the compositional data (E, R, A, C, F) needs five Boolean coordinates. -/
theorem E_rest_needs_five {k : Nat} (φ : Bool × (Fin 4 → Bool) → (Fin k → Bool))
    (hφ : Set.InjOn φ (arealisedSet.image (fun v => (v 0, fun i : Fin 4 => v i.succ.succ)))) :
    5 ≤ k :=
  five_le_of_card _ (by rw [projection_counts.2.1]; norm_num) φ hφ

/-- Reading (b): mode 0 is existence (occupied when E holds), modes 1–4 are the failures of
R, A, C, F (occupied when the condition fails). O is not recorded. -/
def occBool (v : AStatus) : Fin 5 → Bool := ![v 0, !v 2, !v 3, !v 4, !v 5]

def occ (v : AStatus) : ToE.ParitySector.State := Finset.univ.filter (fun i => occBool v i = true)

theorem occBool_aop (v w : AStatus) : occBool (aop v w) = occBool v ⊔ occBool w := by
  funext i
  fin_cases i <;> simp [occBool, aop, Bool.not_and]

/-- **The join is union of occupied modes** (for every pair of augmented statuses). -/
theorem occ_aop (v w : AStatus) : occ (aop v w) = occ v ∪ occ w := by
  ext i
  simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, occBool_aop,
    Pi.sup_apply, bsup, Bool.or_eq_true]

/-- Reading (b) is compositional on registrations: the code of a join is the union. -/
theorem occ_compositional {s₁ s₂ : System} {t : Nat} {v w u : AStatus}
    (h₁ : ARealises s₁ t v) (h₂ : ARealises s₂ t w) (h : ARealises (join s₁ s₂) t u) :
    occ u = occ v ∪ occ w := by
  rw [aug_join_function h₁ h₂ h, occ_aop]

/-- **The vacuum is non-existence**: on realised statuses the code is the vacuum `∅` exactly when
there is no possibility, and every other realised code occupies the existence mode. -/
theorem occ_vacuum_iff : ∀ v : AStatus, aokb v = true → (occ v = ∅ ↔ v 0 = false) := by decide

theorem occ_exists_mode : ∀ v : AStatus, aokb v = true → v 0 = true → (0 : Fin 5) ∈ occ v := by
  decide

/-- The realised codes of reading (b): the vacuum and the 16 states containing mode 0. -/
theorem occ_image : arealisedSet.image occ =
    insert ∅ (Finset.univ.filter (fun S : ToE.ParitySector.State => (0 : Fin 5) ∈ S)) := by
  decide

theorem occ_image_card : (arealisedSet.image occ).card = 17 := by decide

set_option maxRecDepth 20000 in
/-- Reading (b) is faithful on (E, R, A, C, F) and forgets exactly O. -/
theorem occ_faithful_E_rest : ∀ v w : AStatus, aokb v = true → aokb w = true →
    (occBool v = occBool w ↔ v 0 = w 0 ∧ v 2 = w 2 ∧ v 3 = w 3 ∧ v 4 = w 4 ∧ v 5 = w 5) := by
  decide

theorem occ_merges_O : occ uA = occ tA ∧ uA ≠ tA := by decide

/-! ## 5. Other native compositions -/

open ToE.NullSeparation in
/-- Under `withNull`, O is existence and existence always holds. -/
theorem O_withNull (s : System) : CondO (withNull s) ↔ CondE s := ToE.NullAndO.condO_withNull_iff s

open ToE.NullSeparation in
theorem E_withNull (s : System) : CondE (withNull s) := ⟨none⟩

/-- Under the product of systems (`Bridges.prod`), E is a conjunction. -/
theorem E_prod (a b : System) : CondE (prod a b) ↔ CondE a ∧ CondE b := nonempty_prod

/-- **O under the product**: O on one factor and existence on the other. So (E, O) composes
under the product too, as the capped count under capped multiplication. -/
theorem O_prod (a b : System) :
    CondO (prod a b) ↔ (CondO a ∧ CondE b) ∨ (CondE a ∧ CondO b) := by
  constructor
  · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, h⟩
    by_cases hx : x₁ = x₂
    · subst hx; exact .inr ⟨⟨x₁⟩, y₁, y₂, fun e => h (by rw [e])⟩
    · exact .inl ⟨⟨x₁, x₂, hx⟩, ⟨y₁⟩⟩
  · rintro (⟨⟨x₁, x₂, hx⟩, ⟨y⟩⟩ | ⟨⟨x⟩, ⟨y₁, y₂, hy⟩⟩)
    · exact ⟨(x₁, y), (x₂, y), fun e => hx (congrArg Prod.fst e)⟩
    · exact ⟨(x, y₁), (x, y₂), fun e => hy (congrArg Prod.snd e)⟩

/-- Capped multiplication of counts. -/
def capMul (a b : Fin 3) : Fin 3 := ⟨min (a.val * b.val) 2, by omega⟩

set_option maxRecDepth 20000 in
/-- The (E, O) law of the product is capped multiplication of the count. -/
theorem count_prod_law : ∀ v w : AStatus, aokb v = true → aokb w = true →
    count ![v 0 && w 0, (v 1 && w 0) || (v 0 && w 1), true, true, true, true] =
      capMul (count v) (count w) := by
  decide

/-- Every registration has an augmented status. -/
theorem astatus_exists (s : System) (t : Nat) : ∃ v, ARealises s t v := by
  classical
  exact ⟨![decide (CondE s), decide (CondO s), decide (RAt s t), decide (AAt s t),
    decide (CAt s t), decide (FAt s t)], decide_eq_true_iff.symm, decide_eq_true_iff.symm,
    decide_eq_true_iff.symm, decide_eq_true_iff.symm, decide_eq_true_iff.symm,
    decide_eq_true_iff.symm⟩

abbrev b1 : System := join uNone uNone
abbrev b2 : System := join uNone uOne

/-- Two possibilities, all conditions but F. -/
def wB : AStatus := ![true, true, true, true, true, false]

theorem uNone_R : RAt uNone 0 := fun _ _ _ h => h.elim
theorem uNone_A : AAt uNone 0 := ⟨[], fun _ _ h => h.elim⟩
theorem uNone_C : CAt uNone 0 := fun _ _ _ h => h.elim
theorem uNone_F : ¬ FAt uNone 0 := fun h => (h ()).elim fun _ h => h

theorem b_arealises {s : System} (hs : s = b1 ∨ s = b2) : ARealises s 0 wB := by
  rcases hs with rfl | rfl
  · exact ⟨iff_of_true (by rw [E_join]; exact .inl ⟨()⟩) rfl,
      iff_of_true (O_join_of_nonempty ⟨()⟩ ⟨()⟩) rfl,
      iff_of_true ((R_join _ _ _).2 ⟨uNone_R, uNone_R⟩) rfl,
      iff_of_true ((A_join _ _ _).2 ⟨uNone_A, uNone_A⟩) rfl,
      iff_of_true ((C_join _ _ _).2 ⟨uNone_C, uNone_C⟩) rfl,
      iff_of_false (fun h => uNone_F ((F_join _ _ _).1 h).1) (by decide)⟩
  · exact ⟨iff_of_true (by rw [E_join]; exact .inl ⟨()⟩) rfl,
      iff_of_true (O_join_of_nonempty ⟨()⟩ ⟨()⟩) rfl,
      iff_of_true ((R_join _ _ _).2 ⟨uNone_R, uOne_R⟩) rfl,
      iff_of_true ((A_join _ _ _).2 ⟨uNone_A, uOne_A⟩) rfl,
      iff_of_true ((C_join _ _ _).2 ⟨uNone_C, uOne_C⟩) rfl,
      iff_of_false (fun h => uNone_F ((F_join _ _ _).1 h).1) (by decide)⟩

theorem prod_b1_R : RAt (prod mR b1) 0 := by
  rintro ⟨_, y⟩ _ ⟨_, m⟩ ⟨_, hy⟩ _
  rcases y with y | y <;> rcases m with m | m <;> exact hy.elim

theorem prod_b2_not_R : ¬ RAt (prod mR b2) 0 := fun h => by
  have := h (false, .inr ()) (true, .inr ()) (0, .inr ()) ⟨rfl, trivial⟩ ⟨rfl, trivial⟩
  exact absurd (congrArg Prod.fst this) (by decide)

/-- **The product does not compose the augmented status**: `b1` and `b2` have the same augmented
status, but their products with `mR` differ in R (a factor with no registered mark makes R hold
vacuously). So under the product only (E, O) composes; R, A, C, F need more than the status. -/
theorem prod_not_compositional :
    ¬ ∃ op : AStatus → AStatus → AStatus, ∀ (s₁ s₂ : System) (t : Nat) (v w u : AStatus),
      ARealises s₁ t v → ARealises s₂ t w → ARealises (prod s₁ s₂) t u → u = op v w := by
  rintro ⟨op, h⟩
  obtain ⟨v, hv⟩ := astatus_exists mR 0
  obtain ⟨u₁, hu₁⟩ := astatus_exists (prod mR b1) 0
  obtain ⟨u₂, hu₂⟩ := astatus_exists (prod mR b2) 0
  have e₁ := h _ _ _ _ _ _ hv (b_arealises (.inl rfl)) hu₁
  have e₂ := h _ _ _ _ _ _ hv (b_arealises (.inr rfl)) hu₂
  have r₁ := hu₁.2.2.1.1 prod_b1_R
  have r₂ := mt hu₂.2.2.1.2 prod_b2_not_R
  rw [e₁] at r₁; rw [e₂] at r₂
  exact r₂ r₁

end ToE.OInCarrier
