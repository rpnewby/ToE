import Mathlib

/-!
# The adopted D24 amendment A2, written on the admitted native Higgs assembly (P17-1, NA-H2 Part C)

Owner decision, 19 Dec 2026: adopt amendment A2, with the orientation law D1 declared as a premise
(EKOS checkpoint `toe-owner-decision-d24-a2-adopted-20261219-v1`). This file writes A2 in the native
index conventions of the admitted Higgs assembly.

**Source.** `Family`, `Row`, `Col`, `source`, `sector`, `sign`, `assemble` are copied verbatim, with
the namespace adapted, from the native section-recovery build on the owner's WSL host
(`~/.cache/toe-native-d3-o22-20261102/section-recovery-20261102/execution/qh-kernel-build-55/R2QHTypedAssembly.lean`,
sha256 `f0b3bbc192c90a74646ed24a4017069d11af7a0342a547c670a006e8476ca23f`; the copies in builds 53 and
54 define these identically and differ only in one proof). The admitted Higgs block is
`flatten (assemble families)` with the principal-root families (`R2QHSourceReconstructionApplication`).

**Index correspondence (checked against the NA-H1 test script).** Native target `t` is row `t` of the
D24 table in `d24_two.py`; `source t` is its column state, `sector t` its key and `sign t` its sign;
target `12` is the one row no column reaches. The matter targets `t ≠ 0, 12` pair column state
`source t` with row state `t - 1`; the reverse pair is target `source t + 1` (`reverse`).

**A2.** On each matter pair exactly one orientation is forward: for up, the one whose column state
contains `4`; otherwise the one whose column index is smaller (`forward`). Forward targets keep the
admitted entry `sign t · F f g`; the reverse target carries `sign (source t + 1) · F g f`, the
orientation-correct reverse coefficient `s s' Fᵀ` (ToE `FermiFamilyLift`). The singlet target keeps
the admitted entry.

**Results.**
* `states_card`, `forward_rule`: the forward table is the stated rule on the fifteen states.
* `reverse_involutive`, `reverse_sector`, `reverse_source`: the pairing is an involution on the matter
  targets, preserves the sector and swaps row and column state.
* `exactly_one_forward`: on every matter pair exactly one orientation is forward.
* `a2_forward`: A2 agrees with the admitted assembly on every forward and singlet target, for every
  family (so the forward blocks are the admitted principal roots: D3).
* `a2_d24_fixed`: for every family, the matter block of A2 is symmetric under exchanging the
  (family, state) indices, so the D24 symmetrisation leaves A2 unchanged and loses nothing.
* `a2_unique`: any table whose support lies in the support of A2, that agrees with the admitted
  assembly on forward and singlet targets and whose matter block is symmetric, is A2 (the support
  hypothesis is stated literally and includes accidental zeros of the families).
* `admitted_not_fixed`: for some (non-symmetric) families the admitted assembly is not D24-fixed. This
  is failure in general; it is not a test on the admitted principal-root families.

Native replay (`evidence/native-replay/A2AssemblyReplay.lean`): the copied definitions are the
admitted ones by `rfl`, the admitted Higgs block is `flatten (assemble reconstructedFamilies)`, and A2
on those families is D24-fixed and keeps the admitted forward entries. Independent review 19 Dec
(Codex, review.json sha256 4f8b50a0, SURVIVES WITH CORRECTION) checked all fifteen columns and the
reverse coefficient against `d24_two.py`.

Scope. D1 is a declared premise and is not formalised here: for a family `F` the reverse Gram is
`conj (F Fᴴ)` while D1 asks for `conj (Fᴴ F)`, which agree when `F` is normal (true of the Hermitian
principal roots). The test script's full operator uses `S ⊗ A` while the typed assembly pairs equal
spin indices; this file does not identify the two full operators. No equality with the chain-built
object and no EKOS admission follows.
-/

namespace ToE.A2Assembly

open Matrix

noncomputable section

/-! ## Verbatim native definitions -/

abbrev Family := Matrix (Fin 3) (Fin 3) ℂ
abbrev Row := Fin 4 × Fin 3 × Fin 16
abbrev Col := Fin 4 × Fin 3 × Fin 15

-- Exact typed-incidence table from the pinned corrected polar source.
def source : Fin 16 → Fin 15 := ![11,8,6,14,4,3,13,1,12,0,10,9,0,7,5,2]
-- 0=neutrino, 1=up, 2=down, 3=charged lepton; target12 is inactive.
def sector : Fin 16 → Fin 4 := ![0,1,1,2,1,1,2,1,2,1,3,3,0,2,2,2]
def sign (t : Fin 16) : ℂ := if t=2 ∨ t=3 ∨ t=7 ∨ t=8 ∨ t=11 ∨ t=14 then 1 else -1
def assemble (families : Fin 4 → Family) : Matrix Row Col ℂ := fun r c =>
 if r.1 = c.1 then
  if r.2.2 = 12 then 0 else
   if c.2.2 = source r.2.2 then sign r.2.2 * families (sector r.2.2) r.2.1 c.2.1 else 0
 else 0

/-! ## The fifteen states and the pairing -/

/-- The fifteen column states: the two- and four-element subsets of `{0,…,4}` in the order of the
test script. -/
def states : Fin 15 → Finset (Fin 5) := ![{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4},
  {0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4}]

theorem states_card (j : Fin 15) : (states j).card = 2 ∨ (states j).card = 4 := by
  fin_cases j <;> decide

/-- A matter target: neither the singlet nor the inactive target. -/
def Matter (t : Fin 16) : Prop := t ≠ 0 ∧ t ≠ 12

instance : DecidablePred Matter := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The reverse pair of a target: the target whose row state is this target's column state. -/
def reverse (t : Fin 16) : Fin 16 := ⟨(source t).val + 1, by omega⟩

/-- Row state of a matter target. -/
def rowState (t : Fin 16) : ℕ := t.val - 1

theorem reverse_involutive : ∀ t : Fin 16, Matter t → Matter (reverse t) ∧ reverse (reverse t) = t := by
  decide

theorem reverse_sector : ∀ t : Fin 16, Matter t → sector (reverse t) = sector t := by decide

theorem reverse_source : ∀ t : Fin 16, Matter t →
    (source (reverse t)).val = rowState t ∧ rowState (reverse t) = (source t).val := by decide

/-- **The A2 orientation**: up is forward on inputs containing `4`; other sectors by column order. -/
def forward (t : Fin 16) : Bool :=
  if t = 0 ∨ t = 12 then true
  else if sector t = 1 then decide ((4 : Fin 5) ∈ states (source t))
  else decide ((source t).val < rowState t)

theorem forward_rule : ∀ t : Fin 16,
    forward t = ![true,true,true,false,false,true,false,false,false,false,false,true,true,true,true,true] t := by
  decide

theorem exactly_one_forward : ∀ t : Fin 16, Matter t → forward (reverse t) = !forward t := by
  decide

/-! ## The amended assembly -/

/-- **A2 on the native assembly.** -/
def assembleA2 (families : Fin 4 → Family) : Matrix Row Col ℂ := fun r c =>
 if r.1 = c.1 then
  if r.2.2 = 12 then 0 else
   if c.2.2 = source r.2.2 then
    (if forward r.2.2 then sign r.2.2 * families (sector r.2.2) r.2.1 c.2.1
     else sign (reverse r.2.2) * families (sector r.2.2) c.2.1 r.2.1)
   else 0
 else 0

/-- **A2 keeps the admitted entries on forward and singlet targets.** -/
theorem a2_forward (families : Fin 4 → Family) (r : Row) (c : Col) (h : forward r.2.2 = true) :
    assembleA2 families r c = assemble families r c := by
  simp [assembleA2, assemble, h]

/-- The matter block: row state `a` is target `a + 1`. -/
def matterBlock (T : Matrix Row Col ℂ) (s : Fin 4) : Matrix (Fin 3 × Fin 15) (Fin 3 × Fin 15) ℂ :=
  fun x y => T (s, x.1, x.2.succ) (s, y.1, y.2)

theorem matter_succ (a : Fin 15) : Matter a.succ ↔ a ≠ 11 := by
  fin_cases a <;> decide

/-- `source (a+1) = b` and `a ≠ 11` determine the reverse relation. -/
theorem pair_iff : ∀ a b : Fin 15, a ≠ 11 → (source a.succ = b ↔ (b ≠ 11 ∧ source b.succ = a)) := by
  decide

theorem sign_pair : ∀ a : Fin 15, a ≠ 11 → sign (reverse a.succ) = sign (source a.succ).succ := by
  intro a _; rfl

theorem reverse_succ (a : Fin 15) : reverse a.succ = (source a.succ).succ := by
  ext; simp [reverse, Fin.val_succ]

theorem forward_pair : ∀ a : Fin 15, a ≠ 11 →
    forward (source a.succ).succ = !forward a.succ := by decide

theorem sector_pair : ∀ a : Fin 15, a ≠ 11 → sector (source a.succ).succ = sector a.succ := by decide

theorem sign_back : ∀ a : Fin 15, a ≠ 11 → reverse (source a.succ).succ = a.succ := by decide

/-- **A2 is fixed by the D24 symmetrisation**: its matter block is symmetric. -/
theorem a2_d24_fixed (families : Fin 4 → Family) (s : Fin 4) :
    (matterBlock (assembleA2 families) s)ᵀ = matterBlock (assembleA2 families) s := by
  ext ⟨g, b⟩ ⟨f, a⟩
  simp only [Matrix.transpose_apply, matterBlock, assembleA2]
  have hsa : (a.succ : Fin 16) ≠ 12 ↔ a ≠ 11 := by
    constructor
    · intro h h'; exact h (by rw [h']; rfl)
    · intro h h'; exact h (Fin.succ_injective _ (by rw [h']; rfl))
  have hsb : (b.succ : Fin 16) ≠ 12 ↔ b ≠ 11 := by
    constructor
    · intro h h'; exact h (by rw [h']; rfl)
    · intro h h'; exact h (Fin.succ_injective _ (by rw [h']; rfl))
  by_cases ha : a = 11
  · subst ha
    by_cases hb : b = 11
    · subst hb; simp
    · have h1 : ¬ (source b.succ = 11) := by
        intro h; exact ((pair_iff b 11 hb).1 h).1 rfl
      simp [show ((11 : Fin 15).succ : Fin 16) = 12 from rfl]
      intro _ h; exact absurd h.symm h1
  by_cases hb : b = 11
  · subst hb
    have h1 : ¬ (source a.succ = 11) := by
      intro h; exact ((pair_iff a 11 ha).1 h).1 rfl
    simp [show ((11 : Fin 15).succ : Fin 16) = 12 from rfl]
    intro _ h; exact absurd h.symm h1
  have ha' : (a.succ : Fin 16) ≠ 12 := hsa.2 ha
  have hb' : (b.succ : Fin 16) ≠ 12 := hsb.2 hb
  simp only [ha', hb', ite_false, ite_true]
  by_cases hab : source a.succ = b
  · have hba : source b.succ = a := ((pair_iff a b ha).1 hab).2
    simp only [hab, hba, ite_true]
    subst hab
    have hfw := forward_pair a ha
    have hsec := sector_pair a ha
    have hsg := sign_back a ha
    rw [hfw, hsec, hsg, reverse_succ]
    cases hF : forward a.succ <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
  · have hba : ¬ source b.succ = a := fun h => hab ((pair_iff b a hb).1 h |>.2)
    simp only [show ¬ b = source a.succ from fun h => hab h.symm,
      show ¬ a = source b.succ from fun h => hba h.symm, ite_false]

/-- **A2 is the unique D24-fixed table with the admitted support agreeing on forward targets.** -/
theorem a2_unique (families : Fin 4 → Family) (T : Matrix Row Col ℂ)
    (hsupp : ∀ r c, assembleA2 families r c = 0 → T r c = 0)
    (hfw : ∀ r c, forward r.2.2 = true → T r c = assemble families r c)
    (hfix : ∀ s, (matterBlock T s)ᵀ = matterBlock T s) :
    T = assembleA2 families := by
  ext r c
  by_cases hf : forward r.2.2 = true
  · rw [hfw r c hf, a2_forward families r c hf]
  by_cases hz : assembleA2 families r c = 0
  · rw [hz, hsupp r c hz]
  -- a nonzero non-forward entry: matter target, same spin, column = source
  obtain ⟨s, f, t⟩ := r
  obtain ⟨s', g, b⟩ := c
  have hss : s = s' := by
    by_contra h; exact hz (by simp [assembleA2, h])
  subst hss
  have ht0 : t ≠ 0 := by intro h; subst h; exact hf (show forward 0 = true by decide)
  obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 ht0
  have ha : a ≠ 11 := by intro h; subst h; exact hf (show forward (Fin.succ 11) = true by decide)
  have hab : b = source a.succ := by
    by_contra h; exact hz (by simp [assembleA2]; intro _ hb; exact absurd hb h)
  subst hab
  have hrev : forward (source a.succ).succ = true := by
    rw [forward_pair a ha]; simpa using hf
  have key := congrFun (congrFun (hfix s) (g, source a.succ)) (f, a)
  simp only [Matrix.transpose_apply, matterBlock] at key
  rw [key, hfw (s, g, (source a.succ).succ) (s, f, a) hrev]
  have hsym := congrFun (congrFun (a2_d24_fixed families s) (g, source a.succ)) (f, a)
  simp only [Matrix.transpose_apply, matterBlock] at hsym
  rw [hsym, a2_forward families (s, g, (source a.succ).succ) (s, f, a) hrev]

/-- **The admitted assembly is not D24-fixed in general.** On the up sector with a non-symmetric
family, the matter block is not symmetric. -/
theorem admitted_not_fixed :
    ∃ families : Fin 4 → Family, ∃ s, (matterBlock (assemble families) s)ᵀ ≠ matterBlock (assemble families) s := by
  refine ⟨fun _ => Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, 0, fun h => ?_⟩
  -- target 1 (up) has column state 8 = source 1; target 9 (up) has column state 0 = row of target 1
  have := congrFun (congrFun h ((1 : Fin 3), (8 : Fin 15))) ((0 : Fin 3), (0 : Fin 15))
  simp [matterBlock, assemble, source, sign] at this

end

end ToE.A2Assembly
