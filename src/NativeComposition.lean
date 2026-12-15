import Mathlib
import Composition
import TauHistory

/-!
# Native GM composition and saturation (G02)

`Composition` gives the exact criterion for separately sufficient future quotients to stay
sufficient under combined operations, and shows that combined operations can create new
distinctions. This file asks two further questions.

## 1. When composition is automatic, and when it saturates (general)

* `crossCompatible_of_invariant`, `jointEquiv_iff_readout_of_invariant`: if every operation keeps
  the readout, the separate quotients compose and nothing emerges (the gauge case).
* `meet_sufficient_of_iterates`: if one member of the family has every operation as an iterate,
  the separate quotients compose. Operations of one cyclic family add no distinctions.
* `jointEquiv_of_sub`, `card_le_of_sub`: adding operations only refines joint equivalence, so the
  number of joint classes never decreases; `card_le_card`: it never exceeds the number of states.
* `card_le_of_le`, `saturates`: along any chain of ever finer joint equivalences on a finite
  carrier, the class count is eventually constant and, from then on, the joint equivalences are
  equal: repeated composition saturates. So unbounded generation needs infinitely many states.

## 2. The native operations

The native operations are κ's relabellings of possibility–mark pairs, `TauHistory.relabel σ`,
from which the spine coupling τσ = A − A⋆ is built (`TauHistory.tauC`). An involutive registration
realises the zero coupling (`TauHistory.tauC_involution`), so the relabellings that carry dynamics
are the non-involutive ones. A state here is the possibility–mark pair a registration occupies.

* `fin_three_noninvolutive`, `fin_three_couplings`, `tauC_c3_ne_zero`: on three possibilities
  every registration is involutive or one of the two 3-cycles `c3`, `c3 * c3`; the 3-cycles realise
  a nonzero coupling. So the nonzero realised couplings come from exactly one cyclic family.
* `fin_three_composes`: hence on three possibilities, for **every** readout and every family of
  non-involutive registrations, the separate quotients compose. The registrations that carry
  dynamics cannot generate distinctions by combination at n = 3. (At n ≤ 2 every registration is
  involutive and every coupling is zero, `TauHistory.tauC_fin_two`.)
* `fin_three_involution_emergence`: the restriction is needed. Adding the involutive (0 1), which
  realises the zero coupling, to the 3-cycle, with the readout "pair (0, 1) is occupied", separates
  (0, 0) and (0, 2), which each relabelling leaves together.
* `fin_four_emergence`: on four possibilities, the non-involutive registrations `c41` = (0 1 2)
  and `c42` = (1 2 3) (both realising nonzero couplings, `tauC_c41_ne_zero`, `tauC_c42_ne_zero`), with the readout "pair (0, 0) is occupied", leave (3, 3) and (3, 1)
  future-equivalent separately, while the word c42, c42, c41 separates them. So from n = 4 the
  native operations exhibit the combined-operation effect.
* `relabel_invariant_composes`: for a readout invariant under every relabelling (for example the
  diagonal indicator), composition holds at every n. Whether native composition creates structure
  therefore depends on the readout: a contingent property, not a necessity.

Not addressed: the κ projection onto K and the σ forcing as operations; the replay steps
(1 + λτσ)⁻¹ as operations on registration vectors; which readout is physical.
-/

namespace ToE.NativeComposition

open Function ToE.FutureQuotient ToE.Composition

section General

variable {ι X O : Type*} (F : ι → X → X) (r : X → O)

theorem futureEquiv_iff_of_invariant (f : X → X) (hf : ∀ x, r (f x) = r x) (x y : X) :
    futureEquiv f r x y ↔ r x = r y := by
  have key : ∀ n z, r (f^[n] z) = r z := fun n => by
    induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [iterate_succ_apply, ih, hf]
  exact ⟨fun h => h 0, fun h n => by rw [key, key, h]⟩

/-- **The gauge case.** If every operation keeps the readout, every operation preserves every
future equivalence. -/
theorem crossCompatible_of_invariant (h : ∀ i x, r (F i x) = r x) : CrossCompatible F r := by
  intro i j x y hxy
  rw [futureEquiv_iff_of_invariant r _ (h j)] at hxy ⊢
  rw [h, h, hxy]

/-- With an invariant readout nothing emerges: joint equivalence is readout equality. -/
theorem jointEquiv_iff_readout_of_invariant (h : ∀ i x, r (F i x) = r x) (x y : X) :
    jointEquiv F r x y ↔ r x = r y := by
  refine ⟨jointEquiv_readout, fun hxy => le_jointEquiv F r (fun a b => r a = r b)
    (fun i a b hab => by rw [h, h, hab]) (fun _ _ hab => hab) hxy⟩

/-- Iterates preserve future equivalence. -/
theorem futureEquiv_iterate (f : X → X) (k : ℕ) {a b : X} (hab : futureEquiv f r a b) :
    futureEquiv f r (f^[k] a) (f^[k] b) := by
  induction k with
  | zero => exact hab
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact futureEquiv_step _ r ih

/-- **One cyclic family.** If every operation is an iterate of the operation `F i₀`, the
separate quotients compose. -/
theorem meet_sufficient_of_iterates (i₀ : ι) (h : ∀ j, ∃ k, F j = (F i₀)^[k]) {x y : X}
    (hm : meetEquiv F r x y) : jointEquiv F r x y := by
  refine le_jointEquiv F r (futureEquiv (F i₀) r) (fun j a b hab => ?_)
    (fun _ _ hab => futureEquiv_readout _ r hab) (hm i₀)
  obtain ⟨k, hk⟩ := h j
  rw [hk]
  exact futureEquiv_iterate r _ k hab

/-- Adding operations only refines joint equivalence. -/
theorem jointEquiv_of_sub {κ : Type*} (G : κ → X → X) (φ : ι → κ) (hφ : ∀ i, F i = G (φ i))
    {x y : X} (h : jointEquiv G r x y) : jointEquiv F r x y :=
  le_jointEquiv F r (jointEquiv G r) (fun i a b hab => by rw [hφ]; exact jointEquiv_step hab _)
    (fun _ _ hab => jointEquiv_readout hab) h

/-- The refinement map from the larger family's joint recipient onto the smaller one's. -/
def refineMap {κ : Type*} (G : κ → X → X) (φ : ι → κ) (hφ : ∀ i, F i = G (φ i)) :
    JointRecipient G r → JointRecipient F r :=
  Quotient.lift (JointRecipient.mk F r)
    (fun _ _ h => (JointRecipient.mk_eq_iff F r _ _).2 (jointEquiv_of_sub F r G φ hφ h))

theorem refineMap_surjective {κ : Type*} (G : κ → X → X) (φ : ι → κ)
    (hφ : ∀ i, F i = G (φ i)) : Surjective (refineMap F r G φ hφ) := by
  intro q
  induction q using Quotient.ind with
  | _ x => exact ⟨JointRecipient.mk G r x, rfl⟩

/-- **Monotone.** Adding operations never decreases the number of joint classes. -/
theorem card_le_of_sub [Finite X] {κ : Type*} (G : κ → X → X) (φ : ι → κ)
    (hφ : ∀ i, F i = G (φ i)) : Nat.card (JointRecipient F r) ≤ Nat.card (JointRecipient G r) := by
  have : Finite (JointRecipient G r) := Quotient.finite _
  exact Nat.card_le_card_of_surjective _ (refineMap_surjective F r G φ hφ)

/-- **Bounded.** The number of joint classes never exceeds the number of states. -/
theorem card_le_card [Finite X] : Nat.card (JointRecipient F r) ≤ Nat.card X :=
  Nat.card_le_card_of_surjective (JointRecipient.mk F r) Quotient.mk_surjective

/-- Inclusion of joint equivalences never decreases the class count. -/
theorem card_le_of_le [Finite X] {κ : Type*} (G : κ → X → X)
    (h : ∀ x y, jointEquiv G r x y → jointEquiv F r x y) :
    Nat.card (JointRecipient F r) ≤ Nat.card (JointRecipient G r) := by
  have : Finite (JointRecipient G r) := Quotient.finite _
  refine Nat.card_le_card_of_surjective
    (Quotient.lift (JointRecipient.mk F r)
      (fun _ _ hab => (JointRecipient.mk_eq_iff F r _ _).2 (h _ _ hab))) ?_
  intro q
  induction q using Quotient.ind with
  | _ x => exact ⟨JointRecipient.mk G r x, rfl⟩

/-- **Saturation.** Along any chain of ever finer joint equivalences on a finite carrier, from
some stage on every stage has the same joint equivalence. -/
theorem saturates [Finite X] (G : ℕ → ι → X → X)
    (hchain : ∀ k x y, jointEquiv (G (k + 1)) r x y → jointEquiv (G k) r x y) :
    ∃ N, ∀ k, N ≤ k → ∀ x y, jointEquiv (G k) r x y ↔ jointEquiv (G N) r x y := by
  -- inclusion along the chain
  have hle : ∀ N k, N ≤ k → ∀ x y, jointEquiv (G k) r x y → jointEquiv (G N) r x y := by
    intro N k hNk
    induction k, hNk using Nat.le_induction with
    | base => exact fun _ _ h => h
    | succ k _ ih => exact fun x y h => ih x y (hchain k x y h)
  set c : ℕ → ℕ := fun k => Nat.card (JointRecipient (G k) r)
  have hmono : ∀ N k, N ≤ k → c N ≤ c k := fun N k h => card_le_of_le (G N) r (G k) (hle N k h)
  have hbdd : ∀ k, c k ≤ Nat.card X := fun k => card_le_card (G k) r
  have hne : (Set.range c).Nonempty := ⟨c 0, 0, rfl⟩
  have hB : BddAbove (Set.range c) := ⟨Nat.card X, by rintro _ ⟨k, rfl⟩; exact hbdd k⟩
  obtain ⟨N, hN⟩ := Nat.sSup_mem hne hB
  refine ⟨N, fun k hk x y => ⟨hle N k hk x y, fun h => ?_⟩⟩
  have hck : c k = c N := le_antisymm (hN ▸ le_csSup hB ⟨k, rfl⟩) (hmono N k hk)
  have : Finite (JointRecipient (G k) r) := Quotient.finite _
  let φ : JointRecipient (G k) r → JointRecipient (G N) r :=
    Quotient.lift (JointRecipient.mk (G N) r)
      (fun _ _ hab => (JointRecipient.mk_eq_iff _ r _ _).2 (hle N k hk _ _ hab))
  have hsurj : Surjective φ := by
    intro q
    induction q using Quotient.ind with
    | _ z => exact ⟨JointRecipient.mk (G k) r z, rfl⟩
  have hbij := hsurj.bijective_of_nat_card_le hck.le
  exact (JointRecipient.mk_eq_iff (G k) r x y).1
    (hbij.1 ((JointRecipient.mk_eq_iff (G N) r x y).2 h))

end General

/-! ## Three possibilities: one cyclic family -/

section FinThree

open ToE.TauHistory

/-- The 3-cycle 0 ↦ 1 ↦ 2 ↦ 0. -/
def c3 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

/-- Every registration of three possibilities is involutive or one of the two 3-cycles. -/
theorem fin_three_noninvolutive : ∀ σ : Equiv.Perm (Fin 3), σ * σ = 1 ∨ σ = c3 ∨ σ = c3 * c3 := by
  decide

/-- So every realised coupling at n = 3 is zero or comes from `c3` or its square. -/
theorem fin_three_couplings (σ : Equiv.Perm (Fin 3)) : tauC σ = 0 ∨ σ = c3 ∨ σ = c3 * c3 := by
  rcases fin_three_noninvolutive σ with h | h | h
  · exact Or.inl (tauC_involution σ h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem relabel_sq : ⇑(relabel (c3 * c3)) = (⇑(relabel c3))^[2] := by
  funext p; decide +revert

theorem relabel_sq_sq : ⇑(relabel c3) = (⇑(relabel (c3 * c3)))^[2] := by
  funext p; decide +revert

/-- **Native composition at n = 3.** For every readout and every family of non-involutive
registrations, the separate quotients of their relabellings compose. -/
theorem fin_three_composes {ι O : Type*} [Nonempty ι] (s : ι → Equiv.Perm (Fin 3))
    (hs : ∀ i, s i * s i ≠ 1) (r : Fin 3 × Fin 3 → O) (x y : Fin 3 × Fin 3)
    (hm : meetEquiv (fun i => ⇑(relabel (s i))) r x y) :
    jointEquiv (fun i => ⇑(relabel (s i))) r x y := by
  have hc : ∀ i, s i = c3 ∨ s i = c3 * c3 := fun i =>
    (fin_three_noninvolutive (s i)).resolve_left (hs i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine meet_sufficient_of_iterates _ r i₀ (fun j => ?_) hm
  rcases hc i₀ with h0 | h0 <;> rcases hc j with hj | hj <;> simp only [h0, hj]
  · exact ⟨1, rfl⟩
  · exact ⟨2, relabel_sq⟩
  · exact ⟨2, relabel_sq_sq⟩
  · exact ⟨1, rfl⟩

/-- The 3-cycles realise a nonzero coupling. -/
theorem tauC_c3_ne_zero : tauC c3 ≠ 0 := by
  intro h
  have := congrArg (fun T : (Fin 3 × Fin 3 → ℝ) →L[ℝ] (Fin 3 × Fin 3 → ℝ) =>
    T (fun q => if q = (0, 0) then 1 else 0) (1, 1)) h
  simp only [tauC_apply, zero_apply, Pi.zero_apply] at this
  have h1 : (relabel c3).symm (1, 1) = (0, 0) := by decide
  have h2 : relabel c3 (1, 1) = (2, 2) := by decide
  rw [h1, h2] at this
  norm_num at this

/-- The transposition (0 1). -/
def t01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- A transposition and the 3-cycle. -/
def mixed : Bool → Equiv.Perm (Fin 3)
  | false => t01
  | true => c3

/-- **The restriction is needed.** With the involutive (0 1) added to the 3-cycle and the readout
"pair (0, 1) is occupied", (0, 0) and (0, 2) are future-equivalent under each relabelling, and the
word "3-cycle, then (0 1)" separates them. -/
theorem fin_three_involution_emergence :
    t01 * t01 = 1 ∧
    meetEquiv (fun i => ⇑(relabel (mixed i))) (fun p => decide (p = ((0 : Fin 3), (1 : Fin 3))))
      (0, 0) (0, 2) ∧
    ¬ jointEquiv (fun i => ⇑(relabel (mixed i))) (fun p => decide (p = ((0 : Fin 3), (1 : Fin 3))))
      (0, 0) (0, 2) := by
  refine ⟨by decide, fun i => ?_, fun h => ?_⟩
  · cases i
    · exact le_futureEquiv _ _ (fun a b => (a ≠ (0, 1) ∧ a ≠ (1, 0)) ∧ (b ≠ (0, 1) ∧ b ≠ (1, 0)))
        (by decide) (by decide) (by decide)
    · exact le_futureEquiv _ _ (fun a b => a.2 ≠ a.1 + 1 ∧ b.2 ≠ b.1 + 1)
        (by decide) (by decide) (by decide)
  · have := h [true, false]
    exact absurd this (by decide)

end FinThree

/-! ## Four possibilities: native emergence -/

section FinFour

open ToE.TauHistory

/-- (0 1 2) on four possibilities. -/
def c41 : Equiv.Perm (Fin 4) := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

/-- (1 2 3) on four possibilities. -/
def c42 : Equiv.Perm (Fin 4) := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩

/-- The two registrations. -/
def regs : Bool → Equiv.Perm (Fin 4)
  | false => c41
  | true => c42

/-- Their relabellings, as operations on occupied pairs. -/
def relabelOps (i : Bool) : Fin 4 × Fin 4 → Fin 4 × Fin 4 := relabel (regs i)

/-- The readout: is the pair (0, 0) occupied. -/
def origin (p : Fin 4 × Fin 4) : Bool := decide (p = (0, 0))

theorem regs_noninvolutive : ∀ i, regs i * regs i ≠ 1 := by decide

theorem futureEquiv_of_invariant {X O : Type*} {f : X → X} {r : X → O} (P : X → Prop)
    (hP : ∀ a, P a → P (f a)) (o : O) (hr : ∀ a, P a → r a = o) {x y : X} (hx : P x) (hy : P y) :
    futureEquiv f r x y :=
  le_futureEquiv f r (fun a b => P a ∧ P b) (fun _ _ h => ⟨hP _ h.1, hP _ h.2⟩)
    (fun a b h => (hr a h.1).trans (hr b h.2).symm) ⟨hx, hy⟩

/-- **Native emergence at n = 4.** (3, 3) and (3, 1) are future-equivalent under each
relabelling separately, and the word `c42, c42, c41` separates them. -/
theorem fin_four_emergence :
    meetEquiv relabelOps origin (3, 3) (3, 1) ∧ ¬ jointEquiv relabelOps origin (3, 3) (3, 1) := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · cases i
    · exact futureEquiv_of_invariant (fun p => p.1 = 3) (by decide) false (by decide)
        rfl rfl
    · exact futureEquiv_of_invariant (fun p => p.1 ≠ 0) (by decide) false (by decide)
        (by decide) (by decide)
  · have := h [true, true, false]
    exact absurd this (by decide)

/-- Both realise nonzero couplings. -/
theorem tauC_c41_ne_zero : tauC c41 ≠ 0 := by
  intro h
  have := congrArg (fun T : (Fin 4 × Fin 4 → ℝ) →L[ℝ] (Fin 4 × Fin 4 → ℝ) =>
    T (fun q => if q = (0, 0) then 1 else 0) (1, 1)) h
  simp only [tauC_apply, zero_apply, Pi.zero_apply] at this
  have h1 : (relabel c41).symm (1, 1) = (0, 0) := by decide
  have h2 : relabel c41 (1, 1) = (2, 2) := by decide
  rw [h1, h2] at this
  norm_num at this

theorem tauC_c42_ne_zero : tauC c42 ≠ 0 := by
  intro h
  have := congrArg (fun T : (Fin 4 × Fin 4 → ℝ) →L[ℝ] (Fin 4 × Fin 4 → ℝ) =>
    T (fun q => if q = (1, 1) then 1 else 0) (2, 2)) h
  simp only [tauC_apply, zero_apply, Pi.zero_apply] at this
  have h1 : (relabel c42).symm (2, 2) = (1, 1) := by decide
  have h2 : relabel c42 (2, 2) = (3, 3) := by decide
  rw [h1, h2] at this
  norm_num at this

/-- Native composition fails at n = 4 for this readout. -/
theorem fin_four_not_composes :
    ¬ ∀ x y, meetEquiv relabelOps origin x y → jointEquiv relabelOps origin x y := fun h =>
  fin_four_emergence.2 (h _ _ fin_four_emergence.1)

/-- With a readout invariant under every relabelling, native composition holds at every n. -/
theorem relabel_invariant_composes {n : Type} {ι O : Type*} [Fintype n] (s : ι → Equiv.Perm n)
    (r : n × n → O) (hr : ∀ σ p, r (relabel σ p) = r p) (x y : n × n) :
    jointEquiv (fun i => ⇑(relabel (s i))) r x y ↔ r x = r y :=
  jointEquiv_iff_readout_of_invariant _ r (fun i p => hr (s i) p) x y

end FinFour

end ToE.NativeComposition
