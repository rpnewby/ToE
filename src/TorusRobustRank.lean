import RobustCriterion

/-!
# Minimal presentations need not be robust (G11)

G11 asks which robust families are minimal for their dynamics. `RobustSaturation` showed that
every family has a robust presentation of the same dynamics (its saturation) and that adding
derived operations keeps robustness. This module shows that the fewest generators can never be
robust: on the torus `(ZMod m)²` with `m ≥ 3`, the translations need two generators, and no
generating pair of translations is robust.

* `iterate_add`: iterating a translation adds a multiple.
* `not_robust_pair`: on any additive commutative group, a family of translations by `a` and `b`
  (each member one of the two, both used) with `a ∉ ⟨b⟩`, `b ∉ ⟨a⟩` and `2 • a ≠ 0` is not robust.
  The witness is `0` and `a`, the readout "is `b` or `a + b`", and the word "`a`, then `b`".
* `not_cyclic`: for `m ≥ 2`, no single element generates `(ZMod m)²`.
* `torus_pairs_not_robust`: for `m ≥ 3`, every pair of translations that generates `(ZMod m)²`
  is not robust.

Classification for G11: impossibility result. Minimal presentations need not be robust; the
torus's two-element presentations never are. A bounded search (GRA, computed evidence, not
proof) finds that for `m = 3` the least robust generating family of translations has four
members (16 of the 70 four-element generating sets), and for `m = 4, 5` none has at most four.
-/

namespace ToE.TorusRobustRank

open ToE.Composition ToE.FutureQuotient ToE.LayerRobustness ToE.RobustCriterion

universe u

variable {G : Type*} [AddCommGroup G]

/-- **Iterating a translation adds a multiple.** -/
theorem iterate_add (c : G) (n : ℕ) (z : G) : (fun x => x + c)^[n] z = z + n • c := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, succ_nsmul]
    abel

/-- **Two independent translations, one of order above two, are not robust.** -/
theorem not_robust_pair {ι : Type*} (F : ι → G → G) {a b : G} {i j : ι}
    (hall : ∀ k, F k = (fun x => x + a) ∨ F k = (fun x => x + b))
    (hi : F i = fun x => x + a) (hj : F j = fun x => x + b)
    (ha : a ∉ AddSubgroup.zmultiples b) (hb : b ∉ AddSubgroup.zmultiples a)
    (h2 : 2 • a ≠ 0) : ¬ Robust.{u} F := by
  classical
  let P : G → Prop := fun z => z = b ∨ z = a + b
  have ma : ∀ n : ℕ, n • a ∈ AddSubgroup.zmultiples a := fun n =>
    AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) n
  have mb : ∀ n : ℕ, n • b ∈ AddSubgroup.zmultiples b := fun n =>
    AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples b) n
  have key1 : ∀ n : ℕ, ¬ P (0 + n • a) ∧ ¬ P (a + n • a) := fun n => by
    refine ⟨?_, ?_⟩ <;> rintro (h | h) <;> apply hb
    · rw [← h, zero_add]; exact ma n
    · have : b = n • a - a := by rw [zero_add] at h; rw [h]; abel
      rw [this]; exact AddSubgroup.sub_mem _ (ma n) (AddSubgroup.mem_zmultiples a)
    · rw [← h]; exact AddSubgroup.add_mem _ (AddSubgroup.mem_zmultiples a) (ma n)
    · rw [← add_left_cancel h]; exact ma n
  have key2 : ∀ n : ℕ, P (0 + n • b) ↔ P (a + n • b) := fun n => by
    rw [zero_add]
    constructor
    · rintro (h | h)
      · right; rw [h, add_comm]
      · exact absurd (eq_sub_of_add_eq h.symm) fun e =>
          ha (e ▸ AddSubgroup.sub_mem _ (mb n) (AddSubgroup.mem_zmultiples b))
    · rintro (h | h)
      · exact absurd (eq_sub_of_add_eq h) fun e =>
          ha (e ▸ AddSubgroup.sub_mem _ (AddSubgroup.mem_zmultiples b) (mb n))
      · left; exact add_left_cancel h
  intro hR
  let r : G → ULift.{u} Bool := fun z => ULift.up (decide (P z))
  have hm : meetEquiv F r 0 a := fun k n => by
    rcases hall k with hk | hk <;> rw [hk, iterate_add, iterate_add] <;>
      refine congrArg ULift.up (decide_eq_decide.2 ?_)
    · exact ⟨fun h => absurd h (key1 n).1, fun h => absurd h (key1 n).2⟩
    · exact key2 n
  have hj' := congrArg ULift.down (hR _ r 0 a hm [i, j])
  simp only [r, run, hi, hj, decide_eq_decide] at hj'
  have hP : P (0 + a + b) := Or.inr (by rw [zero_add])
  rcases hj'.1 hP with h | h
  · exact h2 (by rw [two_nsmul]; exact add_right_cancel (h.trans (zero_add b).symm))
  · exact ha (by
      rw [show a = 0 by
        have := add_right_cancel h
        exact add_eq_right.1 this]
      exact AddSubgroup.zero_mem _)

/-- **No single element generates `(ZMod m)²`.** -/
theorem not_cyclic {m : ℕ} (hm : 2 ≤ m) (c : ZMod m × ZMod m) :
    AddSubgroup.zmultiples c ≠ ⊤ := by
  have : Fact (1 < m) := ⟨by omega⟩
  intro h
  obtain ⟨k1, h1⟩ := AddSubgroup.mem_zmultiples_iff.1 (h ▸ AddSubgroup.mem_top ((1, 0) : ZMod m × ZMod m))
  obtain ⟨k2, h2⟩ := AddSubgroup.mem_zmultiples_iff.1 (h ▸ AddSubgroup.mem_top ((0, 1) : ZMod m × ZMod m))
  have e11 : (k1 : ZMod m) * c.1 = 1 := by
    have := congrArg Prod.fst h1; rwa [Prod.smul_fst, zsmul_eq_mul] at this
  have e12 : (k1 : ZMod m) * c.2 = 0 := by
    have := congrArg Prod.snd h1; rwa [Prod.smul_snd, zsmul_eq_mul] at this
  have e22 : (k2 : ZMod m) * c.2 = 1 := by
    have := congrArg Prod.snd h2; rwa [Prod.smul_snd, zsmul_eq_mul] at this
  have hk : (k1 : ZMod m) = 0 := by
    calc (k1 : ZMod m) = k1 * (k2 * c.2) := by rw [e22, mul_one]
      _ = k2 * (k1 * c.2) := by ring
      _ = 0 := by rw [e12, mul_zero]
  rw [hk, zero_mul] at e11
  exact zero_ne_one e11

/-- The translations by a pair of vectors. -/
def transl (c : Fin 2 → G) : Fin 2 → G → G := fun k z => z + c k

/-- **On `(ZMod m)²` with `m ≥ 3`, no generating pair of translations is robust.** -/
theorem torus_pairs_not_robust {m : ℕ} (hm : 3 ≤ m) (c : Fin 2 → ZMod m × ZMod m)
    (hc : AddSubgroup.closure (Set.range c) = ⊤) : ¬ Robust.{u} (transl c) := by
  have notmem : ∀ i j : Fin 2, i ≠ j → c i ∉ AddSubgroup.zmultiples (c j) := by
    intro i j hij hmem
    apply not_cyclic (by omega) (c j)
    rw [eq_top_iff, ← hc, AddSubgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = j
    · rw [hk]; exact AddSubgroup.mem_zmultiples _
    · have : k = i := by omega
      rw [this]; exact hmem
  have two : 2 • c 0 ≠ 0 ∨ 2 • c 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    let K : AddSubgroup (ZMod m × ZMod m) :=
      { carrier := {x | 2 • x = 0}
        add_mem' := fun {x y} hx hy => by simp only [Set.mem_ofPred_eq] at *; rw [smul_add, hx, hy, add_zero]
        zero_mem' := by simp
        neg_mem' := fun {x} hx => by simp only [Set.mem_ofPred_eq] at *; rw [smul_neg, hx, neg_zero] }
    have hK : ((1, 0) : ZMod m × ZMod m) ∈ K := by
      have : AddSubgroup.closure (Set.range c) ≤ K := by
        rw [AddSubgroup.closure_le]
        rintro _ ⟨k, rfl⟩
        fin_cases k
        · exact hcon.1
        · exact hcon.2
      exact this (hc ▸ AddSubgroup.mem_top _)
    have h2 : ((2 : ℕ) : ZMod m) = 0 := by
      have := congrArg Prod.fst (show 2 • ((1, 0) : ZMod m × ZMod m) = 0 from hK)
      simpa [nsmul_eq_mul] using this
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 m).1 h2)
    omega
  have hall : ∀ k, transl c k = (fun x => x + c 0) ∨ transl c k = (fun x => x + c 1) := by
    intro k; fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases two with h | h
  · exact not_robust_pair (transl c) hall (i := 0) (j := 1) rfl rfl
      (notmem 0 1 (by decide)) (notmem 1 0 (by decide)) h
  · exact not_robust_pair (transl c) (fun k => (hall k).symm) (i := 1) (j := 0) rfl rfl
      (notmem 1 0 (by decide)) (notmem 0 1 (by decide)) h

end ToE.TorusRobustRank
