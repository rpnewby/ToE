import AffineCriterion

/-!
# Robust affine maps on ℕ, translations included (G11)

G11, in the scope the owner set on 17 December 2026 (finitely generated monoids on a countable
state space). `AffineCriterion` showed that a finite family of affine maps `z ↦ a * z + b` of ℕ
whose members are the identity or have slope at least 2 is robust exactly when it is covered,
and left open families with translations other than the successor. This module closes that case.
For a finite family with every slope at least 1, robust holds exactly when the family contains
the successor or is covered. The successor is the only source of robust families that are not
covered.

* `iff_of_chain`: a property that every link respects is constant along chains of links.
* `covered_of_robust`: without the successor, robust families are covered. Take a word
  `g z = A * z + B` that is no iterate of a member. Let `L` be the product of the offsets, take
  `x` a large multiple of `L` and `d` large with `B + d ≡ 1 (mod L)`, and cut at
  `K = g x + e * d`, with `e = 0` when `A = 1` and `e = 1` otherwise. The property "same residue
  as `K` mod `d` implies at most `K`" is respected by every link of `(x, x + d)`. For a translation
  by `s ≥ 2`, crossing the cut needs `s` to divide a number that is `1` mod `L`. For a slope other
  than `A`, sizes keep the link on one side. For slope `A`, residues force the offset to be `B`.
  The property holds at `g x` and fails at `g (x + d)`, so they are not joined.
* `robust_iff`: the criterion.

Classification for G11, affine maps of ℕ with slopes at least 1: an exact criterion for finite
families. Robust exactly when the family contains the successor or is covered.
-/

namespace ToE.AffineTranslations

open ToE.Composition ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion ToE.AffineMaps
  ToE.AffineCriterion
open Function

universe u

variable {ι X : Type*}

/-- **A property that every link respects is constant along chains of links.** -/
theorem iff_of_chain {F : ι → X → X} {x y u v : X} (Q : X → Prop)
    (hQ : ∀ a b, Link F x y a b → (Q a ↔ Q b)) (h : Relation.EqvGen (Link F x y) u v) :
    Q u ↔ Q v := by
  induction h with
  | rel a b hab => exact hQ a b hab
  | refl => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- Numbers with the same residue mod `d`, less than `d` apart, are equal. -/
theorem eq_of_mod_eq {d u K : ℕ} (h : u % d = K % d) (h1 : u ≤ K) (h2 : K < u + d) : u = K := by
  have hd : d ∣ K - u := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)
  rcases Nat.eq_zero_or_pos (K - u) with h0 | hpos
  · omega
  · exact absurd (Nat.le_of_dvd hpos hd) (by omega)

/-- **Iterating a translation adds a multiple.** -/
theorem iterate_translation (s n z : ℕ) : (fun z : ℕ => 1 * z + s)^[n] z = z + n * s := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply, ih]; ring

/-- **Without the successor, robust affine families are covered.** Every slope is at least 1
and no member is `z ↦ z + 1`. -/
theorem covered_of_robust [Fintype ι] {a b : ι → ℕ} (ha : ∀ i, 1 ≤ a i)
    (hs : ∀ i, ¬ (a i = 1 ∧ b i = 1)) (hR : Robust.{u} (affN a b)) :
    Covered (affN a b) := by
  intro w
  obtain ⟨A, B, hA, hw⟩ := run_affine (b := b) ha w
  by_contra hno
  simp only [not_exists] at hno
  have hg : ∀ i n, (∀ z, (affN a b i)^[n] z = A * z + B) → False := fun i n h =>
    hno i n (funext fun z => by rw [hw, h])
  -- the sizes
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ i, ∑ n ∈ Finset.range (A + 1), (affN a b i)^[n] 0 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ∏ i, max 1 (b i) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL]; exact Finset.prod_pos fun i _ => lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hbL : ∀ i, 1 ≤ b i → b i ∣ L := fun i hi => by
    have := Finset.dvd_prod_of_mem (fun i => max 1 (b i)) (Finset.mem_univ i)
    rw [← hL, max_eq_right hi] at this
    exact this
  obtain ⟨P, hP⟩ : ∃ P, P = L * (B + (M + B + 1)) := ⟨_, rfl⟩
  have hPge : B + (M + B + 1) ≤ P := hP ▸ Nat.le_mul_of_pos_left _ hL1
  obtain ⟨d, hd⟩ : ∃ d, d = P + 1 - B := ⟨_, rfl⟩
  have hdM : M + B + 2 ≤ d := by omega
  obtain ⟨x, hx⟩ : ∃ x, x = L * (M + A * d + B + 1) := ⟨_, rfl⟩
  have hxge : M + A * d + B + 1 ≤ x := hx ▸ Nat.le_mul_of_pos_left _ hL1
  have hAd : d ≤ A * d := Nat.le_mul_of_pos_left d hA
  obtain ⟨e, he⟩ : ∃ e, (A = 1 ∧ e = 0) ∨ (2 ≤ A ∧ e = 1) := by
    rcases Nat.lt_or_ge A 2 with h | h
    · exact ⟨0, Or.inl ⟨by omega, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨h, rfl⟩⟩
  have hed : e * d ≤ d := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  obtain ⟨K, hK⟩ : ∃ K, K = A * x + B + e * d := ⟨_, rfl⟩
  have hAx : (A - 1) * x + x = A * x := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hA]
  have hAd' : (A - 1) * d + d = A * d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hA]
  -- the cut
  let Q : ℕ → Prop := fun v => v % d = K % d → v ≤ K
  have hlink : ∀ i n, (Q ((affN a b i)^[n] x) ↔ Q ((affN a b i)^[n] (x + d))) := by
    intro i n
    have hit : ∀ z, (affN a b i)^[n] z = a i ^ n * z + (affN a b i)^[n] 0 := fun z =>
      iterate_affine (a i) (b i) n z
    have hgi : a i ^ n = A → (affN a b i)^[n] 0 = B → False := fun h1 h2 =>
      hg i n fun z => by rw [hit, h1, h2]
    have hcase : (a i = 1 ∧ b i = 0) ∨ (a i = 1 ∧ 2 ≤ b i) ∨ 2 ≤ a i := by
      have := ha i; have := hs i; omega
    -- an affine map with slope `a i` at least 2 has small offsets below slope `A`
    have hcM : 2 ≤ a i → a i ^ n ≤ A → (affN a b i)^[n] 0 ≤ M := by
      intro h2 hpA
      have hn : n ≤ A := by
        have h2n : 2 ^ n ≤ a i ^ n := Nat.pow_le_pow_left h2 n
        have : n < 2 ^ n := Nat.lt_two_pow_self
        omega
      rw [hM]
      calc (affN a b i)^[n] 0 ≤ ∑ m ∈ Finset.range (A + 1), (affN a b i)^[m] 0 :=
            Finset.single_le_sum (f := fun m => (affN a b i)^[m] 0) (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.2 (by omega))
        _ ≤ ∑ j, ∑ m ∈ Finset.range (A + 1), (affN a b j)^[m] 0 :=
            Finset.single_le_sum (f := fun j => ∑ m ∈ Finset.range (A + 1),
              (affN a b j)^[m] 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have htr : a i = 1 → (affN a b i)^[n] 0 = n * b i := fun h1 => by
      have hf : affN a b i = fun z => 1 * z + b i := by funext z; simp [affN, h1]
      rw [hf, iterate_translation, zero_add]
    rw [hit x, hit (x + d)]
    generalize hp : a i ^ n = p at hgi hcM
    generalize hc : (affN a b i)^[n] 0 = c at hgi hcM htr
    have hpd : p * (x + d) + c = p * x + c + p * d := by ring
    have hres : (p * (x + d) + c) % d = (p * x + c) % d := by
      rw [hpd, Nat.add_mul_mod_self_right]
    -- crossing the cut is impossible
    have key : (p * x + c) % d = K % d → p * x + c ≤ K → K < p * (x + d) + c → False := by
      intro hr h1 h2
      rcases hcase with ⟨ha1, hb0⟩ | ⟨ha1, hb2⟩ | ha2
      · -- the identity
        have hp1 : p = 1 := by rw [← hp, ha1, one_pow]
        have hc0 : c = 0 := by
          rw [← hc]; exact iterate_fixed (by simp [affN, ha1, hb0]) n
        subst hp1 hc0
        simp only [one_mul, add_zero] at hr h1 h2
        have hxK := eq_of_mod_eq hr h1 h2
        rcases he with ⟨hA1, rfl⟩ | ⟨hA2, rfl⟩
        · exact hgi (by rw [hA1]) (by subst hA1; omega)
        · have : 2 * x ≤ A * x := Nat.mul_le_mul_right x hA2
          omega
      · -- a translation by at least 2
        have hp1 : p = 1 := by rw [← hp, ha1, one_pow]
        have hcn := htr ha1
        subst hp1
        simp only [one_mul] at hr h1 h2
        have hxK := eq_of_mod_eq hr h1 (by omega)
        rcases he with ⟨hA1, rfl⟩ | ⟨hA2, rfl⟩
        · exact hgi hA1.symm (by subst hA1; omega)
        · -- `b i` would divide a number that is `1` mod `L`
          have hbi : b i ∣ L := hbL i (by omega)
          have hdiv : b i ∣ (A - 1) * x + P :=
            dvd_add (dvd_mul_of_dvd_right (hx ▸ dvd_mul_of_dvd_left hbi _) _)
              (hP ▸ dvd_mul_of_dvd_left hbi _)
          have hc' : c = (A - 1) * x + P + 1 := by omega
          have h1 : b i ∣ 1 := (Nat.dvd_add_right hdiv).1 (hc' ▸ hcn ▸ dvd_mul_left _ _)
          have := Nat.le_of_dvd one_pos h1
          omega
      · -- slope at least 2
        rcases Nat.lt_or_ge A p with hpA | hpA
        · -- too steep: both ends lie above the cut
          have : A * x + x ≤ p * x := by nlinarith
          omega
        · have hcm := hcM ha2 hpA
          rcases Nat.lt_or_ge p A with hpA' | hpA'
          · -- too shallow: both ends lie below the cut
            have h1' : p * x ≤ (A - 1) * x := Nat.mul_le_mul_right x (by omega)
            have h2' : p * d ≤ (A - 1) * d := Nat.mul_le_mul_right d (by omega)
            rcases he with ⟨hA1, rfl⟩ | ⟨hA2, rfl⟩
            · omega
            · rw [hpd] at h2
              omega
          · -- slope `A`: the offsets agree
            have hpe : p = A := le_antisymm hpA hpA'
            subst hpe
            have hr' : (p * x + c) % d = (p * x + B) % d := by
              rw [hr, hK, Nat.add_mul_mod_self_right]
            rcases le_total c B with hcB | hcB
            · exact hgi rfl (by have := eq_of_mod_eq hr' (by omega) (by omega); omega)
            · exact hgi rfl (by have := eq_of_mod_eq hr'.symm (by omega) (by omega); omega)
    constructor
    · intro hq hr2
      have hr1 : (p * x + c) % d = K % d := hres ▸ hr2
      by_contra hgt
      exact key hr1 (hq hr1) (by omega)
    · intro hq hr1
      have := hq (hres.trans hr1)
      rw [hpd] at this
      omega
  have hQ : ∀ u v, Link (affN a b) x (x + d) u v → (Q u ↔ Q v) := by
    rintro _ _ ⟨i, n, rfl, rfl⟩
    exact hlink i n
  have hc := connected_of_robust hR x (x + d) w
  rw [hw, hw] at hc
  have hiff := iff_of_chain Q hQ hc
  have hlow : Q (A * x + B) := fun _ => by omega
  have hres : (A * (x + d) + B) % d = K % d := by
    rw [hK, show A * (x + d) + B = A * x + B + A * d by ring, Nat.add_mul_mod_self_right,
      Nat.add_mul_mod_self_right]
  have := hiff.1 hlow hres
  rw [show A * (x + d) + B = A * x + B + A * d by ring] at this
  rcases he with ⟨hA1, rfl⟩ | ⟨hA2, rfl⟩
  · subst hA1; omega
  · have : 2 * d ≤ A * d := Nat.mul_le_mul_right d hA2
    omega

/-- **Robust exactly when the family contains the successor or is covered.** For finite affine
families of ℕ with every slope at least 1. -/
theorem robust_iff [Fintype ι] {a b : ι → ℕ} (ha : ∀ i, 1 ≤ a i) :
    Robust.{u} (affN a b) ↔ (∃ i, a i = 1 ∧ b i = 1) ∨ Covered (affN a b) := by
  constructor
  · intro h
    by_cases hs : ∃ i, a i = 1 ∧ b i = 1
    · exact Or.inl hs
    · exact Or.inr (covered_of_robust ha (fun i hi => hs ⟨i, hi⟩) h)
  · rintro (⟨i, hi⟩ | h)
    · exact robust_of_succ ha hi
    · exact robust_of_cover h

end ToE.AffineTranslations
