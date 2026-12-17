import ScalarPlacement

/-!
# Charge 3 in every tensor representation (G08, premise C5)

`ScalarPlacement` placed a charge-3 scalar in the support block of F when the scalar lies in an
exterior power of F or its conjugate, in S²F or in F ⊗ F*, and left higher tensor
representations open. This module treats every tensor representation F^⊗a ⊗ F*^⊗b, with
F = ℂ⁵ and the split charge y = (−2, −2, −2, 3, 3).

A basis state is a pair of index tuples `u : Fin a → Fin 5`, `v : Fin b → Fin 5`, with charge
Σ y(u k) − Σ y(v l) (`tcharge`).

* `sum_y`: Σ y(u k) = 5·(number of support indices in u) − 2a. So the charge is
  5·(support count difference) − 2(a − b) (`tcharge_eq`).
* `charge_three_iff`: a state of charge 3 occurs in F^⊗a ⊗ F*^⊗b exactly when
  a − b ≡ 1 (mod 5), the N-ality of F.
* `charge_neg_three_iff`: charge −3 occurs exactly when a − b ≡ 4 (mod 5), the N-ality of F*.
* `charge_three_off_support`: in F ⊗ F ⊗ F* (N-ality 1) a charge-3 state carries a colour index,
  so outside the representations of `ScalarPlacement` the charge does not confine the scalar to
  the support block of F.

Classification for C5: exact characterisation and impossibility result. Neutral Yukawa couplings
fix the scalar's N-ality (that of F, or of F* for the conjugate), and in every tensor
representation of that N-ality charge 3 occurs; they do not by themselves place the scalar in
the support block. The restriction to the representations of `ScalarPlacement` stays a premise.
-/

namespace ToE.ScalarTensorCharge

open ToE.ScalarPlacement

/-- Number of support indices (3 or 4) in an index tuple. -/
def supp {a : ℕ} (u : Fin a → Fin 5) : ℕ := (Finset.univ.filter fun k => 3 ≤ (u k : ℕ)).card

/-- Charge of the basis state `u ⊗ v` of F^⊗a ⊗ F*^⊗b. -/
def tcharge {a b : ℕ} (u : Fin a → Fin 5) (v : Fin b → Fin 5) : ℤ :=
  ∑ k, y (u k) - ∑ l, y (v l)

theorem y_eq (i : Fin 5) : y i = 5 * (if 3 ≤ (i : ℕ) then 1 else 0) - 2 := by
  revert i; decide

/-- **The charge of an index tuple counts its support indices.** -/
theorem sum_y {a : ℕ} (u : Fin a → Fin 5) : ∑ k, y (u k) = 5 * (supp u : ℤ) - 2 * a := by
  simp only [y_eq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [supp, Finset.sum_boole, mul_comm]

/-- **The charge of a tensor state.** -/
theorem tcharge_eq {a b : ℕ} (u : Fin a → Fin 5) (v : Fin b → Fin 5) :
    tcharge u v = 5 * ((supp u : ℤ) - supp v) - 2 * ((a : ℤ) - b) := by
  rw [tcharge, sum_y, sum_y]; ring

theorem supp_le {a : ℕ} (u : Fin a → Fin 5) : supp u ≤ a :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- The tuple with its first `q` entries at the support index 3 and the rest at 0. -/
def tup (a q : ℕ) : Fin a → Fin 5 := fun k => if (k : ℕ) < q then 3 else 0

theorem supp_tup {a q : ℕ} (hq : q ≤ a) : supp (tup a q) = q := by
  have : (Finset.univ.filter fun k : Fin a => 3 ≤ ((tup a q k : Fin 5) : ℕ)) =
      Finset.univ.map (Fin.castLEEmb hq) := by
    ext k
    rw [Finset.mem_filter_univ, Finset.mem_map]
    constructor
    · intro h
      by_cases hk : (k : ℕ) < q
      · exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
      · simp only [tup, hk, ↓reduceIte] at h
        exact absurd h (by decide)
    · rintro ⟨j, -, rfl⟩
      have hj : ((Fin.castLEEmb hq j : Fin a) : ℕ) < q := j.2
      simp only [tup, hj, ↓reduceIte]
      decide
  rw [supp, this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every support-count difference in range is attained. -/
theorem exists_diff {a b : ℕ} (d : ℤ) (h1 : -(b : ℤ) ≤ d) (h2 : d ≤ a) :
    ∃ u : Fin a → Fin 5, ∃ v : Fin b → Fin 5, (supp u : ℤ) - supp v = d := by
  rcases le_or_gt 0 d with hd | hd
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    exact ⟨tup a q, tup b 0, by rw [supp_tup (by omega), supp_tup (by omega)]; simp⟩
  · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -d by omega)
    exact ⟨tup a 0, tup b q, by rw [supp_tup (by omega), supp_tup (by omega)]; omega⟩

/-- **Charge 3 occurs in F^⊗a ⊗ F*^⊗b exactly at the N-ality of F.** -/
theorem charge_three_iff (a b : ℕ) :
    (∃ u : Fin a → Fin 5, ∃ v : Fin b → Fin 5, tcharge u v = 3) ↔ ((a : ℤ) - b) % 5 = 1 := by
  constructor
  · rintro ⟨u, v, h⟩
    rw [tcharge_eq] at h
    omega
  · intro h
    obtain ⟨u, v, huv⟩ := exists_diff (a := a) (b := b) ((3 + 2 * ((a : ℤ) - b)) / 5)
      (by omega) (by omega)
    exact ⟨u, v, by rw [tcharge_eq, huv]; omega⟩

/-- **Charge −3 occurs exactly at the N-ality of F*.** -/
theorem charge_neg_three_iff (a b : ℕ) :
    (∃ u : Fin a → Fin 5, ∃ v : Fin b → Fin 5, tcharge u v = -3) ↔ ((a : ℤ) - b) % 5 = 4 := by
  constructor
  · rintro ⟨u, v, h⟩
    rw [tcharge_eq] at h
    omega
  · intro h
    obtain ⟨u, v, huv⟩ := exists_diff (a := a) (b := b) ((2 * ((a : ℤ) - b) - 3) / 5)
      (by omega) (by omega)
    exact ⟨u, v, by rw [tcharge_eq, huv]; omega⟩

/-- **In F ⊗ F ⊗ F* a charge-3 state carries a colour index.** -/
theorem charge_three_off_support :
    tcharge (a := 2) (b := 1) ![0, 3] ![0] = 3 ∧ ((![0, 3] : Fin 2 → Fin 5) 0 : ℕ) < 3 := by
  refine ⟨?_, by decide⟩
  simp [tcharge, y]

end ToE.ScalarTensorCharge
