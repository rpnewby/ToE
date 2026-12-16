import Mathlib

/-!
# The self-conjugacy step for exterior matter, at the level of weights (G08)

`ExteriorMatter` proves that anomaly freedom forces `n₁ = n₂` for SU(3) and `n₁ = n₃` for SU(4),
and then cites `Λ²ℂ³ ≅ (ℂ³)*` and the reality of `Λ²ℂ⁴` to conclude that every anomaly-free
exterior content is self-conjugate, so no chiral matter exists. This file proves that step for
the weights on the diagonal torus.

A traceless charge vector `y : Fin N → ℚ` gives the weights of `ΛᵏF`, the sums of `y` over the
`k`-element subsets, as a multiset (`wts`). Conjugation negates weights (`dual`).

* `wts_dual`: for every `k ≤ N`, the weights of `ΛᵏF` are those of the conjugate of `Λᴺ⁻ᵏF`.
  The complement of a `k`-subset is an `(N − k)`-subset, and the two sums add to `Σ y = 0`.
* `wts_zero`, `wts_top`: `Λ⁰F` and `ΛᴺF` each have the single weight `0`.
* `su3_lambda2_dual`: for SU(3), `Λ²F` has the weights of `F*`.
* `su4_lambda2_self`, `su4_lambda3_dual`: for SU(4), `Λ²F` is self-conjugate on weights and
  `Λ³F` has the weights of `F*`.
* `su3_content_self`, `su4_content_self`: with the multiplicities that anomaly freedom forces
  (`n₁ = n₂`, resp. `n₁ = n₃`), the weights of the whole content are self-conjugate.

Classification for G08: conditional derivation, narrowing a citation. What stays cited is that a
finite-dimensional representation of SU(N) is determined up to isomorphism by its weights on the
maximal torus (character theory), applied to the diagonal torus `Σ y = 0`.
-/

namespace ToE.ExteriorDuality

open Finset

variable {N : ℕ}

/-- The weights of `ΛᵏF` for the diagonal charges `y`: sums over `k`-element subsets. -/
def wts (y : Fin N → ℚ) (k : ℕ) : Multiset ℚ :=
  (powersetCard k (univ : Finset (Fin N))).val.map fun s => ∑ i ∈ s, y i

/-- Conjugation negates every weight. -/
def dual (m : Multiset ℚ) : Multiset ℚ := m.map Neg.neg

theorem dual_dual (m : Multiset ℚ) : dual (dual m) = m := by
  simp [dual, Multiset.map_map]

theorem dual_add (m m' : Multiset ℚ) : dual (m + m') = dual m + dual m' :=
  Multiset.map_add _ _ _

theorem dual_nsmul (n : ℕ) (m : Multiset ℚ) : dual (n • m) = n • dual m :=
  Multiset.map_nsmul _ _ _

/-- Complements match `k`-subsets with `(N − k)`-subsets. -/
theorem powersetCard_compl {k : ℕ} (hk : k ≤ N) :
    powersetCard (N - k) (univ : Finset (Fin N)) =
      (powersetCard k univ).map ⟨compl, compl_injective⟩ := by
  ext t
  simp only [mem_powersetCard, subset_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro ht
    refine ⟨tᶜ, ?_, compl_compl t⟩
    rw [card_compl, Fintype.card_fin, ht]
    omega
  · rintro ⟨s, hs, rfl⟩
    rw [card_compl, Fintype.card_fin, hs]

/-- **The weights of `ΛᵏF` are those of the conjugate of `Λᴺ⁻ᵏF`.** -/
theorem wts_dual (y : Fin N → ℚ) (hy : ∑ i, y i = 0) {k : ℕ} (hk : k ≤ N) :
    wts y k = dual (wts y (N - k)) := by
  rw [wts, wts, powersetCard_compl hk, map_val, dual, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun s _ => ?_
  simp only [Function.comp_apply, Function.Embedding.coeFn_mk]
  have := sum_add_sum_compl s y
  rw [hy] at this
  linarith

theorem wts_zero (y : Fin N → ℚ) : wts y 0 = {0} := by
  simp [wts]

theorem wts_top (y : Fin N → ℚ) (hy : ∑ i, y i = 0) : wts y N = {0} := by
  have h := wts_dual y hy (le_refl N)
  rw [Nat.sub_self, wts_zero] at h
  simpa [dual] using h

/-- **SU(3): `Λ²F` has the weights of `F*`.** -/
theorem su3_lambda2_dual (y : Fin 3 → ℚ) (hy : ∑ i, y i = 0) : wts y 2 = dual (wts y 1) :=
  wts_dual y hy (by norm_num)

/-- **SU(4): `Λ²F` is self-conjugate on weights.** -/
theorem su4_lambda2_self (y : Fin 4 → ℚ) (hy : ∑ i, y i = 0) : wts y 2 = dual (wts y 2) :=
  wts_dual y hy (by norm_num)

/-- **SU(4): `Λ³F` has the weights of `F*`.** -/
theorem su4_lambda3_dual (y : Fin 4 → ℚ) (hy : ∑ i, y i = 0) : wts y 3 = dual (wts y 1) :=
  wts_dual y hy (by norm_num)

/-- **SU(3): with `n₁ = n₂`, the content `n₁ Λ¹F ⊕ n₂ Λ²F` is self-conjugate on weights.** -/
theorem su3_content_self (y : Fin 3 → ℚ) (hy : ∑ i, y i = 0) {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    dual (n₁ • wts y 1 + n₂ • wts y 2) = n₁ • wts y 1 + n₂ • wts y 2 := by
  subst h
  rw [dual_add, dual_nsmul, dual_nsmul, su3_lambda2_dual y hy, dual_dual, add_comm]

/-- **SU(4): with `n₁ = n₃`, the content `n₁ Λ¹F ⊕ n₂ Λ²F ⊕ n₃ Λ³F` is self-conjugate on
weights.** -/
theorem su4_content_self (y : Fin 4 → ℚ) (hy : ∑ i, y i = 0) {n₁ n₂ n₃ : ℕ} (h : n₁ = n₃) :
    dual (n₁ • wts y 1 + n₂ • wts y 2 + n₃ • wts y 3) =
      n₁ • wts y 1 + n₂ • wts y 2 + n₃ • wts y 3 := by
  subst h
  rw [dual_add, dual_add, dual_nsmul, dual_nsmul, dual_nsmul, su4_lambda3_dual y hy, dual_dual,
    ← su4_lambda2_self y hy]
  abel

end ToE.ExteriorDuality
