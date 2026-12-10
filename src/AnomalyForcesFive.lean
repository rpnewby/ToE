import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# One copy each of Λ²F and F*: anomaly freedom forces dim F = 5 with blocks 3 + 2

F = ℂᵖ ⊕ ℂˢ with gauge group SU(p) × SU(s) acting blockwise. A diagonal traceless generator of
SU(p) with entries x₁, …, x_p has weights on
* Λ²(ℂᵖ): xᵢ + xⱼ (i < j), summed by `lam2Cube`;
* ℂᵖ ⊗ ℂˢ: each xᵢ, s times;
* Λ²(ℂˢ): 0;
* F* = (ℂᵖ)* ⊕ (ℂˢ)*: −xᵢ and 0.
`cubicAnomaly p s x` is the sum of the cubes of these weights: the SU(p)³ anomaly coefficient of
Λ²F ⊕ F* along that generator.

* `lam2_identity`: Σ_{i<j}(xᵢ + xⱼ)³ = (p − 4) Σ xᵢ³ + 3 (Σ xᵢ²)(Σ xᵢ), for every x.
* `anomaly_formula`: for traceless x, `cubicAnomaly p s x = (p + s − 5) Σ xᵢ³`.
* `exists_nonzero_cubic`: for p ≥ 3 some traceless x has Σ xᵢ³ ≠ 0.
* `dim_forced`: if both blocks are non-abelian (p, s ≥ 2), at least one has size ≥ 3, and
  Λ²F ⊕ F* is free of both cubic anomalies, then {p, s} = {3, 2}; in particular dim F = 5.

Inputs, stated: matter occupies exactly one Λ²F and one F* (the book's C2 premise); F splits
into two blocks acting by SU(p) × SU(s), both non-abelian, one able to carry a cubic anomaly.
The weight bookkeeping is the standard branching of Λ² of a direct sum; it is encoded, not
derived from an exterior-algebra library. The cube-sum on the diagonal Cartan detects the
d-symbol anomaly (Chevalley restriction); that equivalence is standard and not formalised.

Scope (blind review, 10 Dec 2026). This is the Georgi–Glashow result that Λ²N ⊕ N̄ of SU(N) has
cubic anomaly coefficient N − 5. It does not derive five from anomaly freedom alone:
`general_family_anomaly_free` shows Λ²F ⊕ (N − 4)F* is anomaly-free for every N, so the
multiplicity "one F*" is equivalent to N = 5. Hypercharge, mixed, gravitational and global SU(2)
anomalies are not treated here.
-/

open Finset

namespace ToE.AnomalyForcesFive

/-- Sum of (xᵢ + xⱼ)³ over the pairs i < j, by peeling off index 0. -/
def lam2Cube : (n : ℕ) → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, x => (∑ j : Fin n, (x 0 + x j.succ) ^ 3) + lam2Cube n (fun j => x j.succ)

theorem lam2_identity : ∀ (n : ℕ) (x : Fin n → ℚ),
    lam2Cube n x = ((n : ℚ) - 4) * (∑ i, x i ^ 3) + 3 * (∑ i, x i ^ 2) * (∑ i, x i)
  | 0, x => by simp [lam2Cube]
  | n + 1, x => by
    rw [lam2Cube, lam2_identity n]
    have key : ∀ j : Fin n, (x 0 + x j.succ) ^ 3 =
        x 0 ^ 3 + 3 * x 0 ^ 2 * x j.succ + 3 * x 0 * x j.succ ^ 2 + x j.succ ^ 3 := by
      intro j; ring
    rw [Finset.sum_congr rfl (fun j _ => key j)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_succ (n := n)]
    push_cast
    ring

/-- SU(p)³ anomaly of Λ²(ℂᵖ ⊕ ℂˢ) ⊕ (ℂᵖ ⊕ ℂˢ)* along the generator x. -/
def cubicAnomaly (p s : ℕ) (x : Fin p → ℚ) : ℚ :=
  lam2Cube p x + (s : ℚ) * (∑ i, x i ^ 3) - (∑ i, x i ^ 3)

theorem anomaly_formula (p s : ℕ) (x : Fin p → ℚ) (h : ∑ i, x i = 0) :
    cubicAnomaly p s x = ((p : ℚ) + s - 5) * (∑ i, x i ^ 3) := by
  rw [cubicAnomaly, lam2_identity, h]; ring

theorem exists_nonzero_cubic (p : ℕ) (hp : 3 ≤ p) :
    ∃ x : Fin p → ℚ, (∑ i, x i = 0) ∧ (∑ i, x i ^ 3) ≠ 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
  refine ⟨fun i => if i.val = 0 then 1 else if i.val = 1 then 1 else if i.val = 2 then -2 else 0,
    ?_, ?_⟩
  · simp [Fin.sum_univ_succ]
    norm_num
  · simp [Fin.sum_univ_succ]
    norm_num

/-- Both cubic anomalies vanish for every traceless generator of each block. -/
def AnomalyFree (p s : ℕ) : Prop :=
  (∀ x : Fin p → ℚ, ∑ i, x i = 0 → cubicAnomaly p s x = 0) ∧
  (∀ y : Fin s → ℚ, ∑ i, y i = 0 → cubicAnomaly s p y = 0)

theorem block_sum_five (p s : ℕ) (hp : 3 ≤ p) (hA : ∀ x : Fin p → ℚ, ∑ i, x i = 0 →
    cubicAnomaly p s x = 0) : p + s = 5 := by
  obtain ⟨x, hx, hc⟩ := exists_nonzero_cubic p hp
  have := hA x hx
  rw [anomaly_formula p s x hx] at this
  have h5 : (p : ℚ) + s - 5 = 0 := by
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hc
  have : ((p + s : ℕ) : ℚ) = 5 := by push_cast; linarith
  exact_mod_cast this

/-- **Dimension five is forced.** Two non-abelian blocks, one of size at least 3, and an
anomaly-free Λ²F ⊕ F* give blocks {3, 2}. -/
theorem dim_forced (p s : ℕ) (hp : 2 ≤ p) (hs : 2 ≤ s) (h3 : 3 ≤ p ∨ 3 ≤ s)
    (hA : AnomalyFree p s) : (p = 3 ∧ s = 2) ∨ (p = 2 ∧ s = 3) := by
  rcases h3 with h | h
  · have := block_sum_five p s h hA.1; omega
  · have := block_sum_five s p h hA.2; omega

/-- Conversely (3, 2) is anomaly-free, so the hypothesis is consistent. -/
theorem three_two_anomaly_free : AnomalyFree 3 2 := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [anomaly_formula 3 2 x hx]; norm_num
  · rw [anomaly_formula 2 3 y hy]; norm_num

/-- The general anomaly-free family: Λ²F ⊕ (p + s − 4)F* is free of the cubic anomaly for
every block sizes. So one copy of F* is what selects dim F = 5. -/
theorem general_family_anomaly_free (p s : ℕ) (x : Fin p → ℚ) (h : ∑ i, x i = 0) :
    lam2Cube p x + (s : ℚ) * (∑ i, x i ^ 3) - ((p : ℚ) + s - 4) * (∑ i, x i ^ 3) = 0 := by
  rw [lam2_identity, h]; ring

/-- Cross-check against the explicit ten-pair sum for n = 5. -/
theorem lam2Cube_five (x : Fin 5 → ℚ) :
    lam2Cube 5 x = (x 0 + x 1) ^ 3 + (x 0 + x 2) ^ 3 + (x 0 + x 3) ^ 3 + (x 0 + x 4) ^ 3 +
      (x 1 + x 2) ^ 3 + (x 1 + x 3) ^ 3 + (x 1 + x 4) ^ 3 + (x 2 + x 3) ^ 3 + (x 2 + x 4) ^ 3 +
      (x 3 + x 4) ^ 3 := by
  simp [lam2Cube, Fin.sum_univ_succ]
  ring

end ToE.AnomalyForcesFive
