import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# For SU(N), N ≥ 6, chiral anomaly-free exterior content needs more than 15 dimensions

Content is a list of exterior powers ΛᵏF, 1 ≤ k ≤ N − 1 (repetition allowed), of dimension
Σ C(N, k). Its conjugate replaces each k by N − k; it is chiral when it is not a permutation of
its conjugate. Cubic anomaly coefficients enter as a function A with the known values
A 1 = 1, A 2 = N − 4 (`AnomalyForcesFive.lam2_identity`), A (N − 1) = −1, A (N − 2) = −(N − 4)
(conjugation, cited). No other value of A is used.

`exterior_bound`: if N ≥ 6 and the content is chiral and anomaly-free, its dimension is at
least 16. With `su5_minimal_chiral` (dimension 15 at N = 5) and the N = 3, 4 results, N = 5 gives
the least chiral anomaly-free exterior content over all N ≥ 3.
-/

namespace ToE.ExteriorBound

theorem choose_mono_to_half (n a : ℕ) : ∀ k, a ≤ k → k ≤ n / 2 → n.choose a ≤ n.choose k := by
  intro k hak hk
  induction k, hak using Nat.le_induction with
  | base => exact le_refl _
  | succ k hak ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_ge (n a k : ℕ) (ha : a ≤ n / 2) (hak : a ≤ k) (hk : k ≤ n - a) :
    n.choose a ≤ n.choose k := by
  by_cases h : k ≤ n / 2
  · exact choose_mono_to_half n a k hak h
  · rw [← Nat.choose_symm (by omega : k ≤ n)]
    exact choose_mono_to_half n a (n - k) (by omega) (by omega)

def dim (N : ℕ) (c : List ℕ) : ℕ := (c.map (Nat.choose N)).sum
def conj (N : ℕ) (c : List ℕ) : List ℕ := c.map (N - ·)
def anomaly (A : ℕ → ℤ) (c : List ℕ) : ℤ := (c.map A).sum

theorem exterior_bound (N : ℕ) (hN : 6 ≤ N) (A : ℕ → ℤ) (h1 : A 1 = 1) (hN1 : A (N - 1) = -1)
    (h2 : A 2 = (N : ℤ) - 4) (hN2 : A (N - 2) = -((N : ℤ) - 4))
    (c : List ℕ) (hc : ∀ k ∈ c, 1 ≤ k ∧ k ≤ N - 1) (hchiral : ¬ c.Perm (conj N c))
    (hA : anomaly A c = 0) : 16 ≤ dim N c := by
  by_contra hd
  push_neg at hd
  have hN1' : N.choose 1 = N := Nat.choose_one_right N
  have big : ∀ k ∈ c, N ≤ N.choose k := fun k hk => by
    have := choose_ge N 1 k (by omega) (hc k hk).1 (by have := (hc k hk).2; omega)
    rwa [hN1'] at this
  have mid : ∀ k ∈ c, 2 ≤ k → k ≤ N - 2 → N.choose 2 ≤ N.choose k := fun k hk h2' h3 =>
    choose_ge N 2 k (by omega) h2' h3
  have c2 : 15 ≤ N.choose 2 := by
    rw [Nat.choose_two_right]
    have : 30 ≤ N * (N - 1) := by
      have : 5 ≤ N - 1 := by omega
      nlinarith
    omega
  match c, hc, hchiral, hA, hd, big, mid with
  | [], _, hch, _, _, _, _ => exact hch (List.Perm.refl _)
  | [k], hc, hch, hA, hd, big, mid =>
    simp [dim] at hd
    simp [anomaly] at hA
    have hk := hc k (by simp)
    by_cases hkm : 2 ≤ k ∧ k ≤ N - 2
    · have hm := mid k (by simp) hkm.1 hkm.2
      have hN6 : N = 6 := by
        by_contra hne
        have : 21 ≤ N.choose 2 := by
          rw [Nat.choose_two_right]
          have h7 : 7 ≤ N := by omega
          have h6 : 6 ≤ N - 1 := by omega
          have : 42 ≤ N * (N - 1) := by nlinarith
          omega
        omega
      subst hN6
      have hk4 : k ≤ 4 := by omega
      have hk2 : 2 ≤ k := hkm.1
      interval_cases k <;> simp_all [Nat.choose]
    · have : k = 1 ∨ k = N - 1 := by omega
      rcases this with rfl | rfl
      · rw [h1] at hA; exact absurd hA (by norm_num)
      · rw [hN1] at hA; exact absurd hA (by norm_num)
  | [k1, k2], hc, hch, hA, hd, big, mid =>
    simp [dim] at hd
    simp [anomaly] at hA
    have b1 := big k1 (by simp)
    have b2 := big k2 (by simp)
    have e1 : k1 = 1 ∨ k1 = N - 1 := by
      have := hc k1 (by simp)
      by_contra hne
      have := mid k1 (by simp) (by omega) (by omega); omega
    have e2 : k2 = 1 ∨ k2 = N - 1 := by
      have := hc k2 (by simp)
      by_contra hne
      have := mid k2 (by simp) (by omega) (by omega); omega
    rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
    · rw [h1] at hA; norm_num at hA
    · apply hch; simp only [conj, List.map_cons, List.map_nil]
      rw [show N - (N - 1) = 1 by omega]; exact List.Perm.swap _ _ _
    · apply hch; simp only [conj, List.map_cons, List.map_nil]
      rw [show N - (N - 1) = 1 by omega]; exact List.Perm.swap _ _ _
    · rw [hN1] at hA; norm_num at hA
  | k1 :: k2 :: k3 :: rest, _, _, _, hd, big, _ =>
    simp only [dim, List.map_cons, List.sum_cons] at hd
    have := big k1 (by simp)
    have := big k2 (by simp)
    have := big k3 (by simp)
    omega

end ToE.ExteriorBound
