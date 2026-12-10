import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Canon linkage lemmas (8 Dec 2026). Integer facts only; no physics premise is encoded. -/
namespace GM.CanonLinkage

/-- Determinant compatibility of block charges on C^3 + C^2 forces a = -2c, b = 3c. -/
theorem det_compat (a b : ℤ) (h : 3 * a + 2 * b = 0) : ∃ c : ℤ, a = -2 * c ∧ b = 3 * c :=
  ⟨b / 3, by omega, by omega⟩

/-- With primitivity (every common divisor is a unit) the charges are ±(-2, 3). -/
theorem det_compat_primitive (a b : ℤ) (h : 3 * a + 2 * b = 0)
    (hp : ∀ d : ℤ, d ∣ a → d ∣ b → d = 1 ∨ d = -1) :
    (a = -2 ∧ b = 3) ∨ (a = 2 ∧ b = -3) := by
  obtain ⟨c, rfl, rfl⟩ := det_compat a b h
  have hc := hp c ⟨-2, by ring⟩ ⟨3, by ring⟩
  rcases hc with rfl | rfl
  · left; constructor <;> ring
  · right; constructor <;> ring

/-- The one-family charges (Q, Ubar, Dbar, L, Ebar) = (1, -4, 2, -3, 6) cancel all local anomalies
and the Witten anomaly. Multiplicities: colour dimension and weak dimension of each multiplet. -/
theorem family_anomaly_free :
    (2 - 1 - 1 : ℤ) = 0 ∧                                  -- SU(3)^3 (triplet index signs x weak dim)
    (2 * 1 + (-4) + 2 : ℤ) = 0 ∧                           -- SU(3)^2 U(1)
    (3 * 1 + (-3) : ℤ) = 0 ∧                               -- SU(2)^2 U(1)
    (6 * 1 + 3 * (-4) + 3 * 2 + 2 * (-3) + 6 : ℤ) = 0 ∧    -- gravitational
    (6 * 1 ^ 3 + 3 * (-4) ^ 3 + 3 * 2 ^ 3 + 2 * (-3) ^ 3 + 6 ^ 3 : ℤ) = 0 ∧  -- U(1)^3
    (3 + 1 : ℕ) % 2 = 0 := by                               -- Witten: even number of doublets
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Inventory uniqueness: with Q charge 1, local anomaly freedom of the five multiplets leaves
exactly two charge assignments, related by exchanging Ubar and Dbar. -/
theorem inventory_unique (u d l e : ℤ)
    (h1 : 2 + u + d = 0) (h2 : 3 + l = 0) (h3 : 6 + 3 * u + 3 * d + 2 * l + e = 0)
    (h4 : 6 + 3 * u ^ 3 + 3 * d ^ 3 + 2 * l ^ 3 + e ^ 3 = 0) :
    (u = -4 ∧ d = 2 ∧ l = -3 ∧ e = 6) ∨ (u = 2 ∧ d = -4 ∧ l = -3 ∧ e = 6) := by
  have hl : l = -3 := by omega
  have hd : d = -2 - u := by omega
  have he : e = 6 := by omega
  subst hl hd he
  have key : (u + 4) * (u - 2) = 0 := by
    have h := h4
    ring_nf at h ⊢
    linarith
  rcases Int.mul_eq_zero.mp key with h | h
  · left; omega
  · right; omega

/-- Gauge index sums: on the carrier F the primitive U(1) trace is 30 against 1/2 for each simple
factor (ratio 60); on one family it is 120 against 2 and 2 (four doublets, four triplets, each 1/2). -/
theorem index_ratios :
    (3 * (-2) ^ 2 + 2 * 3 ^ 2 : ℤ) = 30 ∧
    (6 * 1 ^ 2 + 3 * (-4) ^ 2 + 3 * 2 ^ 2 + 2 * (-3) ^ 2 + 6 ^ 2 : ℤ) = 120 ∧
    (120 : ℤ) * 1 = 60 * 2 ∧
    (3 * 120 : ℤ) = 5 * (36 * 2) := by            -- with Y = Q/6: index_Y / index_SU2 = 5/3
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end GM.CanonLinkage
