import Mathlib

/-!
# The exchange sign of composite matter (G09, exchange)

A composite is created by the product of its constituents' creation operators. If every
constituent of one composite anticommutes with every constituent of another (the cross-mode
sign −1, premise P5; `CrossModeSign` shows the mode algebra alone does not fix it), the two
composites exchange with sign (−1)^(n·m), for n and m constituents.

Throughout, `R` is any ring (the operators); nothing about the representation is used.

* `anticomm_prod`: an operator anticommuting with each of `m` operators passes their product
  with sign (−1)^m.
* `exchange_sign`: two products of `n` and `m` pairwise-anticommuting operators exchange with
  sign (−1)^(n·m).
* `identical_sign`: for two composites of the same size n, the sign is (−1)^n: odd composites
  are fermions, even composites are bosons.
* `proton_fermion`, `hydrogen_boson`, `helium4_boson`, `helium3_fermion`: counting quarks and
  electrons, the proton (3) is a fermion, the hydrogen atom (4) a boson, helium-4 (12 + 2) a
  boson and helium-3 (9 + 2) a fermion.

Classification for G09 (exchange): conditional derivation. Given the cross-mode sign −1 between
constituents, the statistics of every composite is fixed by the parity of its constituent count.
This is exact operator algebra; it does not show that the composite behaves as a single
particle, which needs the binding to be tight relative to the probe (not formalised). No physical
time, Hamiltonian or unit binding is used, so C00 stays held.
-/

namespace ToE.CompositeExchange

variable {R : Type*} [Ring R]

/-- **One operator through a product.** -/
theorem anticomm_prod (x : R) (ys : List R) (h : ∀ y ∈ ys, x * y = -(y * x)) :
    x * ys.prod = (-1) ^ ys.length * (ys.prod * x) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have hy := h y (List.mem_cons_self ..)
    have hys := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.prod_cons, List.length_cons, pow_succ]
    calc x * (y * ys.prod) = (x * y) * ys.prod := by rw [mul_assoc]
      _ = -(y * x) * ys.prod := by rw [hy]
      _ = -(y * (x * ys.prod)) := by rw [neg_mul, mul_assoc]
      _ = -(y * ((-1) ^ ys.length * (ys.prod * x))) := by rw [hys]
      _ = (-1) ^ ys.length * (-1) * (y * ys.prod * x) := by
        rw [← mul_assoc y, ← ((Commute.neg_one_left y).pow_left ys.length).eq, mul_neg_one,
          neg_mul]
        simp only [mul_assoc]

/-- **Exchange of two composites.** -/
theorem exchange_sign (xs ys : List R) (h : ∀ x ∈ xs, ∀ y ∈ ys, x * y = -(y * x)) :
    xs.prod * ys.prod = (-1) ^ (xs.length * ys.length) * (ys.prod * xs.prod) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := anticomm_prod x ys (h x (List.mem_cons_self ..))
    have hxs := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.prod_cons, List.length_cons, add_mul, one_mul, pow_add]
    have hc : ∀ k : ℕ, Commute ((-1 : R) ^ k) x := fun k => (Commute.neg_one_left x).pow_left k
    calc x * xs.prod * ys.prod = x * (xs.prod * ys.prod) := by rw [mul_assoc]
      _ = x * ((-1) ^ (xs.length * ys.length) * (ys.prod * xs.prod)) := by rw [hxs]
      _ = (-1) ^ (xs.length * ys.length) * ((x * ys.prod) * xs.prod) := by
        rw [← mul_assoc, ← (hc _).eq, mul_assoc, mul_assoc]
      _ = (-1) ^ (xs.length * ys.length) * (((-1) ^ ys.length * (ys.prod * x)) * xs.prod) := by
        rw [hx]
      _ = (-1) ^ (xs.length * ys.length) * (-1) ^ ys.length * (ys.prod * (x * xs.prod)) := by
        simp only [mul_assoc]

/-- The sign for two composites of the same size. -/
theorem identical_sign (n : ℕ) : ((-1 : ℤ) ^ (n * n)) = (-1) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, (h.mul_right n).neg_one_pow]
  · rw [h.neg_one_pow, (h.mul h).neg_one_pow]

/-- **The proton (3 quarks) is a fermion.** -/
theorem proton_fermion : (-1 : ℤ) ^ (3 * 3) = -1 := by norm_num

/-- **The hydrogen atom (3 quarks and an electron) is a boson.** -/
theorem hydrogen_boson : (-1 : ℤ) ^ (4 * 4) = 1 := by norm_num

/-- **Helium-4 (12 quarks and 2 electrons) is a boson.** -/
theorem helium4_boson : (-1 : ℤ) ^ (14 * 14) = 1 := by norm_num

/-- **Helium-3 (9 quarks and 2 electrons) is a fermion.** -/
theorem helium3_fermion : (-1 : ℤ) ^ (11 * 11) = -1 := by norm_num

end ToE.CompositeExchange
