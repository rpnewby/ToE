import Mathlib
import ReflectionSign

/-!
# Spin(4), OS positivity and the exchange sign (G09, premise P5)

P5 asks why the physical cross-mode sign is −1 (`CrossModeSign` shows the mode algebra alone does
not fix it, and `PairExchange` does not either). This file tries the route through spin and
reflection positivity and records exactly what each ingredient forces.

## 1. The Clifford carrier has negative-energy states

A one-particle generator built as a square root of the metric is `h = Σ c_i Γ_i` with
`{Γ_i, Γ_j} = 2 δ_ij`.
* `clifford_sq`: `h² = (Σ c_i²) · 1` (Dirac's factorisation; P17's A4 frame is of this kind).
* `anticomm_gen`: a further generator anticommuting with every `Γ_i` anticommutes with `h`.
  On ℂ⁴ the P17 gammas give five mutually anticommuting Hermitian generators, so a Dirac
  generator built from four of them always has such a fifth.
* `mixed_of_anticomm`: a nonzero symmetric `h` with an inner-product-preserving `U` such that
  `h U = −U h` has states of positive and of negative `⟪x, h x⟫`: negative-energy states exist.
  Read as a transfer, it admits no reflection sign (`no_reflection_sign`, via
  `ReflectionSign.no_sign_of_mixed`).

## 2. Positivity excludes unbounded (CCR) occupation of a negative-energy mode

OS positivity with a vacuum gives a positive-definite state space and a transfer `T` that is a
positive operator with vacuum value 1 (`ReflectionSign.vacuum_fixes_sign`), so `T = e^{−H}` with
`H` bounded below. (The exponential is not formalised here.)
* `ccr_number`, `ccr_norm`: with `[a, a†] = 1` and a vacuum `a Ω = 0`, the states `vₙ = (a†)ⁿ Ω`
  have `⟪vₙ, a† a vₙ⟫ = n ‖vₙ‖²` and `‖vₙ‖ ≠ 0`.
* `ccr_unbounded`: so a mode of energy `−ε < 0` has energy `⟪x, −ε a† a x⟫ / ‖x‖²` unbounded below.
* `hole_no_vacuum`: the other reading, `b = a†`, has `[b, b†] = −1`, and a vacuum `b Ω = 0` with
  `Ω ≠ 0` then has `‖b† Ω‖² = −‖Ω‖²`: impossible in a positive-definite space.
* `car_bounded`: with `{a, a†} = 1`, `0 ≤ ⟪x, a† a x⟫ ≤ ‖x‖²`, so the same mode is bounded.
So a Clifford (spin-½) carrier with positivity forces bounded occupation: exclusion. This agrees
with `NativeLaws.exclusion`, now with a reason tied to spin. For a carrier with no Clifford
square root (the one-particle energy `√(p² + m²) ≥ 0` of spin 0) nothing here excludes CCR.

## 3. Positivity does not fix the cross-mode sign; the free lift does

On two-state modes, commuting (hard-core, `c = +1`) and anticommuting (`c = −1`) modes both give
a Hermitian `H` and hence a positive transfer with vacuum value 1: OS positivity is silent
between them (checked numerically, not formalised). What separates them is the second-quantised
lift `dΓ(h) = Σ h_pq a_p† a_q` (`BilinearLift.dGamma`): composing one-particle generators must
compose their lifts, `[dΓ(h), dΓ(g)] = dΓ([h, g])`. On the matrix units `E₁₂`, `E₂₃` that is
`[a₁† a₂, a₂† a₃] = a₁† a₃`.
* `lift_comm`: in any ring, for two-state mode 2 (`a₂ a₂† + a₂† a₂ = 1`) and a central cross-mode
  sign `c` with `c² = 1`, `[a₁† a₂, a₂† a₃] = a₁† a₃ − (1 + c) a₁† n₂ a₃`, `n₂ = a₂† a₂`.
* `lift_iff`: the lift respects this commutator iff `(1 + c) a₁† n₂ a₃ = 0`.
* `lift_forces_minus_one`: with `2` invertible, `c = 1` or `c = −1`, and `a₁† n₂ a₃ ≠ 0` (three
  modes that can be occupied independently), the lift respects it only if `c = −1`.

Classification for P5: conditional derivation. Given two-state modes (exclusion, from
`NativeLaws` or from part 2) and a cross-mode sign `±1` (`ExchangeSign`), composition of the
one-particle dynamics through `dΓ` forces `c = −1`. Spin and positivity give the exclusion half
(part 2) but not the sign (part 3); the sign comes from the lift. Remaining premises: that the
many-mode dynamics is the lift `dΓ` of one-particle generators that compose; that the P17
transfer's one-particle generator is the Clifford `h`; the OS reconstruction `T = e^{−H}`. Not
shown: that `c = −1` gives `[dΓ(h), dΓ(g)] = dΓ([h, g])` for all `h, g` (standard, checked
numerically); integer spin forcing commuting fields (that needs locality); infinitely many modes.
-/

namespace ToE.SpinStatistics

open Finset
open scoped RealInnerProductSpace

section Clifford

variable {A : Type*} [Ring A] [Algebra ℝ A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The one-particle generator `Σ c_i Γ_i`. -/
def gen (Γ : ι → A) (c : ι → ℝ) : A := ∑ i, c i • Γ i

omit [DecidableEq ι] in
theorem gen_mul_self (Γ : ι → A) (c : ι → ℝ) :
    gen Γ c * gen Γ c = ∑ i, ∑ j, (c i * c j) • (Γ i * Γ j) := by
  rw [gen, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]

/-- **Dirac's factorisation**: `{Γ_i, Γ_j} = 2 δ_ij` gives `(Σ c_i Γ_i)² = (Σ c_i²) · 1`. -/
theorem clifford_sq (Γ : ι → A) (c : ι → ℝ)
    (hΓ : ∀ i j, Γ i * Γ j + Γ j * Γ i = if i = j then (2 : ℝ) • (1 : A) else 0) :
    gen Γ c * gen Γ c = (∑ i, c i ^ 2) • (1 : A) := by
  have h1 := gen_mul_self Γ c
  have h2 : gen Γ c * gen Γ c = ∑ i, ∑ j, (c i * c j) • (Γ j * Γ i) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have h3 : (2 : ℝ) • (gen Γ c * gen Γ c) = (2 : ℝ) • ((∑ i, c i ^ 2) • (1 : A)) := by
    calc (2 : ℝ) • (gen Γ c * gen Γ c) = gen Γ c * gen Γ c + gen Γ c * gen Γ c := two_smul ℝ _
      _ = ∑ i, ∑ j, (c i * c j) • (Γ i * Γ j + Γ j * Γ i) := by
          nth_rewrite 1 [h1]
          nth_rewrite 1 [h2]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]; simp only [smul_add]
      _ = ∑ i, ∑ j, (c i * c j) • (if i = j then (2 : ℝ) • (1 : A) else 0) := by simp only [hΓ]
      _ = ∑ i, (c i * c i) • ((2 : ℝ) • (1 : A)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [smul_ite, Finset.sum_ite_eq]
      _ = (2 : ℝ) • ((∑ i, c i ^ 2) • (1 : A)) := by
          rw [smul_smul, Finset.mul_sum, Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]; congr 1; ring
  exact smul_right_injective A (two_ne_zero : (2 : ℝ) ≠ 0) h3

omit [DecidableEq ι] in
/-- A generator anticommuting with every `Γ_i` anticommutes with `Σ c_i Γ_i`. -/
theorem anticomm_gen (Γ : ι → A) (c : ι → ℝ) (G : A) (hG : ∀ i, G * Γ i = -(Γ i * G)) :
    G * gen Γ c = -(gen Γ c * G) := by
  simp only [gen, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hG, smul_neg,
    Finset.sum_neg_distrib]

end Clifford

section Energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Negative-energy states exist**: a nonzero symmetric `h` anticommuting with an
inner-product-preserving `U` has states of both signs of `⟪x, h x⟫`. -/
theorem mixed_of_anticomm {T U : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (h0 : T ≠ 0)
    (hU : ∀ x y, ⟪U x, U y⟫ = ⟪x, y⟫) (hanti : ∀ x, T (U x) = -U (T x)) :
    ∃ x y : E, 0 < ⟪x, T x⟫ ∧ ⟪y, T y⟫ < 0 := by
  obtain ⟨x, hx⟩ := ToE.ReflectionSign.exists_quad_ne_zero hT h0
  have key : ⟪U x, T (U x)⟫ = -⟪x, T x⟫ := by rw [hanti, inner_neg_right, hU]
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨U x, x, by rw [key]; linarith, h⟩
  · exact ⟨x, U x, h, by rw [key]; linarith⟩

/-- Read as a transfer, such an `h` admits no reflection sign. -/
theorem no_reflection_sign {T U : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (h0 : T ≠ 0)
    (hU : ∀ x y, ⟪U x, U y⟫ = ⟪x, y⟫) (hanti : ∀ x, T (U x) = -U (T x)) {η : ℝ} (hη : η ≠ 0) :
    ¬ ToE.ReflectionSign.SignRP T η := by
  obtain ⟨x, y, hx, hy⟩ := mixed_of_anticomm hT h0 hU hanti
  exact ToE.ReflectionSign.no_sign_of_mixed T hx hy hη

variable (a ad : E →ₗ[ℝ] E)

/-- CCR ladder: `a (a†)ⁿ⁺¹ Ω = (n + 1) (a†)ⁿ Ω`. -/
theorem ccr_lower (hccr : ∀ x, a (ad x) - ad (a x) = x) {Ω : E} (hvac : a Ω = 0) (n : ℕ) :
    a ((ad ^ (n + 1)) Ω) = ((n : ℝ) + 1) • (ad ^ n) Ω := by
  induction n with
  | zero =>
    have := hccr Ω
    simp only [hvac, map_zero, sub_zero] at this
    simp [this]
  | succ n ih =>
    have h := hccr ((ad ^ (n + 1)) Ω)
    rw [pow_succ' ad (n + 1), Module.End.mul_apply, sub_eq_iff_eq_add.1 h, ih, map_smul,
      ← Module.End.mul_apply, ← pow_succ']
    push_cast
    simp only [add_smul, one_smul]
    abel

/-- CCR norms: `‖(a†)ⁿ⁺¹ Ω‖² = (n + 1) ‖(a†)ⁿ Ω‖²`. -/
theorem ccr_norm_succ (hadj : ∀ x y, ⟪a x, y⟫ = ⟪x, ad y⟫)
    (hccr : ∀ x, a (ad x) - ad (a x) = x) {Ω : E} (hvac : a Ω = 0) (n : ℕ) :
    ‖(ad ^ (n + 1)) Ω‖ ^ 2 = ((n : ℝ) + 1) * ‖(ad ^ n) Ω‖ ^ 2 := by
  have e : (ad ^ (n + 1)) Ω = ad ((ad ^ n) Ω) := by rw [pow_succ', Module.End.mul_apply]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  calc ⟪(ad ^ (n + 1)) Ω, (ad ^ (n + 1)) Ω⟫ = ⟪a ((ad ^ (n + 1)) Ω), (ad ^ n) Ω⟫ := by
        rw [hadj, ← e]
    _ = ((n : ℝ) + 1) * ⟪(ad ^ n) Ω, (ad ^ n) Ω⟫ := by
        rw [ccr_lower a ad hccr hvac n, real_inner_smul_left]

theorem ccr_norm_pos (hadj : ∀ x y, ⟪a x, y⟫ = ⟪x, ad y⟫)
    (hccr : ∀ x, a (ad x) - ad (a x) = x) {Ω : E} (hΩ : Ω ≠ 0) (hvac : a Ω = 0) (n : ℕ) :
    0 < ‖(ad ^ n) Ω‖ ^ 2 := by
  induction n with
  | zero => rw [pow_zero, Module.End.one_apply]; exact pow_pos (norm_pos_iff.2 hΩ) 2
  | succ n ih =>
    rw [ccr_norm_succ a ad hadj hccr hvac n]
    positivity

/-- **The number operator on `(a†)ⁿ Ω` is `n`.** -/
theorem ccr_number (hadj : ∀ x y, ⟪a x, y⟫ = ⟪x, ad y⟫)
    (hccr : ∀ x, a (ad x) - ad (a x) = x) {Ω : E} (hvac : a Ω = 0) (n : ℕ) :
    ⟪(ad ^ n) Ω, ad (a ((ad ^ n) Ω))⟫ = (n : ℝ) * ‖(ad ^ n) Ω‖ ^ 2 := by
  rw [← hadj, ← real_inner_self_eq_norm_sq]
  cases n with
  | zero => simp [hvac]
  | succ n =>
    rw [ccr_lower a ad hccr hvac n, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ccr_norm_succ a ad hadj hccr hvac n]
    push_cast
    ring

/-- **A negative-energy CCR mode is unbounded below**: for `ε > 0` and any bound `B` there is a
nonzero state with `⟪x, −ε a† a x⟫ < B ‖x‖²`. -/
theorem ccr_unbounded (hadj : ∀ x y, ⟪a x, y⟫ = ⟪x, ad y⟫)
    (hccr : ∀ x, a (ad x) - ad (a x) = x) {Ω : E} (hΩ : Ω ≠ 0) (hvac : a Ω = 0)
    {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ x : E, x ≠ 0 ∧ ⟪x, (-ε) • ad (a x)⟫ < B * ‖x‖ ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-B / ε)
  have hpos := ccr_norm_pos a ad hadj hccr hΩ hvac n
  refine ⟨(ad ^ n) Ω, fun h => by simp [h] at hpos, ?_⟩
  rw [real_inner_smul_right, ccr_number a ad hadj hccr hvac n]
  have : -ε * n < B := by
    have := (div_lt_iff₀ hε).1 hn
    linarith
  nlinarith

/-- **The hole reading has no positive-norm vacuum**: `[b, b†] = −1` and `b Ω = 0` give
`‖b† Ω‖² = −‖Ω‖²`. -/
theorem hole_no_vacuum (b bd : E →ₗ[ℝ] E) (hadj : ∀ x y, ⟪b x, y⟫ = ⟪x, bd y⟫)
    (hrev : ∀ x, b (bd x) - bd (b x) = -x) {Ω : E} (hΩ : Ω ≠ 0) (hvac : b Ω = 0) : False := by
  have h1 : b (bd Ω) = -Ω := by
    have := hrev Ω
    rwa [hvac, map_zero, sub_zero] at this
  have h2 : ‖bd Ω‖ ^ 2 = -‖Ω‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hadj, h1, inner_neg_left]
  have h3 : 0 < ‖Ω‖ ^ 2 := pow_pos (norm_pos_iff.2 hΩ) 2
  nlinarith [sq_nonneg ‖bd Ω‖]

/-- **CAR keeps the mode bounded**: `0 ≤ ⟪x, a† a x⟫ ≤ ‖x‖²`. -/
theorem car_bounded (hadj : ∀ x y, ⟪a x, y⟫ = ⟪x, ad y⟫)
    (hcar : ∀ x, a (ad x) + ad (a x) = x) (x : E) :
    0 ≤ ⟪x, ad (a x)⟫ ∧ ⟪x, ad (a x)⟫ ≤ ‖x‖ ^ 2 := by
  have e1 : ⟪x, ad (a x)⟫ = ‖a x‖ ^ 2 := by rw [← hadj, real_inner_self_eq_norm_sq]
  have e2 : ⟪x, a (ad x)⟫ = ‖ad x‖ ^ 2 := by
    rw [real_inner_comm, hadj, real_inner_self_eq_norm_sq]
  have e3 : ‖x‖ ^ 2 = ⟪x, a (ad x)⟫ + ⟪x, ad (a x)⟫ := by
    rw [← inner_add_right, hcar, real_inner_self_eq_norm_sq]
  refine ⟨by rw [e1]; positivity, ?_⟩
  rw [e3, e2]
  nlinarith [sq_nonneg ‖ad x‖]

end Energy

section Lift

variable {A : Type*} [Ring A]

/-- **The lift on three modes**: `[a₁† a₂, a₂† a₃] = a₁† a₃ − (1 + c) a₁† n₂ a₃`. -/
theorem lift_comm (c : A) (hc : ∀ x, c * x = x * c) (hc2 : c * c = 1) (a1d a2 a2d a3 : A)
    (h31 : a3 * a1d = c * (a1d * a3)) (h21 : a2d * a1d = c * (a1d * a2d))
    (h32 : a3 * a2 = c * (a2 * a3)) (hcar : a2 * a2d + a2d * a2 = 1) :
    a1d * a2 * (a2d * a3) - a2d * a3 * (a1d * a2) =
      a1d * a3 - (1 + c) * (a1d * (a2d * a2) * a3) := by
  have e1 : a1d * a2 * (a2d * a3) = a1d * a3 - a1d * (a2d * a2) * a3 := by
    have : a2 * a2d = 1 - a2d * a2 := eq_sub_of_add_eq hcar
    calc a1d * a2 * (a2d * a3) = a1d * (a2 * a2d) * a3 := by simp only [mul_assoc]
      _ = a1d * a3 - a1d * (a2d * a2) * a3 := by rw [this]; noncomm_ring
  have hmove : ∀ X Y : A, c * X * (c * Y) = c * (c * (X * Y)) := fun X Y => by
    rw [mul_assoc, ← mul_assoc X c Y, ← hc X, mul_assoc]
  have e2 : a2d * a3 * (a1d * a2) = c * (a1d * (a2d * a2) * a3) := by
    calc a2d * a3 * (a1d * a2) = a2d * (a3 * a1d) * a2 := by simp only [mul_assoc]
      _ = a2d * (c * (a1d * a3)) * a2 := by rw [h31]
      _ = c * (a2d * a1d * (a3 * a2)) := by
          rw [← mul_assoc a2d c, ← hc a2d]; simp only [mul_assoc]
      _ = c * (c * (a1d * a2d) * (c * (a2 * a3))) := by rw [h21, h32]
      _ = c * (c * (c * (a1d * a2d * (a2 * a3)))) := by rw [hmove]
      _ = (c * c) * (c * (a1d * (a2d * a2) * a3)) := by simp only [mul_assoc]
      _ = c * (a1d * (a2d * a2) * a3) := by rw [hc2, one_mul]
  rw [e1, e2]
  noncomm_ring

/-- The lift respects the commutator on these modes iff `(1 + c) a₁† n₂ a₃ = 0`. -/
theorem lift_iff (c : A) (hc : ∀ x, c * x = x * c) (hc2 : c * c = 1) (a1d a2 a2d a3 : A)
    (h31 : a3 * a1d = c * (a1d * a3)) (h21 : a2d * a1d = c * (a1d * a2d))
    (h32 : a3 * a2 = c * (a2 * a3)) (hcar : a2 * a2d + a2d * a2 = 1) :
    a1d * a2 * (a2d * a3) - a2d * a3 * (a1d * a2) = a1d * a3 ↔
      (1 + c) * (a1d * (a2d * a2) * a3) = 0 := by
  rw [lift_comm c hc hc2 a1d a2 a2d a3 h31 h21 h32 hcar, sub_eq_self]

/-- **Composition of the lift forces the cross-mode sign `−1`.** -/
theorem lift_forces_minus_one (c : A) (hpm : c = 1 ∨ c = -1) (h2 : IsUnit (2 : A))
    (a1d a2 a2d a3 : A)
    (h31 : a3 * a1d = c * (a1d * a3)) (h21 : a2d * a1d = c * (a1d * a2d))
    (h32 : a3 * a2 = c * (a2 * a3)) (hcar : a2 * a2d + a2d * a2 = 1)
    (hne : a1d * (a2d * a2) * a3 ≠ 0)
    (hlift : a1d * a2 * (a2d * a3) - a2d * a3 * (a1d * a2) = a1d * a3) : c = -1 := by
  have hc : ∀ x, c * x = x * c := by rcases hpm with rfl | rfl <;> simp
  have hc2 : c * c = 1 := by rcases hpm with rfl | rfl <;> simp
  have h0 := (lift_iff c hc hc2 a1d a2 a2d a3 h31 h21 h32 hcar).1 hlift
  rcases hpm with rfl | rfl
  · exfalso
    apply hne
    have : (2 : A) * (a1d * (a2d * a2) * a3) = 0 := by rw [← h0]; norm_num
    exact (h2.mul_right_eq_zero).1 this
  · rfl

end Lift

end ToE.SpinStatistics
