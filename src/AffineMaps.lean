import RobustCriterion
import RobustCover

/-!
# Robust affine maps on ℕ (G11)

G11, in the scope the owner set on 17 December 2026 (finitely generated monoids on a countable
state space). For translations (`NatTranslations`) and multiplications (`NatMultiplications`) of
ℕ a family is robust exactly when every reached map is an iterate of one member (covered). This
module looks at affine maps `z ↦ a * z + b` with `a ≥ 1`, which include both.

* `iterate_succ`, `run_affine`, `step_link`, `chain_up`, `robust_of_succ`: an affine family with
  every slope at least 1 that contains the successor is robust. The successor's links join `u`
  to `u + (y - x)` for every `u` from `x` on. A reached map with slope `A` sends `x` to some
  `g x ≥ x` and `y` to `g x + A * (y - x)`.
* `double_succ_robust`, `double_succ_not_covered`: so doubling and the successor are robust but
  not covered. For affine maps robust is weaker than covered, unlike translations and
  multiplications.
* `binary_not_robust`: doubling and doubling-plus-one (the binary digit maps) are not robust. The
  links from 0 and 1 stay inside the powers of 2 and the numbers one below them, which contain 2
  but not 6. The word "double plus one, then double" sends 0 to 2 and 1 to 6.
* `binary_succ_robust`: adding the successor to the binary digit maps makes them robust (and
  changes what they reach).

Classification for G11, affine maps of ℕ: a sufficient condition for robustness, with examples
both ways; robust and covered come apart. An exact criterion for affine families is open.
-/

namespace ToE.AffineMaps

open ToE.Composition ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion Function

universe u

variable {ι : Type*}

/-- Affine maps of ℕ with slopes `a` and offsets `b`. -/
def affN (a b : ι → ℕ) : ι → ℕ → ℕ := fun i z => a i * z + b i

/-- **Iterating the successor adds.** -/
theorem iterate_succ (n z : ℕ) : (fun z : ℕ => 1 * z + 1)^[n] z = z + n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, ih]; ring

/-- **A word of an affine family with slopes at least 1 is affine with slope at least 1.** -/
theorem run_affine {a b : ι → ℕ} (ha : ∀ i, 1 ≤ a i) (w : List ι) :
    ∃ A B : ℕ, 1 ≤ A ∧ ∀ z, run (affN a b) w z = A * z + B := by
  induction w with
  | nil => exact ⟨1, 0, le_rfl, fun z => by simp [run]⟩
  | cons i w ih =>
    obtain ⟨A, B, hA, h⟩ := ih
    refine ⟨A * a i, A * b i + B, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
      (Nat.one_le_iff_ne_zero.1 hA) (Nat.one_le_iff_ne_zero.1 (ha i))), fun z => ?_⟩
    rw [run_cons, h]
    simp only [affN]
    ring

/-- **The successor links `x + n` with `y + n`.** -/
theorem step_link {a b : ι → ℕ} {i₀ : ι} (h₀ : a i₀ = 1 ∧ b i₀ = 1) (x y n : ℕ) :
    Relation.EqvGen (Link (affN a b) x y) (x + n) (y + n) := by
  refine Relation.EqvGen.rel _ _ ⟨i₀, n, ?_, ?_⟩ <;>
  · show _ = (fun z => a i₀ * z + b i₀)^[n] _
    rw [h₀.1, h₀.2, iterate_succ]

/-- **From `x` on, the successor's links join `u` to `u + k * (y - x)`.** -/
theorem chain_up {a b : ι → ℕ} {i₀ : ι} (h₀ : a i₀ = 1 ∧ b i₀ = 1) {x y : ℕ} (hxy : x ≤ y)
    (k : ℕ) {u : ℕ} (hu : x ≤ u) :
    Relation.EqvGen (Link (affN a b) x y) u (u + k * (y - x)) := by
  induction k with
  | zero => simpa using Relation.EqvGen.refl u
  | succ k ih =>
    refine ih.trans _ _ _ ?_
    have h := step_link h₀ x y (u + k * (y - x) - x)
    have e1 : x + (u + k * (y - x) - x) = u + k * (y - x) := by
      have : x ≤ u + k * (y - x) := le_trans hu (Nat.le_add_right _ _)
      omega
    have e2 : y + (u + k * (y - x) - x) = u + (k + 1) * (y - x) := by
      have : x ≤ u + k * (y - x) := le_trans hu (Nat.le_add_right _ _)
      rw [add_mul, one_mul]
      omega
    rwa [e1, e2] at h

/-- **An affine family with slopes at least 1 that contains the successor is robust.** -/
theorem robust_of_succ {a b : ι → ℕ} (ha : ∀ i, 1 ≤ a i) {i₀ : ι} (h₀ : a i₀ = 1 ∧ b i₀ = 1) :
    Robust.{u} (affN a b) := by
  rw [robust_iff_connected]
  intro x y w
  obtain ⟨A, B, hA, h⟩ := run_affine (b := b) ha w
  rw [h, h]
  rcases le_total x y with hxy | hxy
  · have hc := chain_up h₀ hxy A (u := A * x + B) (by nlinarith)
    have e : A * x + B + A * (y - x) = A * y + B := by
      rw [Nat.mul_sub, ← Nat.add_sub_assoc (Nat.mul_le_mul_left A hxy)]
      omega
    rwa [e] at hc
  · -- the links of `(x, y)` are those of `(y, x)` reversed
    have hrev : ∀ c d, Relation.EqvGen (Link (affN a b) y x) c d →
        Relation.EqvGen (Link (affN a b) x y) c d := by
      intro c d hcd
      induction hcd with
      | rel c d hl =>
        obtain ⟨i, n, rfl, rfl⟩ := hl
        exact (Relation.EqvGen.rel _ _ ⟨i, n, rfl, rfl⟩).symm
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
    have hc := chain_up h₀ hxy A (u := A * y + B) (by nlinarith)
    have e : A * y + B + A * (x - y) = A * x + B := by
      rw [Nat.mul_sub, ← Nat.add_sub_assoc (Nat.mul_le_mul_left A hxy)]
      omega
    rw [e] at hc
    exact (hrev _ _ hc).symm

/-! ## Doubling and the successor: robust but not covered -/

/-- Doubling and the successor. -/
def doubleSucc : Fin 2 → ℕ → ℕ := affN ![2, 1] ![0, 1]

theorem double_succ_robust : Robust.{u} doubleSucc :=
  robust_of_succ (i₀ := 1) (fun i => by fin_cases i <;> simp) (by simp)

theorem double_succ_not_covered : ¬ Covered doubleSucc := by
  intro h
  obtain ⟨i, n, hn⟩ := h [0, 1]
  have h0 := congrFun hn 0
  have h1 := congrFun hn 1
  have r0 : run doubleSucc [0, 1] 0 = 1 := by simp [run, doubleSucc, affN]
  have r1 : run doubleSucc [0, 1] 1 = 3 := by simp [run, doubleSucc, affN]
  rw [r0] at h0
  rw [r1] at h1
  have e1 : doubleSucc 1 = fun z => 1 * z + 1 := by funext z; simp [doubleSucc, affN]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · have : (doubleSucc 0)^[n] 0 = 0 := Function.iterate_fixed (by simp [doubleSucc, affN]) n
    rw [this] at h0
    exact absurd h0 (by norm_num)
  · rw [e1, iterate_succ] at h0 h1
    omega

/-! ## The binary digit maps are not robust -/

/-- Doubling and doubling plus one. -/
def binary : Fin 2 → ℕ → ℕ := affN ![2, 2] ![0, 1]

theorem iterate_double (n z : ℕ) : (binary 0)^[n] z = 2 ^ n * z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, ih]
    simp [binary, affN, pow_succ]
    ring

theorem iterate_double_one (n z : ℕ) : (binary 1)^[n] z + 1 = 2 ^ n * (z + 1) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, ih]
    simp [binary, affN, pow_succ]
    ring

/-- The powers of 2 and the numbers one below them. -/
def C (z : ℕ) : Prop := ∃ n : ℕ, z = 2 ^ n ∨ z + 1 = 2 ^ n

theorem C_of_link {c d : ℕ} (h : Link binary 0 1 c d) : C c ∧ C d := by
  obtain ⟨i, n, rfl, rfl⟩ := h
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · exact ⟨⟨0, Or.inr (by simp [iterate_double])⟩, ⟨n, Or.inl (by simp [iterate_double])⟩⟩
  · refine ⟨⟨n, Or.inr ?_⟩, ⟨n + 1, Or.inr ?_⟩⟩
    · simpa using iterate_double_one n 0
    · rw [iterate_double_one]; ring

theorem C_iff_of_eqv {c d : ℕ} (h : Relation.EqvGen (Link binary 0 1) c d) : C c ↔ C d := by
  induction h with
  | rel c d hl => exact ⟨fun _ => (C_of_link hl).2, fun _ => (C_of_link hl).1⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem not_C_six : ¬ C 6 := by
  rintro ⟨n, h | h⟩ <;>
  · rcases n with _ | _ | _ | _ | n
    all_goals simp [pow_succ] at h
    all_goals omega

/-- **The binary digit maps are not robust.** -/
theorem binary_not_robust : ¬ Robust.{u} binary := by
  intro hR
  have h := connected_of_robust hR 0 1 [1, 0]
  have e0 : run binary [1, 0] 0 = 2 := by simp [run, binary, affN]
  have e1 : run binary [1, 0] 1 = 6 := by simp [run, binary, affN]
  rw [e0, e1] at h
  exact not_C_six ((C_iff_of_eqv h).1 ⟨1, Or.inl rfl⟩)

/-- **Adding the successor makes the binary digit maps robust.** -/
theorem binary_succ_robust : Robust.{u} (affN ![2, 2, 1] ![0, 1, 1]) :=
  robust_of_succ (i₀ := 2) (fun i => by fin_cases i <;> simp) (by simp)

end ToE.AffineMaps
