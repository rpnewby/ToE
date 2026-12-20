import HiggsGroupLift

/-!
# Adjoint stability of a span under the matrix exponential (P17-2)

`A2GrassmannBinding.native_dir_normalises` reduces the Step 8 tensor law for the native gauge
coordinates to one condition on the twelve native generators `X a`: an admitted move `ρ` must
satisfy `ρ X a ρᴴ = ∑ b, O a b • X b` with real `O` (the 9 December gap (i)). Mathlib has no
`exp`-`ad` lemma; this file supplies the one needed.

**Results.**
* `adjoint_stable`: if `A X a - X a A = ∑ b, D b a • X b` for every `a` (the span of the `X a` is
  stable under `ad A` with matrix `D`), then `exp A * X a * exp (-A) = ∑ b, (exp D) b a • X b`.
* `exp_real_entries`, `adjoint_stable_real`: if moreover `D` is real (`D = D'.map ofReal`), every
  entry of `exp D` is real (from `exp_conjTranspose` and `exp_transpose`), so the coefficients are
  real.
* `span_adjoint_stable`: with real structure constants, `exp A` for every `A` in the real span
  keeps the span stable with real coefficients.

Method: stack the `X a` into one `m × (k × m)` matrix `𝕏`; then `A 𝕏 = 𝕏 (D ⊗ 1 + 1 ⊗ A)`, and
`HiggsGroupLift.exp_intertwine` gives `exp A 𝕏 = 𝕏 exp (D ⊗ 1 + 1 ⊗ A)`. The two Kronecker terms
commute, and `exp (D ⊗ 1) = exp D ⊗ 1`, `exp (1 ⊗ A) = 1 ⊗ exp A` follow column by column from
`exp_intertwine` with column embeddings. `exp A * exp (-A) = 1` finishes. Classification: exact
(general matrix algebra).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix

namespace ToE.AdjointStability

open ToE.HiggsGroupLift

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- The generators stacked side by side. -/
def stack (X : k → Matrix m m ℂ) : Matrix m (k × m) ℂ := fun i p => X p.1 i p.2

/-- `E ⊗ 1` on `k × m`. -/
def kronL (E : Matrix k k ℂ) : Matrix (k × m) (k × m) ℂ :=
  fun p q => if p.2 = q.2 then E p.1 q.1 else 0

/-- `1 ⊗ A` on `k × m`. -/
def kronR (A : Matrix m m ℂ) : Matrix (k × m) (k × m) ℂ :=
  fun p q => if p.1 = q.1 then A p.2 q.2 else 0

theorem stack_inj {X Y : k → Matrix m m ℂ} (h : stack X = stack Y) : X = Y := by
  funext a; ext i j; exact congrFun (congrFun h i) (a, j)

theorem stack_add (X Y : k → Matrix m m ℂ) : stack (X + Y) = stack X + stack Y := by
  ext i p; rfl

theorem mul_stack (A : Matrix m m ℂ) (X : k → Matrix m m ℂ) :
    A * stack X = stack (fun a => A * X a) := by
  ext i p; simp [stack, Matrix.mul_apply]

theorem stack_kronL (X : k → Matrix m m ℂ) (E : Matrix k k ℂ) :
    stack X * kronL (m := m) E = stack (fun a => ∑ b, E b a • X b) := by
  ext i ⟨a, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [stack, kronL, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_ite_eq']
  simp [mul_comm]

theorem stack_kronR (X : k → Matrix m m ℂ) (A : Matrix m m ℂ) :
    stack X * kronR (k := k) A = stack (fun a => X a * A) := by
  ext i ⟨a, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [stack, kronR, Matrix.mul_apply]
  · intro b _ hb; simp [kronR, hb]
  · simp

theorem kron_commute (E : Matrix k k ℂ) (A : Matrix m m ℂ) :
    Commute (kronL (m := m) E) (kronR (k := k) A) := by
  show kronL E * kronR A = kronR A * kronL E
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single b, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp only [kronL, kronR]
      split_ifs <;> simp_all [mul_comm]
    · intro l _ hl; simp [kronL, kronR, hl, Ne.symm hl]
    · simp
    · intro l _ hl; simp [kronL, kronR, hl, Ne.symm hl]
    · simp
  · intro c _ hc; refine Finset.sum_eq_zero fun l _ => ?_; simp [kronL, kronR, hc, Ne.symm hc]
  · simp
  · intro c _ hc; refine Finset.sum_eq_zero fun l _ => ?_; simp [kronL, kronR, hc, Ne.symm hc]
  · simp

/-- Column embedding for `kronL`. -/
def colL (j : m) : Matrix (k × m) k ℂ := fun p b => if p.2 = j ∧ p.1 = b then 1 else 0

/-- Column embedding for `kronR`. -/
def colR (a : k) : Matrix (k × m) m ℂ := fun p j => if p.1 = a ∧ p.2 = j then 1 else 0

theorem mul_colL (M : Matrix (k × m) (k × m) ℂ) (j : m) (p : k × m) (b : k) :
    (M * colL (k := k) j) p b = M p (b, j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b, j)]
  · simp [colL]
  · rintro ⟨c, l⟩ _ hq
    simp only [colL]
    split_ifs with h
    · exact absurd (by rw [h.1, h.2]) hq
    · simp
  · simp

theorem mul_colR (M : Matrix (k × m) (k × m) ℂ) (a : k) (p : k × m) (j : m) :
    (M * colR (m := m) a) p j = M p (a, j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, j)]
  · simp [colR]
  · rintro ⟨c, l⟩ _ hq
    simp only [colR]
    split_ifs with h
    · exact absurd (by rw [h.1, h.2]) hq
    · simp
  · simp

theorem colL_mul (j : m) (N : Matrix k k ℂ) (p : k × m) (b : k) :
    (colL (k := k) j * N) p b = if p.2 = j then N p.1 b else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : p.2 = j
  · rw [if_pos h, Finset.sum_eq_single p.1]
    · simp [colL, h]
    · intro c _ hc; simp [colL, h, Ne.symm hc]
    · simp
  · simp [colL, h]

theorem colR_mul (a : k) (N : Matrix m m ℂ) (p : k × m) (j : m) :
    (colR (m := m) a * N) p j = if p.1 = a then N p.2 j else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : p.1 = a
  · rw [if_pos h, Finset.sum_eq_single p.2]
    · simp [colR, h]
    · intro c _ hc; simp [colR, h, Ne.symm hc]
    · simp
  · simp [colR, h]

theorem kronL_colL (E : Matrix k k ℂ) (j : m) :
    kronL (m := m) E * colL (k := k) j = colL j * E := by
  ext p b
  rw [mul_colL, kronL]
  exact (colL_mul j E p b).symm

theorem kronR_colR (A : Matrix m m ℂ) (a : k) :
    kronR (k := k) A * colR (m := m) a = colR a * A := by
  ext p j
  rw [mul_colR, kronR]
  exact (colR_mul a A p j).symm

theorem exp_kronL (E : Matrix k k ℂ) :
    NormedSpace.exp (kronL (m := m) E) = kronL (NormedSpace.exp E) := by
  ext p ⟨b, j⟩
  have h := congrFun (congrFun (exp_intertwine _ _ _ (kronL_colL (m := m) E j)) p) b
  rw [mul_colL, colL_mul] at h
  rw [h, kronL]

theorem exp_kronR (A : Matrix m m ℂ) :
    NormedSpace.exp (kronR (k := k) A) = kronR (NormedSpace.exp A) := by
  ext p ⟨a, j⟩
  have h := congrFun (congrFun (exp_intertwine _ _ _ (kronR_colR (k := k) A a)) p) j
  rw [mul_colR, colR_mul] at h
  rw [h, kronR]

/-- **Adjoint stability.** If the span of the `X a` is stable under `ad A` with matrix `D`, it is
stable under conjugation by `exp A`, with matrix `exp D`. -/
theorem adjoint_stable (A : Matrix m m ℂ) (X : k → Matrix m m ℂ) (D : Matrix k k ℂ)
    (hD : ∀ a, A * X a - X a * A = ∑ b, D b a • X b) (a : k) :
    NormedSpace.exp A * X a * NormedSpace.exp (-A) = ∑ b, (NormedSpace.exp D) b a • X b := by
  have h1 : A * stack X = stack X * (kronL (m := m) D + kronR (k := k) A) := by
    rw [Matrix.mul_add, stack_kronL, stack_kronR, ← stack_add, mul_stack]
    congr 1
    funext c
    simp only [Pi.add_apply]
    rw [← hD c]; abel
  have h2 := exp_intertwine _ _ _ h1
  rw [Matrix.exp_add_of_commute _ _ (kron_commute D A), exp_kronL, exp_kronR, ← Matrix.mul_assoc,
    stack_kronL, stack_kronR, mul_stack] at h2
  have h3 := congrFun (stack_inj h2) a
  have hinv : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
    rw [← Matrix.exp_add_of_commute A (-A) (Commute.neg_right (Commute.refl A)), add_neg_cancel,
      NormedSpace.exp_zero]
  rw [h3, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- **Real coefficients.** If `ad A` acts on the span by a real matrix `D'`, then `exp` of its
complexification is real, so conjugation by `exp A` acts on the span with real coefficients. -/
theorem exp_real_entries (D' : Matrix k k ℝ) (a b : k) :
    NormedSpace.exp (D'.map (fun x : ℝ => (x : ℂ))) b a =
      (((NormedSpace.exp (D'.map (fun x : ℝ => (x : ℂ)))) b a).re : ℂ) := by
  set D := D'.map (fun x : ℝ => (x : ℂ))
  have hDH : Dᴴ = Dᵀ := by
    ext i j; simp [D, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hE : (NormedSpace.exp D)ᴴ = (NormedSpace.exp D)ᵀ := by
    rw [← Matrix.exp_conjTranspose, hDH, Matrix.exp_transpose]
  have h := congrFun (congrFun hE a) b
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at h
  exact (Complex.conj_eq_iff_re.mp h).symm

theorem adjoint_stable_real (A : Matrix m m ℂ) (X : k → Matrix m m ℂ) (D' : Matrix k k ℝ)
    (hD : ∀ a, A * X a - X a * A = ∑ b, ((D' b a : ℝ) : ℂ) • X b) (a : k) :
    NormedSpace.exp A * X a * NormedSpace.exp (-A) =
      ∑ b, ((((NormedSpace.exp (D'.map (fun x : ℝ => (x : ℂ)))) b a).re : ℝ) : ℂ) • X b := by
  rw [adjoint_stable A X (D'.map (fun x : ℝ => (x : ℂ))) (fun c => by simpa using hD c) a]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← exp_real_entries]

/-- **Lie-algebra form.** If the `X a` close under brackets with real structure constants,
`X a X b - X b X a = ∑ c, C a b c • X c`, then for every `A = ∑ c, y c • X c` with real `y`,
conjugation by `exp A` keeps the real span of the `X a` stable with real coefficients. The
structure constants of the twelve native generators are kernel-checked in the native
`Step8StructureConstants.bracket_sound` (integer table `Ctab`). -/
theorem span_adjoint_stable (X : k → Matrix m m ℂ) (C : k → k → k → ℝ)
    (hC : ∀ a b, X a * X b - X b * X a = ∑ c, ((C a b c : ℝ) : ℂ) • X c) (y : k → ℝ) (a : k) :
    ∃ O : k → ℝ, NormedSpace.exp (∑ c, ((y c : ℝ) : ℂ) • X c) * X a *
        NormedSpace.exp (-∑ c, ((y c : ℝ) : ℂ) • X c) = ∑ b, ((O b : ℝ) : ℂ) • X b := by
  let D' : Matrix k k ℝ := fun b a => ∑ c, y c * C c a b
  have hD : ∀ a, (∑ c, ((y c : ℝ) : ℂ) • X c) * X a - X a * (∑ c, ((y c : ℝ) : ℂ) • X c) =
      ∑ b, ((D' b a : ℝ) : ℂ) • X b := by
    intro a
    rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hC, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp [D']
  exact ⟨fun b => ((NormedSpace.exp (D'.map (fun x : ℝ => (x : ℂ)))) b a).re,
    adjoint_stable_real _ X D' hD a⟩

end ToE.AdjointStability
