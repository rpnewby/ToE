import Mathlib
import LawSelection

/-!
# Which step is the law, and what it keeps (`n = 4`, σ the three-cycle with one fixed point)

## 1. The full ω step (any `n`)
* `omegaSet σ c λ z`: the repository's full step, the resolvent of κ + τσ + ∂⟪c,·⟫ with κ the
  normal cone of K (`OperatorSpine`, `SpineJoin`, `OmegaExists`); `mem_omegaSet` unfolds it as
  `x + λ(u + τσ x + c) = z`, `u ∈ N_K(x)` (`subdiff_lin`: the subdifferential of a linear forcing is
  `{c}`).
* `omega_mem_K`: every image lies in K, for every λ and forcing: K is a law of the full step at
  every λ, enforced by κ. `mem_omega_of_K`: every point of K is an image.
* `omega_univ_eq_R`: the τ replay `R = (1 + λτσ)⁻¹` is the same resolvent recipe with K replaced
  by the whole space and no forcing. `R_mem_omega`, `omega_eq_R`: with no forcing, whenever the
  replay lands in K it is the (for λ > 0 unique) ω image.
* `R_not_omega`: for every forcing and λ the replay is not a selection of ω (`R 0 = 0 ∉ K`).
  `iterated_is_R`: the map iterated by `LastingDynamics` and `RomegaRecipient.romega_classification`
  is `replay (tau σ) (tau_skew σ) λ = R σ λ`. So the iterated map is the τ replay, not ω.
* `kappa_trivial_iff` (`n = 4`, no forcing, λ > 0): the full step agrees with the replay at every
  state of K iff λ ≥ 1 (`ParityAndReversibility`'s open question, at `n = 4`). `omega_eq_R_on_K`.

## 2. Symmetries of the full step (`n = 4`)
* `comm_imp_K`: a map commuting with the full step keeps K (any `n`, σ, forcing, λ).
* `stab_comm`: a unitary keeping K and fixing the forcing commutes with the full step (every λ).
* `W0 = diag(1,1,-1,-1,1)`, `W0_SU3`: its `U(3)` block is in `SU(3)` and it is in
  `U(1)² × U(3)`. `act_W0_vQ`: it sends the completed registration of `(0 1)(2 3)` to a state with
  weight `-8/9`. `W0_not_comm`: it does not keep K, so it is not a symmetry of the full step for
  any λ (both `|λ| < 1` and `|λ| ≥ 1`) or any forcing, and not a symmetry of the laws.

## 3. `Stab(K)` (proved, `n = 4`)
* `zero_one_of_K`, `exists_vF`: a point of K with burden 4 is a completed registration of a map.
* `uv_cand`, `uv_link`, `w_decomp` (kernel decisions on integer arrays): candidates for the image
  of ten vertices, a linking condition, and the frame vectors `w₂, w₃, w₄` as integer combinations
  of those vertices.
* `vertex_image`, `vertex_same`: a K-keeping unitary moves each of the ten vertices to `A^j` of
  itself, with one common `j`. `stab_cols`: its `ℂ³` block is `ω^j · 1`.
* `stab_form`, `act_form_K`, `stab_iff`, `stab_iff_into`: **`Stab(K) = U(2) × ℤ₃`**: a unitary
  maps K onto (equivalently into) K iff it is block diagonal for `{0,1} ⊔ {2,3,4}` with any block
  on the two constraint lines and `ω^j · 1₃` on `ℂ³`; on K it acts as the relabelling `A^j`, so it
  permutes the vertices.
* `lawSym_iff_form`: **the law group is `U(1)² × ℤ₃`** (`diag(a, b) ⊕ ω^j · 1₃`).
* `comm_iff`: with no forcing, the symmetries of the full step are exactly `Stab(K) = U(2) × ℤ₃`,
  for every λ; `comm_forcing`: with a forcing they lie in `U(2) × ℤ₃` and contain those fixing it.
* `su3_block`: an element of the `U(3)` block is a symmetry of the full step iff it is one of the
  three central scalars `ω^j · 1₃`.

## Verdict on SU(3)
The τ replay (the iterated map) commutes with all of `U(5)` (`LawSelection.act_comm_R`), but keeps
K only for `|λ| ≥ 1`. The full step keeps K at every λ, and its symmetry group is
`Stab(K) = U(2) × ℤ₃` (with a forcing, a subgroup of it). The law group is `U(1)² × ℤ₃`. Within
`U(1)² × U(3)` the `U(3)` factor survives only as its centre `ℤ₃`; `SU(3)` is incompatible with K,
with the full step and with the laws, for every λ (`W0` explicit). Scope: `n = 4`, σ the
three-cycle with one fixed point (a premise not supplied by the six), complex structure
`J = τσ/√3`, unitaries acting by `act` (fixing `ker τσ`).
-/

noncomputable section

namespace ToE.OmegaLaw

open ToE.OperatorSpine ToE.SpineJoin ToE.LawSelection ToE.NativeComplex
open ToE.ParityAndReversibility (replay replay_spec replay_unique)
open scoped InnerProductSpace Matrix

set_option linter.unusedSectionVars false

/-! ## 1. The full ω step -/

section Full

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The full ω step of the repository: the resolvent `J_{λ(κ + τσ + ∂⟪c,·⟫)}` with κ the normal
cone of the closure set K (`SpineJoin`, `OmegaExists.spine_resolvent_exists`). -/
def omegaSet (σ : Equiv.Perm n) (c : E n) (lam : ℝ) (z : E n) : Set (E n) :=
  resolvent (addOp (addOp (normalCone (K n)) (linOp (tau σ))) (subdiff (linForce c))) lam z

/-- The subdifferential of a linear forcing is the single point `c`. -/
theorem subdiff_lin {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (c x g : F) :
    g ∈ subdiff (linForce c) x ↔ g = c := by
  constructor
  · intro h
    have := h (x + (g - c))
    simp only [linForce, inner_add_right, add_sub_cancel_left] at this
    have h2 : ⟪g - c, g - c⟫_ℝ ≤ 0 := by rw [inner_sub_left]; linarith
    exact sub_eq_zero.1 (real_inner_self_nonpos.1 h2)
  · rintro rfl y
    simp only [linForce, inner_sub_right]; linarith

/-- Unfolded membership in the full step. -/
theorem mem_omegaSet (σ : Equiv.Perm n) (c : E n) (lam : ℝ) (z x : E n) :
    x ∈ omegaSet σ c lam z ↔ ∃ u ∈ normalCone (K n) x, x + lam • (u + tau σ x + c) = z := by
  constructor
  · rintro ⟨_, ⟨_, ⟨u, hu, v, hv, rfl⟩, g, hg, rfl⟩, h⟩
    rw [show v = tau σ x from hv, (subdiff_lin c x g).1 hg] at h
    exact ⟨u, hu, h⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨_, ⟨_, ⟨u, hu, tau σ x, rfl, rfl⟩, c, (subdiff_lin c x c).2 rfl, rfl⟩, h⟩

/-- **(a) The full step always lands in K**: for every λ, forcing and input, every image of ω
lies in K. So K is preserved by the full dynamics at every λ (it is enforced by κ). -/
theorem omega_mem_K (σ : Equiv.Perm n) (c : E n) (lam : ℝ) (z x : E n)
    (hx : x ∈ omegaSet σ c lam z) : x ∈ K n := by
  obtain ⟨u, hu, -⟩ := (mem_omegaSet σ c lam z x).1 hx
  exact hu.1

/-- Every point of K is an image of the full step (for every λ). -/
theorem mem_omega_of_K (σ : Equiv.Perm n) (c : E n) (lam : ℝ) {x : E n} (hx : x ∈ K n) :
    x ∈ omegaSet σ c lam (x + lam • (tau σ x + c)) :=
  (mem_omegaSet σ c lam _ x).2 ⟨0, ⟨hx, fun y _ => by simp⟩, by simp⟩

/-- **(c) The τ replay is the ω recipe with trivial κ and no forcing**: with K replaced by the
whole space and `c = 0`, the resolvent is exactly the replay `R = (1 + λτσ)⁻¹`. -/
theorem omega_univ_eq_R (σ : Equiv.Perm n) (lam : ℝ) (z x : E n) :
    x ∈ resolvent (addOp (addOp (normalCone (Set.univ : Set (E n))) (linOp (tau σ)))
      (subdiff (linForce (0 : E n)))) lam z ↔ x = R σ lam z := by
  have hN : ∀ u, u ∈ normalCone (Set.univ : Set (E n)) x ↔ u = 0 := by
    intro u
    constructor
    · rintro ⟨-, h⟩
      have := h (x + u) trivial
      rw [add_sub_cancel_left] at this
      exact real_inner_self_nonpos.1 this
    · rintro rfl; exact ⟨trivial, fun y _ => by simp⟩
  constructor
  · rintro ⟨_, ⟨_, ⟨u, hu, v, hv, rfl⟩, g, hg, rfl⟩, h⟩
    rw [(hN u).1 hu, show v = tau σ x from hv, (subdiff_lin 0 x g).1 hg] at h
    exact replay_unique _ _ lam z x (by rw [← h]; simp)
  · rintro rfl
    refine ⟨_, ⟨_, ⟨0, (hN 0).2 rfl, tau σ (R σ lam z), rfl, rfl⟩, 0,
      (subdiff_lin 0 _ 0).2 rfl, rfl⟩, ?_⟩
    have hs : R σ lam z + lam • tau σ (R σ lam z) = z := replay_spec (tau σ) (tau_skew σ) lam z
    simpa using hs

/-- With no forcing, whenever the replay lands in K it is the (unique for λ > 0) ω image. -/
theorem R_mem_omega (σ : Equiv.Perm n) (lam : ℝ) (z : E n) (h : R σ lam z ∈ K n) :
    R σ lam z ∈ omegaSet σ 0 lam z :=
  (mem_omegaSet σ 0 lam z _).2 ⟨0, ⟨h, fun y _ => by simp⟩, by
    have hs : R σ lam z + lam • tau σ (R σ lam z) = z := replay_spec (tau σ) (tau_skew σ) lam z
    simpa using hs⟩

theorem omega_mono (σ : Equiv.Perm n) (c : E n) :
    Mono (addOp (addOp (normalCone (K n)) (linOp (tau σ))) (subdiff (linForce c))) :=
  add_monotone (add_monotone (normalCone_monotone _) (tau_monotone σ)) (subdiff_monotone _)

theorem omega_eq_R (σ : Equiv.Perm n) {lam : ℝ} (hl : 0 < lam) (z : E n)
    (h : R σ lam z ∈ K n) {x : E n} (hx : x ∈ omegaSet σ 0 lam z) : x = R σ lam z :=
  resolvent_single_valued (omega_mono σ 0) hl hx (R_mem_omega σ lam z h)

theorem zero_not_K [Nonempty n] : (0 : E n) ∉ K n := by
  rw [K_eq]
  rintro ⟨-, hr, -⟩
  obtain ⟨i⟩ := ‹Nonempty n›
  have := hr i
  simp [rowSum] at this

/-- **(c) The iterated map is not the full step**: for every forcing and every λ the replay
`R` (the map `LastingDynamics` and `RomegaRecipient` iterate) is not a selection of ω, since
`R 0 = 0 ∉ K`. -/
theorem R_not_omega [Nonempty n] (σ : Equiv.Perm n) (c : E n) (lam : ℝ) :
    ¬ ∀ z, R σ lam z ∈ omegaSet σ c lam z := by
  intro h
  have h0 := omega_mem_K σ c lam 0 _ (h 0)
  have : R σ lam 0 = 0 := ToE.LastingDynamics.replay_zero _ _ lam
  rw [this] at h0
  exact zero_not_K h0

/-- **(c) Which map is iterated**: the spine readout of `RomegaRecipient.romega_classification`
and the orbits of `LastingDynamics` iterate `replay (tau σ) (tau_skew σ) λ`, which is `R σ λ`. -/
theorem iterated_is_R (σ : Equiv.Perm n) (lam : ℝ) :
    replay (tau σ) (tau_skew σ) lam = R σ lam := rfl

end Full

/-! ## 2. `n = 4`: when κ acts trivially -/

section KappaN4

/-- **The κ part acts trivially on K iff `λ ≥ 1`** (`n = 4`, σ the three-cycle, no forcing,
`λ > 0`): the full step agrees with the τ replay at every state of K iff `λ ≥ 1`. -/
theorem kappa_trivial_iff {lam : ℝ} (hl : 0 < lam) :
    (∀ z ∈ K (Fin 4), R σ4 lam z ∈ omegaSet σ4 0 lam z) ↔ 1 ≤ lam := by
  have hK := replay_K_iff hl.ne'
  rw [abs_of_pos hl] at hK
  rw [← hK]
  exact ⟨fun h z hz => omega_mem_K σ4 0 lam z _ (h z hz), fun h z hz => R_mem_omega σ4 lam z (h z hz)⟩

/-- For `λ ≥ 1` the full step on K is the τ replay (single-valued). -/
theorem omega_eq_R_on_K {lam : ℝ} (hl : 1 ≤ lam) {z : E (Fin 4)} (hz : z ∈ K (Fin 4))
    {x : E (Fin 4)} (hx : x ∈ omegaSet σ4 0 lam z) : x = R σ4 lam z :=
  omega_eq_R σ4 (by linarith) z
    ((replay_K_iff (by positivity : lam ≠ 0)).2 (by rw [abs_of_pos (by linarith)]; exact hl) z hz) hx

end KappaN4


/-! ## 3. Symmetries of the full step (`n = 4`) -/

section SymN4

variable {W : Matrix (Fin 5) (Fin 5) ℂ}

/-- `U` commutes with a set-valued step `F` (maps images to images). -/
def Comm {X : Type*} (F : X → Set X) (U : X → X) : Prop := ∀ z x, x ∈ F z → U x ∈ F (U z)

/-- **A symmetry of the full step must keep K** (every `n`, σ, forcing and λ). -/
theorem comm_imp_K {n : Type} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) (c : E n)
    (lam : ℝ) {U : E n → E n} (h : Comm (omegaSet σ c lam) U) : ∀ x ∈ K n, U x ∈ K n :=
  fun x hx => omega_mem_K σ c lam _ _ (h _ x (mem_omega_of_K σ c lam hx))

theorem act_inner (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) (x y : E (Fin 4)) :
    ⟪act J4 e4 W x, act J4 e4 W y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (⟨act J4 e4 W, act_norm frame4 hW⟩ : E (Fin 4) →ₗᵢ[ℝ] E (Fin 4)).inner_map_map x y

theorem act_tau (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) (y : E (Fin 4)) :
    act J4 e4 W (tau σ4 y) = tau σ4 (act J4 e4 W y) := by
  have hc := ((n4_U5 (act J4 e4 W)).2 ⟨W, hW, rfl⟩).2.1
  have := congrArg (fun F => F y) hc
  simpa [Module.End.mul_apply, Tσ] using this

/-- **Stab(K) ∩ Fix(c) commutes with the full step** (every λ). -/
theorem stab_comm (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ)
    (hK : act J4 e4 W '' K (Fin 4) = K (Fin 4)) {c : E (Fin 4)} (hc : act J4 e4 W c = c)
    (lam : ℝ) : Comm (omegaSet σ4 c lam) (act J4 e4 W) := by
  intro z x hx
  obtain ⟨u, ⟨hxK, hu⟩, h⟩ := (mem_omegaSet σ4 c lam z x).1 hx
  refine (mem_omegaSet σ4 c lam _ _).2 ⟨act J4 e4 W u, ⟨hK ▸ ⟨x, hxK, rfl⟩, ?_⟩, ?_⟩
  · intro y' hy'
    rw [← hK] at hy'
    obtain ⟨y, hy, rfl⟩ := hy'
    rw [← map_sub, act_inner hW]
    exact hu y hy
  · rw [← h, map_add, map_smul, map_add, map_add, act_tau hW, hc]

/-! ### An explicit element of `SU(3)` (in the `U(3)` block) that is not a symmetry -/

/-- `diag(1, 1, -1, -1, 1)`: its `U(3)` block `diag(-1, -1, 1)` has determinant one. -/
def W0 : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal ![1, 1, -1, -1, 1]

theorem W0_unitary : W0 ∈ Matrix.unitaryGroup (Fin 5) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', W0, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; fin_cases i <;> simp

/-- The `U(3)` block of `W0` lies in `SU(3)`, and `W0` is block diagonal for
`{0} ⊔ {1} ⊔ {2, 3, 4}` (an element of `U(1)² × SU(3)`). -/
theorem W0_SU3 : (Matrix.of fun i j : Fin 3 => W0 (i.natAdd 2) (j.natAdd 2)).det = 1 ∧
    (Matrix.of fun i j : Fin 3 => W0 (i.natAdd 2) (j.natAdd 2)) ∈
      Matrix.unitaryGroup (Fin 3) ℂ ∧
    (∀ l, l ≠ 0 → W0 0 l = 0 ∧ W0 l 0 = 0) ∧ (∀ l, l ≠ 1 → W0 1 l = 0 ∧ W0 l 1 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_three, W0, Fin.natAdd]
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W0, Matrix.mul_apply, Fin.sum_univ_three, Fin.natAdd]
  · intro l hl; fin_cases l <;> simp_all [W0]
  · intro l hl; fin_cases l <;> simp_all [W0]

theorem chi_re_castE (v : Fin 4 × Fin 4 → ℤ) (k : Fin 5) :
    (chiL J4 e4 (castE v) k).re = (Real.sqrt (nz k))⁻¹ * (dotz (wz k) v : ℝ) := by
  rw [chiL_re, e4, inner_smul_left, inner_castE]; simp

theorem chi_im_castE (v : Fin 4 × Fin 4 → ℤ) (k : Fin 5) :
    (chiL J4 e4 (castE v) k).im =
      ((Real.sqrt 3)⁻¹ * (Real.sqrt (nz k))⁻¹) * (dotz (Tz (wz k)) v : ℝ) := by
  rw [chiL_im, J4_e4, inner_smul_left, inner_castE]; simp

theorem e4_apply (k : Fin 5) (p : Fin 4 × Fin 4) :
    e4 k p = (Real.sqrt (nz k))⁻¹ * (wz k p : ℝ) := by
  simp [e4, castE_apply]

theorem Je4_apply (k : Fin 5) (p : Fin 4 × Fin 4) :
    J4 (e4 k) p = ((Real.sqrt 3)⁻¹ * (Real.sqrt (nz k))⁻¹) * (Tz (wz k) p : ℝ) := by
  rw [J4_e4]; simp [castE_apply]

/-- `act` of a real diagonal matrix, entrywise. -/
theorem act_diag_apply (d : Fin 5 → ℝ) (x : E (Fin 4)) (p : Fin 4 × Fin 4) :
    act J4 e4 (Matrix.diagonal fun k => (d k : ℂ)) x p = x p + ∑ k, (d k - 1) *
      ((chiL J4 e4 x k).re * e4 k p + (chiL J4 e4 x k).im * J4 (e4 k) p) := by
  have h1 : act J4 e4 (Matrix.diagonal fun k => (d k : ℂ)) x = x +
      Phi J4 e4 (Matrix.diagonal (fun k => (d k : ℂ)) *ᵥ chiL J4 e4 x - chiL J4 e4 x) := by
    rw [act_apply, map_sub]; abel
  have h2 : Matrix.diagonal (fun k => (d k : ℂ)) *ᵥ chiL J4 e4 x - chiL J4 e4 x =
      fun k => ((d k - 1 : ℝ) : ℂ) * chiL J4 e4 x k := by
    funext k; simp only [Pi.sub_apply, Matrix.mulVec_diagonal]; push_cast; ring
  rw [h1, h2, Phi_apply]
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A completed registration (as an integer array) of a map `f`. -/
def vF (f : Fin 4 → Fin 4) : Fin 4 × Fin 4 → ℤ := fun p => if f p.1 = p.2 then 1 else 0

/-- The completed registration of `(0 1)(2 3)`. -/
def vQ : Fin 4 × Fin 4 → ℤ := vF ![1, 0, 3, 2]

theorem vQ_data : dotz (wz 2) vQ = 0 ∧ dotz (Tz (wz 2)) vQ = -4 ∧ wz 2 (2, 2) = 0 ∧
    Tz (wz 2) (2, 2) = -2 ∧ dotz (wz 3) vQ = 0 ∧ dotz (Tz (wz 3)) vQ = 0 ∧ vQ (2, 2) = 0 ∧
    nz 2 = 6 := by
  decide +kernel

theorem castE_vF_K (f : Fin 4 → Fin 4) (hr : ∀ i, dotz (rz i) (vF f) = 1)
    (hc : ∀ j, dotz (cz j) (vF f) = 1) : castE (vF f) ∈ K (Fin 4) := by
  rw [K_eq]
  refine ⟨fun p => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [castE_apply, vF]; split_ifs <;> norm_num
  · rw [rowSum_castE, hr]; simp
  · rw [colSum_castE, hc]; simp

theorem vQ_K : castE vQ ∈ K (Fin 4) :=
  castE_vF_K _ (by decide +kernel) (by decide +kernel)

/-- **`W0` sends the completed registration of `(0 1)(2 3)` out of K**: weight `-8/9` at
`(2, 2)`. -/
theorem act_W0_vQ : act J4 e4 W0 (castE vQ) (2, 2) = -8 / 9 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := vQ_data
  have hW : W0 = Matrix.diagonal fun k => ((![1, 1, -1, -1, 1] : Fin 5 → ℝ) k : ℂ) := by
    rw [W0]; congr 1; funext k; fin_cases k <;> simp
  rw [hW, act_diag_apply, Fin.sum_univ_five]
  simp only [chi_re_castE, chi_im_castE, e4_apply, Je4_apply, castE_apply, h1, h2, h3, h4, h5,
    h6, h7]
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs6 : Real.sqrt (nz 2 : ℝ) * Real.sqrt (nz 2 : ℝ) = 6 := by
    rw [h8]; exact Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 3 ≠ 0 := by positivity
  have h0' : Real.sqrt (nz 2 : ℝ) ≠ 0 := sqrt_nz 2
  simp
  field_simp
  nlinarith [hs3, hs6]

/-- **`W0 ∈ U(1)² × SU(3)` does not keep K**, hence is not a symmetry of the full step for any
λ and any forcing (`comm_imp_K`), and not a symmetry of the laws. -/
theorem W0_not_comm (c : E (Fin 4)) (lam : ℝ) :
    ¬ (∀ x ∈ K (Fin 4), act J4 e4 W0 x ∈ K (Fin 4)) ∧ ¬ Comm (omegaSet σ4 c lam) (act J4 e4 W0) ∧
      ¬ LawSym W0 := by
  have hK : ¬ (∀ x ∈ K (Fin 4), act J4 e4 W0 x ∈ K (Fin 4)) := by
    intro h
    have hm := h _ vQ_K
    rw [K_eq] at hm
    have := hm.1 (2, 2)
    rw [act_W0_vQ] at this
    norm_num at this
  refine ⟨hK, fun h => hK (comm_imp_K σ4 c lam h), fun h => hK fun x hx => ?_⟩
  rw [← ((lawSym_iff W0_unitary).1 h).1]
  exact ⟨x, hx, rfl⟩

end SymN4


/-! ## 4. `Stab(K)` at `n = 4` -/

section Stab

/-- The relabelling `A = (σ × σ)⁎`. -/
abbrev A4 : E (Fin 4) →ₗ[ℝ] E (Fin 4) := Aσ σ4

theorem act_ω_pow (j : ℕ) : act J4 e4 ((ω3 • (1 : Matrix (Fin 5) (Fin 5) ℂ)) ^ j) = A4 ^ j := by
  induction j with
  | zero => ext x; simp [act_one]
  | succ j ih =>
    refine LinearMap.ext fun x => ?_
    rw [pow_succ, pow_succ, Module.End.mul_apply, act_mul frame4, act_ω3, ih]

theorem ω_pow_smul_one (j : ℕ) :
    (ω3 • (1 : Matrix (Fin 5) (Fin 5) ℂ)) ^ j = ω3 ^ j • (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
  rw [smul_pow, one_pow]

theorem chi_A_pow (j : ℕ) (x : E (Fin 4)) :
    chiL J4 e4 ((A4 ^ j) x) = ω3 ^ j • chiL J4 e4 x := by
  rw [← act_ω_pow, chi_act frame4, ω_pow_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The part of a state in `ker τσ`. -/
def kp (x : E (Fin 4)) : E (Fin 4) := x - Phi J4 e4 (chiL J4 e4 x)

theorem kp_act (W : Matrix (Fin 5) (Fin 5) ℂ) (x : E (Fin 4)) : kp (act J4 e4 W x) = kp x := by
  rw [kp, kp, chi_act frame4, act_apply]; abel

theorem ω3_sum : ω3 + ω3 ^ 2 = -1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [ω3, sq, Complex.mul_re, Complex.mul_im] <;> nlinarith [h3]

theorem ω3_cube : ω3 ^ 3 = 1 := by
  linear_combination (ω3 - 1) * ω3_sum

/-- `x + A x + A² x = 3 · (ker part of x)`. -/
theorem orbit_sum (x : E (Fin 4)) : x + A4 x + A4 (A4 x) = (3 : ℝ) • kp x := by
  have h1 : A4 x = (A4 ^ 1) x := by rw [pow_one]
  have h2 : A4 (A4 x) = (A4 ^ 2) x := by rw [sq, Module.End.mul_apply]
  rw [h2, h1, ← act_ω_pow, ← act_ω_pow, act_apply, act_apply, ω_pow_smul_one, ω_pow_smul_one,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, kp, pow_one]
  have : Phi J4 e4 (ω3 • chiL J4 e4 x) + Phi J4 e4 (ω3 ^ 2 • chiL J4 e4 x) =
      -Phi J4 e4 (chiL J4 e4 x) := by
    rw [← map_add, ← add_smul, ω3_sum, neg_one_smul, map_neg]
  have e : x + (x - Phi J4 e4 (chiL J4 e4 x) + Phi J4 e4 (ω3 • chiL J4 e4 x)) +
      (x - Phi J4 e4 (chiL J4 e4 x) + Phi J4 e4 (ω3 ^ 2 • chiL J4 e4 x)) =
      (3 : ℝ) • x - (2 : ℝ) • Phi J4 e4 (chiL J4 e4 x) +
        (Phi J4 e4 (ω3 • chiL J4 e4 x) + Phi J4 e4 (ω3 ^ 2 • chiL J4 e4 x)) := by module
  rw [e, this]; module

/-- A point of K with burden 4 (the burden of a completed registration) has 0/1 weights. -/
theorem zero_one_of_K {y : E (Fin 4)} (hy : y ∈ K (Fin 4)) (hn : ⟪y, y⟫_ℝ = 4) :
    ∀ p, y p = 0 ∨ y p = 1 := by
  rw [K_eq] at hy
  obtain ⟨h0, hr, -⟩ := hy
  have hle : ∀ p : Fin 4 × Fin 4, y p ≤ 1 := by
    rintro ⟨i, j⟩
    have := Finset.single_le_sum (f := fun j => y (i, j)) (fun j _ => h0 (i, j))
      (Finset.mem_univ j)
    have hri := hr i
    simp only [rowSum] at hri
    linarith
  have hsum : ∑ p : Fin 4 × Fin 4, y p = 4 := by
    rw [Fintype.sum_prod_type]
    simp only [show ∀ i, ∑ j, y (i, j) = 1 from hr]
    simp
  have hsq : ∑ p : Fin 4 × Fin 4, y p * y p = 4 := by
    rw [← hn, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  have hz : ∑ p : Fin 4 × Fin 4, y p * (1 - y p) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, hsq, sub_self]
  intro p
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ =>
    mul_nonneg (h0 p) (sub_nonneg.2 (hle p)))).1 hz p (Finset.mem_univ p)
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- A 0/1 state whose rows each sum to one is the completed registration of a map. -/
theorem exists_vF {y : E (Fin 4)} (h01 : ∀ p, y p = 0 ∨ y p = 1)
    (hr : ∀ i, rowSum y i = 1) : ∃ f : Fin 4 → Fin 4, y = castE (vF f) := by
  have hex : ∀ i, ∃ j, y (i, j) = 1 := by
    intro i
    by_contra hno
    push Not at hno
    have : ∀ j, y (i, j) = 0 := fun j => (h01 (i, j)).resolve_right (hno j)
    have := hr i
    simp [rowSum, *] at this
  choose f hf using hex
  refine ⟨f, ?_⟩
  ext ⟨i, j⟩
  simp only [castE_apply, vF]
  split_ifs with h
  · rw [← h, hf]; simp
  · rcases h01 (i, j) with h' | h'
    · rw [h']; simp
    · exfalso
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => y (i, j))
        (Finset.subset_univ {f i, j}) (fun k _ _ => by rcases h01 (i, k) with h | h <;> rw [h]; norm_num)
      rw [Finset.sum_pair h, hf, h'] at hpair
      have := hr i
      simp only [rowSum] at this
      linarith


/-! ### Integer data for the vertex argument -/

/-- The relabelling on integer arrays. -/
def Az (v : Fin 4 × Fin 4 → ℤ) : Fin 4 × Fin 4 → ℤ := fun p => v (σ4.symm p.1, σ4.symm p.2)

/-- Orbit sum `v + A v + A² v`. -/
def osz (v : Fin 4 × Fin 4 → ℤ) : Fin 4 × Fin 4 → ℤ := fun p => v p + Az v p + Az (Az v) p

/-- Ten completed registrations spanning the `ℂ³` block (used vertices). -/
def uv : Fin 10 → Fin 4 → Fin 4 := ![![0, 2, 1, 3], ![2, 1, 0, 3], ![1, 3, 2, 0], ![2, 1, 3, 0],
  ![3, 0, 2, 1], ![3, 1, 0, 2], ![0, 3, 2, 1], ![2, 3, 0, 1], ![3, 1, 2, 0], ![3, 2, 1, 0]]

theorem uv_rows : ∀ m : Fin 10, ∀ i, dotz (rz i) (vF (uv m)) = 1 := by decide +kernel
theorem uv_cols : ∀ m : Fin 10, ∀ j, dotz (cz j) (vF (uv m)) = 1 := by decide +kernel
theorem uv_norm : ∀ m : Fin 10, dotz (vF (uv m)) (vF (uv m)) = 4 := by decide +kernel

/-- **Candidates (computed by kernel decision, i.e. proved)**: a completed registration of a
bijection with the same orbit sum as a used vertex is that vertex or one of its relabellings. -/
theorem uv_cand : ∀ m : Fin 10, ∀ a b c d : Fin 4, (∀ j, dotz (cz j) (vF ![a, b, c, d]) = 1) →
    osz (vF ![a, b, c, d]) = osz (vF (uv m)) →
    vF ![a, b, c, d] = vF (uv m) ∨ vF ![a, b, c, d] = Az (vF (uv m)) ∨
      vF ![a, b, c, d] = Az (Az (vF (uv m))) := by
  decide +kernel

/-- **Linking (proved by kernel decision)**: the vertex `0` and every other used vertex cannot be
moved by different powers of `A` by an isometry commuting with `τσ`. -/
theorem uv_link : ∀ m : Fin 10, m ≠ 0 → ∀ j l : Fin 3,
    dotz (Az^[j] (vF (uv 0))) (Az^[l] (vF (uv m))) = dotz (vF (uv 0)) (vF (uv m)) →
    dotz (Az^[j] (vF (uv 0))) (Tz (Az^[l] (vF (uv m)))) = dotz (vF (uv 0)) (Tz (vF (uv m))) →
    j = l := by
  decide +kernel

/-- The frame vectors `w₂, w₃, w₄` as integer combinations of used vertices. -/
theorem w_decomp : wz 2 = vF (uv 0) - vF (uv 1) ∧
    wz 3 = vF (uv 4) + vF (uv 5) - vF (uv 2) - vF (uv 3) ∧
    wz 4 = (2 : ℤ) • vF (uv 6) + vF (uv 7) - (2 : ℤ) • vF (uv 8) - vF (uv 9) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext p <;> revert p <;> decide +kernel


/-! ### From integers to states -/

theorem castE_inj {u v : Fin 4 × Fin 4 → ℤ} (h : castE u = castE v) : u = v := by
  funext p
  have := congrArg (fun x : E (Fin 4) => x p) h
  simp only [castE_apply] at this
  exact_mod_cast this

theorem castE_add (u v : Fin 4 × Fin 4 → ℤ) : castE (u + v) = castE u + castE v := by
  ext p; simp [castE_apply]

theorem castE_sub (u v : Fin 4 × Fin 4 → ℤ) : castE (u - v) = castE u - castE v := by
  ext p; simp [castE_apply]

theorem castE_zsmul (a : ℤ) (u : Fin 4 × Fin 4 → ℤ) : castE (a • u) = (a : ℝ) • castE u := by
  ext p; simp [castE_apply]

theorem castE_Az (v : Fin 4 × Fin 4 → ℤ) : castE (Az v) = A4 (castE v) := by
  ext p; simp [castE_apply, Az, Aσ_apply]; rfl

theorem castE_Az_iter (j : ℕ) (v : Fin 4 × Fin 4 → ℤ) :
    castE (Az^[j] v) = (A4 ^ j) (castE v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', castE_Az, ih, pow_succ', Module.End.mul_apply]

theorem castE_osz (v : Fin 4 × Fin 4 → ℤ) :
    castE (osz v) = castE v + A4 (castE v) + A4 (A4 (castE v)) := by
  rw [← castE_Az, ← castE_Az, ← castE_add, ← castE_add]; rfl

variable {W : Matrix (Fin 5) (Fin 5) ℂ}

/-- The used vertices as states. -/
def P (m : Fin 10) : E (Fin 4) := castE (vF (uv m))

theorem P_K (m : Fin 10) : P m ∈ K (Fin 4) := castE_vF_K _ (uv_rows m) (uv_cols m)

/-- **Each used vertex is moved by a K-keeping unitary to one of its relabellings.** -/
theorem vertex_image (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ)
    (hK : ∀ x ∈ K (Fin 4), act J4 e4 W x ∈ K (Fin 4)) (m : Fin 10) :
    ∃ j : Fin 3, act J4 e4 W (P m) = (A4 ^ (j : ℕ)) (P m) := by
  set y := act J4 e4 W (P m) with hy
  have hyK : y ∈ K (Fin 4) := hK _ (P_K m)
  have hn : ⟪y, y⟫_ℝ = 4 := by
    rw [hy, act_inner hW, P, inner_castE, uv_norm]; norm_num
  have h01 := zero_one_of_K hyK hn
  have hyK' := hyK
  rw [K_eq] at hyK'
  obtain ⟨f, hf⟩ := exists_vF h01 hyK'.2.1
  have hcol : ∀ j, dotz (cz j) (vF f) = 1 := fun j => by
    have := hyK'.2.2 j
    rw [hf, colSum_castE] at this
    exact_mod_cast this
  have hos : osz (vF f) = osz (vF (uv m)) := by
    apply castE_inj
    rw [castE_osz, castE_osz, ← hf, orbit_sum, orbit_sum, hy, kp_act]; rfl
  have hfv : vF f = vF ![f 0, f 1, f 2, f 3] := by
    congr 1; funext i; fin_cases i <;> rfl
  rw [hfv] at hcol hos hf
  rcases uv_cand m _ _ _ _ hcol hos with h | h | h
  · exact ⟨0, by rw [hf, h]; simp [P]⟩
  · exact ⟨1, by rw [hf, h, castE_Az]; simp [P]⟩
  · refine ⟨2, ?_⟩
    rw [hf, h, castE_Az, castE_Az]
    simp [P, sq, Module.End.mul_apply]

/-- **All used vertices are moved by the same power of A.** -/
theorem vertex_same (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ)
    (hK : ∀ x ∈ K (Fin 4), act J4 e4 W x ∈ K (Fin 4)) :
    ∃ j : Fin 3, ∀ m, act J4 e4 W (P m) = (A4 ^ (j : ℕ)) (P m) := by
  choose jj hj using vertex_image hW hK
  refine ⟨jj 0, fun m => ?_⟩
  by_cases hm : m = 0
  · rw [hm]; exact hj 0
  · have e1 : dotz (Az^[jj 0] (vF (uv 0))) (Az^[jj m] (vF (uv m))) =
        dotz (vF (uv 0)) (vF (uv m)) := by
      have := act_inner hW (P 0) (P m)
      rw [hj 0, hj m, P, P, ← castE_Az_iter, ← castE_Az_iter, inner_castE, inner_castE] at this
      exact_mod_cast this
    have e2 : dotz (Az^[jj 0] (vF (uv 0))) (Tz (Az^[jj m] (vF (uv m)))) =
        dotz (vF (uv 0)) (Tz (vF (uv m))) := by
      have := act_inner hW (P 0) (tau σ4 (P m))
      rw [act_tau hW, hj 0, hj m, P, P, ← castE_Az_iter, ← castE_Az_iter] at this
      have hT : ∀ v, tau σ4 (castE v) = castE (Tz v) := fun v => T_castE v
      rw [hT, hT, inner_castE, inner_castE] at this
      exact_mod_cast this
    rw [uv_link m hm _ _ e1 e2]
    exact hj m


theorem chi_castE_wz (l : Fin 5) :
    chiL J4 e4 (castE (wz l)) = (Real.sqrt (nz l)) • Pi.single l 1 := by
  have : castE (wz l) = Real.sqrt (nz l) • e4 l := by
    rw [e4, smul_smul, mul_inv_cancel₀ (sqrt_nz l), one_smul]
  rw [this, map_smul, chi_e frame4]

/-- A column of `W` from the action on one frame vector. -/
theorem col_of {j : ℕ} (l : Fin 5)
    (hl : act J4 e4 W (castE (wz l)) = (A4 ^ j) (castE (wz l))) :
    ∀ k, W k l = if k = l then ω3 ^ j else 0 := by
  have h := congrArg (chiL J4 e4) hl
  rw [chi_act frame4, chi_A_pow, chi_castE_wz, Matrix.mulVec_smul, Matrix.mulVec_single_one] at h
  intro k
  have hk := congrFun h k
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul] at hk
  change ((Real.sqrt (nz l) : ℝ) : ℂ) * W k l = _ at hk
  have hr : ((Real.sqrt (nz l) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt_nz l
  by_cases hkl : k = l
  · subst hkl
    simp only [Pi.single_eq_same, mul_one] at hk
    simp only [ite_true]
    exact mul_left_cancel₀ hr (by rw [hk]; ring)
  · simp only [Pi.single_eq_of_ne hkl, mul_zero] at hk
    simp only [hkl, ite_false]
    exact (mul_eq_zero.1 hk).resolve_left hr

/-- **The `ℂ³` block of a K-keeping unitary is a cube root of unity times the identity.** -/
theorem stab_cols (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ)
    (hK : ∀ x ∈ K (Fin 4), act J4 e4 W x ∈ K (Fin 4)) :
    ∃ j : Fin 3, ∀ l : Fin 5, l ≠ 0 → l ≠ 1 → ∀ k, W k l = if k = l then ω3 ^ (j : ℕ) else 0 := by
  obtain ⟨j, hj⟩ := vertex_same hW hK
  simp only [P] at hj
  obtain ⟨d2, d3, d4⟩ := w_decomp
  have h2 : act J4 e4 W (castE (wz 2)) = (A4 ^ (j : ℕ)) (castE (wz 2)) := by
    rw [d2, castE_sub]; simp only [map_sub, hj]
  have h3 : act J4 e4 W (castE (wz 3)) = (A4 ^ (j : ℕ)) (castE (wz 3)) := by
    rw [d3, castE_sub, castE_sub, castE_add]; simp only [map_sub, map_add, hj]
  have h4 : act J4 e4 W (castE (wz 4)) = (A4 ^ (j : ℕ)) (castE (wz 4)) := by
    rw [d4, castE_sub, castE_sub, castE_add, castE_zsmul, castE_zsmul]
    simp only [map_sub, map_add, map_smul, hj]
  refine ⟨j, fun l h0 h1 => col_of l ?_⟩
  fin_cases l
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact h2
  · exact h3
  · exact h4


/-- The form `U(2) × ℤ₃`: block diagonal for `{0, 1} ⊔ {2, 3, 4}`, any block on the two
constraint lines, a cube root of unity times the identity on `ℂ³`. -/
def StabForm (W : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  (∀ k l, (k = 0 ∨ k = 1) → l ≠ 0 → l ≠ 1 → W k l = 0 ∧ W l k = 0) ∧
    ∃ j : Fin 3, ∀ k l, k ≠ 0 → k ≠ 1 → l ≠ 0 → l ≠ 1 → W k l = if k = l then ω3 ^ (j : ℕ) else 0

/-- **Forward: every K-keeping unitary has the form `U(2) × ℤ₃`.** -/
theorem stab_form (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ)
    (hK : ∀ x ∈ K (Fin 4), act J4 e4 W x ∈ K (Fin 4)) : StabForm W := by
  obtain ⟨j, hj⟩ := stab_cols hW hK
  have hrow : ∀ k ∈ ({0, 1} : Finset (Fin 5)), ∀ l ∉ ({0, 1} : Finset (Fin 5)), W k l = 0 := by
    intro k hk l hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
    rw [hj l hl.1 hl.2 k]
    have : k ≠ l := by rintro rfl; rcases hk with rfl | rfl <;> simp_all
    simp [this]
  have hcol := unitary_block hW _ hrow
  refine ⟨fun k l hk h0 h1 => ⟨hrow k (by simpa using hk) l (by simp [h0, h1]),
    hcol k (by simpa using hk) l (by simp [h0, h1])⟩, j, fun k l _ _ h0 h1 => hj l h0 h1 k⟩

theorem A4_mem_K {x : E (Fin 4)} (hx : x ∈ K (Fin 4)) : A4 x ∈ K (Fin 4) := by
  have : A4 x = rl σ4 σ4 x := by ext p; rw [rl_apply]; rfl
  rw [this]; exact (rl_mem_K σ4 σ4 x).2 hx

theorem A4_pow_mem_K (j : ℕ) {x : E (Fin 4)} (hx : x ∈ K (Fin 4)) : (A4 ^ j) x ∈ K (Fin 4) := by
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact A4_mem_K ih

theorem A4_cube : A4 ^ 3 = 1 := by
  rw [← act_ω_pow, ω_pow_smul_one, ω3_cube, one_smul]
  ext x; simp [act_one]

/-- **Converse: on K a unitary of the form `U(2) × ℤ₃` acts as the relabelling `A^j`.** -/
theorem act_form_K (hF : StabForm W) : ∃ j : ℕ, ∀ x ∈ K (Fin 4), act J4 e4 W x = (A4 ^ j) x := by
  obtain ⟨hb, j, hj⟩ := hF
  refine ⟨j, fun x hx => ?_⟩
  rw [K_eq] at hx
  have h0 : chiL J4 e4 x 0 = 0 := chi0_of_rows (s := 1) hx.2.1
  have h1 : chiL J4 e4 x 1 = 0 := chi1_of_cols (s := 1) hx.2.2
  have Wf : ∀ k l, (l = 2 ∨ l = 3 ∨ l = 4) → W k l = if k = l then ω3 ^ (j : ℕ) else 0 := by
    intro k l hl
    have hl0 : l ≠ 0 := by rcases hl with rfl | rfl | rfl <;> decide
    have hl1 : l ≠ 1 := by rcases hl with rfl | rfl | rfl <;> decide
    by_cases hk : k = 0 ∨ k = 1
    · rw [(hb k l hk hl0 hl1).1]
      have : k ≠ l := by rintro rfl; rcases hk with rfl | rfl <;> simp_all
      simp [this]
    · push Not at hk; exact hj k l hk.1 hk.2 hl0 hl1
  have hv : W *ᵥ chiL J4 e4 x = ω3 ^ (j : ℕ) • chiL J4 e4 x := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul, h0, h1,
      mul_zero, zero_add, Wf k 2 (by simp), Wf k 3 (by simp), Wf k 4 (by simp)]
    fin_cases k <;> simp [h0, h1]
  rw [← act_ω_pow, act_apply, act_apply, hv, ω_pow_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- **`Stab(K) = U(2) × ℤ₃` at `n = 4`** (proved): a unitary maps K onto K iff it has the form
`StabForm` (any `U(2)` on the two constraint lines, `ω^j · 1` on `ℂ³`). Mapping K into K already
suffices. -/
theorem stab_iff (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    act J4 e4 W '' K (Fin 4) = K (Fin 4) ↔ StabForm W := by
  constructor
  · intro h
    exact stab_form hW fun x hx => h ▸ ⟨x, hx, rfl⟩
  · intro hF
    obtain ⟨j, hj⟩ := act_form_K hF
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [hj x hx]; exact A4_pow_mem_K j hx
    · intro hy
      refine ⟨(A4 ^ (2 * j)) y, A4_pow_mem_K _ hy, ?_⟩
      rw [hj _ (A4_pow_mem_K _ hy), ← Module.End.mul_apply, ← pow_add,
        show j + 2 * j = 3 * j by ring, pow_mul, A4_cube, one_pow, Module.End.one_apply]

theorem stab_iff_into (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    (∀ x ∈ K (Fin 4), act J4 e4 W x ∈ K (Fin 4)) ↔ act J4 e4 W '' K (Fin 4) = K (Fin 4) :=
  ⟨fun h => (stab_iff hW).2 (stab_form hW h), fun h x hx => h ▸ ⟨x, hx, rfl⟩⟩

/-- **The law group is `U(1)² × ℤ₃`** (proved): a unitary is a symmetry of the laws iff it is
`diag(a, b) ⊕ ω^j · 1₃`. -/
theorem lawSym_iff_form (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    LawSym W ↔ (∀ l, l ≠ 0 → W 0 l = 0 ∧ W l 0 = 0) ∧ (∀ l, l ≠ 1 → W 1 l = 0 ∧ W l 1 = 0) ∧
      ∃ j : Fin 3, ∀ k l, k ≠ 0 → k ≠ 1 → l ≠ 0 → l ≠ 1 →
        W k l = if k = l then ω3 ^ (j : ℕ) else 0 := by
  rw [lawSym_iff_blocks hW, stab_iff hW]
  constructor
  · rintro ⟨⟨-, hj⟩, h0, h1⟩; exact ⟨h0, h1, hj⟩
  · rintro ⟨h0, h1, hj⟩
    refine ⟨⟨fun k l hk hl0 hl1 => ?_, hj⟩, h0, h1⟩
    rcases hk with rfl | rfl
    · exact h0 l hl0
    · exact h1 l hl1

/-! ### The symmetries of the full step -/

/-- **Symmetries of the full step without forcing = `Stab(K) = U(2) × ℤ₃`, for every λ.** -/
theorem comm_iff (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) (lam : ℝ) :
    Comm (omegaSet σ4 0 lam) (act J4 e4 W) ↔ StabForm W :=
  ⟨fun h => stab_form hW (comm_imp_K σ4 0 lam h),
    fun hF => stab_comm hW ((stab_iff hW).2 hF) (map_zero _) lam⟩

/-- With a forcing `c`: every symmetry has the form `U(2) × ℤ₃`, and those fixing `c` are
symmetries (every λ). -/
theorem comm_forcing (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) (c : E (Fin 4)) (lam : ℝ) :
    (Comm (omegaSet σ4 c lam) (act J4 e4 W) → StabForm W) ∧
      (StabForm W → act J4 e4 W c = c → Comm (omegaSet σ4 c lam) (act J4 e4 W)) :=
  ⟨fun h => stab_form hW (comm_imp_K σ4 c lam h),
    fun hF hc => stab_comm hW ((stab_iff hW).2 hF) hc lam⟩

/-- **No SU(3) beyond its centre.** A unitary that is the identity on the two constraint lines
and `V` on `ℂ³` is a symmetry of the full step (no forcing, any λ), equivalently keeps K, iff
`V = ω^j · 1₃`; in particular `W0` (block `diag(-1,-1,1) ∈ SU(3)`) is not. -/
theorem su3_block (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) (lam : ℝ)
    (h01 : ∀ k l, (k = 0 ∨ k = 1 ∨ l = 0 ∨ l = 1) → W k l = if k = l then 1 else 0) :
    Comm (omegaSet σ4 0 lam) (act J4 e4 W) ↔
      ∃ j : Fin 3, ∀ k l, k ≠ 0 → k ≠ 1 → l ≠ 0 → l ≠ 1 →
        W k l = if k = l then ω3 ^ (j : ℕ) else 0 := by
  rw [comm_iff hW]
  refine ⟨fun h => h.2, fun h => ⟨fun k l hk hl0 hl1 => ?_, h⟩⟩
  have hkl : k ≠ l := by rintro rfl; rcases hk with rfl | rfl <;> simp_all
  exact ⟨by rw [h01 k l (by tauto)]; simp [hkl], by rw [h01 l k (by tauto)]; simp [Ne.symm hkl]⟩

end Stab

end ToE.OmegaLaw
