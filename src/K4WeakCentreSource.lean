import SpineJoin

/-!
# W no-go, source side: the weak-centre reflection fixes the native spine data

On the state space `E (Fin 4)` of `SpineJoin`, with `σ = (0 1 2)(3)`, take the four vectors

* `vr`  = row 0 minus row 1 (the row-sum normal `r0 - r1`),
* `vc`  = column 0 minus column 1 (`c0 - c1`),
* `vtr = τ vr`, `vtc = τ vc`.

They are pairwise orthogonal with squared norms 8, 8, 24, 24, they lie in the range of `τ`
(the lasting sector), and `τ` maps their span to itself (`tau_vr`, `tau_vtr`, …). `W` is the
orthogonal reflection that negates this span (the complex span of the constraint plane) and
fixes its orthogonal complement.

* `W_neg_plane`: `W` negates the four vectors.
* `W_fix_K`: `W` fixes every point of `K` (every doubly stochastic registration, hence every
  record, completed registration and the graph forcing `c = -G(id)` built from them).
* `W_comm_tau`: `W` commutes with `τ`.
* `W_invol`: `W` is an involution.
* `plane_in_lasting`: the four vectors lie in the range of `τ`.

Scope: class C data as listed in K4_WEAK_CENTRE_NOGO; completeness of that list is not proved.
Draft for review; not admitted.
-/

noncomputable section

namespace ToE.WNoGo

open ToE.SpineJoin Matrix
open scoped InnerProductSpace

/-- σ = (0 1 2)(3), written out. -/
def σ4 : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 0, 3]
  invFun := ![2, 0, 1, 3]
  left_inv := by decide
  right_inv := by decide

def mr : Matrix (Fin 4) (Fin 4) ℝ := fun i _ => if i = 0 then 1 else if i = 1 then -1 else 0
def mc : Matrix (Fin 4) (Fin 4) ℝ := fun _ j => if j = 0 then 1 else if j = 1 then -1 else 0
def mtr : Matrix (Fin 4) (Fin 4) ℝ := fun i _ => if i = 0 ∨ i = 1 then 1 else if i = 2 then -2 else 0
def mtc : Matrix (Fin 4) (Fin 4) ℝ := fun _ j => if j = 0 ∨ j = 1 then 1 else if j = 2 then -2 else 0

def vr : E (Fin 4) := toE mr
def vc : E (Fin 4) := toE mc
def vtr : E (Fin 4) := toE mtr
def vtc : E (Fin 4) := toE mtc

theorem tau_apply (x : E (Fin 4)) (i j : Fin 4) :
    tau σ4 x (i, j) = x (σ4.symm i, σ4.symm j) - x (σ4 i, σ4 j) := by
  simp [tau, selfAction, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Equiv.prodCongr_apply]

theorem tau_vr : tau σ4 vr = vtr := by
  ext ⟨i, j⟩
  rw [tau_apply]
  fin_cases i <;> fin_cases j <;> simp [vr, vtr, toE, mr, mtr, σ4] <;> norm_num

theorem tau_vtr : tau σ4 vtr = (-3 : ℝ) • vr := by
  ext ⟨i, j⟩
  rw [tau_apply]
  fin_cases i <;> fin_cases j <;> simp [vr, vtr, toE, mr, mtr, σ4] <;> norm_num

theorem tau_vc : tau σ4 vc = vtc := by
  ext ⟨i, j⟩
  rw [tau_apply]
  fin_cases i <;> fin_cases j <;> simp [vc, vtc, toE, mc, mtc, σ4] <;> norm_num

theorem tau_vtc : tau σ4 vtc = (-3 : ℝ) • vc := by
  ext ⟨i, j⟩
  rw [tau_apply]
  fin_cases i <;> fin_cases j <;> simp [vc, vtc, toE, mc, mtc, σ4] <;> norm_num

/-- The four vectors lie in the lasting sector (range of τ). -/
theorem plane_in_lasting :
    vr ∈ LinearMap.range (tau σ4).toLinearMap ∧ vc ∈ LinearMap.range (tau σ4).toLinearMap ∧
    vtr ∈ LinearMap.range (tau σ4).toLinearMap ∧ vtc ∈ LinearMap.range (tau σ4).toLinearMap := by
  refine ⟨⟨(-1/3 : ℝ) • vtr, ?_⟩, ⟨(-1/3 : ℝ) • vtc, ?_⟩, ⟨vr, tau_vr⟩, ⟨vc, tau_vc⟩⟩
  · simp [map_smul, tau_vtr, smul_smul]
  · simp [map_smul, tau_vtc, smul_smul]

section Inner

theorem ip (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    ⟪toE A, toE B⟫_ℝ = ∑ i, ∑ j, A i j * B i j := inner_toE A B

theorem i_r_r : ⟪vr, vr⟫_ℝ = 8 := by
  rw [vr, ip]; norm_num [Fin.sum_univ_four, mr, mr]
theorem i_r_c : ⟪vr, vc⟫_ℝ = 0 := by
  rw [vr, vc, ip]; norm_num [Fin.sum_univ_four, mr, mc]
theorem i_r_tr : ⟪vr, vtr⟫_ℝ = 0 := by
  rw [vr, vtr, ip]; norm_num [Fin.sum_univ_four, mr, mtr]
theorem i_r_tc : ⟪vr, vtc⟫_ℝ = 0 := by
  rw [vr, vtc, ip]; norm_num [Fin.sum_univ_four, mr, mtc]
theorem i_c_r : ⟪vc, vr⟫_ℝ = 0 := by
  rw [vc, vr, ip]; norm_num [Fin.sum_univ_four, mc, mr]
theorem i_c_c : ⟪vc, vc⟫_ℝ = 8 := by
  rw [vc, ip]; norm_num [Fin.sum_univ_four, mc, mc]
theorem i_c_tr : ⟪vc, vtr⟫_ℝ = 0 := by
  rw [vc, vtr, ip]; norm_num [Fin.sum_univ_four, mc, mtr]
theorem i_c_tc : ⟪vc, vtc⟫_ℝ = 0 := by
  rw [vc, vtc, ip]; norm_num [Fin.sum_univ_four, mc, mtc]
theorem i_tr_r : ⟪vtr, vr⟫_ℝ = 0 := by
  rw [vtr, vr, ip]; norm_num [Fin.sum_univ_four, mtr, mr]
theorem i_tr_c : ⟪vtr, vc⟫_ℝ = 0 := by
  rw [vtr, vc, ip]; norm_num [Fin.sum_univ_four, mtr, mc]
theorem i_tr_tr : ⟪vtr, vtr⟫_ℝ = 24 := by
  rw [vtr, ip]; norm_num [Fin.sum_univ_four, mtr, mtr]
theorem i_tr_tc : ⟪vtr, vtc⟫_ℝ = 0 := by
  rw [vtr, vtc, ip]; norm_num [Fin.sum_univ_four, mtr, mtc]
theorem i_tc_r : ⟪vtc, vr⟫_ℝ = 0 := by
  rw [vtc, vr, ip]; norm_num [Fin.sum_univ_four, mtc, mr]
theorem i_tc_c : ⟪vtc, vc⟫_ℝ = 0 := by
  rw [vtc, vc, ip]; norm_num [Fin.sum_univ_four, mtc, mc]
theorem i_tc_tr : ⟪vtc, vtr⟫_ℝ = 0 := by
  rw [vtc, vtr, ip]; norm_num [Fin.sum_univ_four, mtc, mtr]
theorem i_tc_tc : ⟪vtc, vtc⟫_ℝ = 24 := by
  rw [vtc, ip]; norm_num [Fin.sum_univ_four, mtc, mtc]

end Inner

/-- The weak-centre reflection: negate span{vr, vc, vtr, vtc}, fix its complement. -/
def W (x : E (Fin 4)) : E (Fin 4) :=
  x - (1/4 : ℝ) • (⟪vr, x⟫_ℝ • vr) - (1/4 : ℝ) • (⟪vc, x⟫_ℝ • vc)
    - (1/12 : ℝ) • (⟪vtr, x⟫_ℝ • vtr) - (1/12 : ℝ) • (⟪vtc, x⟫_ℝ • vtc)

theorem W_neg_plane : W vr = -vr ∧ W vc = -vc ∧ W vtr = -vtr ∧ W vtc = -vtc := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [W, i_r_r, i_r_c, i_r_tr, i_r_tc, i_c_r, i_c_c, i_c_tr, i_c_tc, i_tr_r, i_tr_c, i_tr_tr, i_tr_tc, i_tc_r, i_tc_c, i_tc_tr, i_tc_tc, zero_smul, smul_zero, sub_zero]
    module

/-- Polarised skewness of τ. -/
theorem tau_adj (v x : E (Fin 4)) : ⟪v, tau σ4 x⟫_ℝ = -⟪tau σ4 v, x⟫_ℝ := by
  have h := tau_skew σ4 (v + x)
  have hv := tau_skew σ4 v
  have hx := tau_skew σ4 x
  simp only [map_add, inner_add_left, inner_add_right] at h
  have hc := real_inner_comm v (tau σ4 x)
  linarith

/-- **W commutes with τ.** -/
theorem W_comm_tau (x : E (Fin 4)) : W (tau σ4 x) = tau σ4 (W x) := by
  simp only [W, map_sub, map_smul, tau_adj vr x, tau_adj vc x, tau_adj vtr x, tau_adj vtc x,
    tau_vr, tau_vc, tau_vtr, tau_vtc, real_inner_smul_left]
  module

/-- **W is an involution.** -/
theorem W_invol (x : E (Fin 4)) : W (W x) = x := by
  simp only [W, inner_sub_right, real_inner_smul_right, i_r_r, i_r_c, i_r_tr, i_r_tc, i_c_r, i_c_c, i_c_tr, i_c_tc, i_tr_r, i_tr_c, i_tr_tr, i_tr_tc, i_tc_r, i_tc_c, i_tc_tr, i_tc_tc, mul_zero, zero_mul, sub_zero]
  module

/-- Every doubly stochastic registration is orthogonal to the four vectors. -/
theorem orth_K {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin 4)) :
    ⟪vr, toE M⟫_ℝ = 0 ∧ ⟪vc, toE M⟫_ℝ = 0 ∧ ⟪vtr, toE M⟫_ℝ = 0 ∧ ⟪vtc, toE M⟫_ℝ = 0 := by
  have row : ∀ i, ∑ j, M i j = 1 := fun i => sum_row_of_mem_doublyStochastic hM i
  have col : ∀ j, ∑ i, M i j = 1 := fun j => sum_col_of_mem_doublyStochastic hM j
  have r0 := row 0; have r1 := row 1; have r2 := row 2
  have c0 := col 0; have c1 := col 1; have c2 := col 2
  simp only [Fin.sum_univ_four] at r0 r1 r2 c0 c1 c2
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [vr, vc, vtr, vtc, ip, Fin.sum_univ_four, mr, mc, mtr, mtc]
    linarith

/-- **W fixes every point of K.** -/
theorem W_fix_K {x : E (Fin 4)} (hx : x ∈ K (Fin 4)) : W x = x := by
  obtain ⟨M, hM, rfl⟩ := hx
  obtain ⟨h1, h2, h3, h4⟩ := orth_K hM
  simp [W, h1, h2, h3, h4]

end ToE.WNoGo
