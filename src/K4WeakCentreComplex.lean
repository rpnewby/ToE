import K4WeakCentreSource

/-!
# W no-go: the complex structure on the lasting sector and the action of W

For `σ = (0 1 2)(3)` on four possibilities, with `τ = SpineJoin.tau σ` and lasting sector
`L = range τ`:

* `tau_cube`: `τ³ = -3 τ`. Hence on `L`, `J = τ/√3` satisfies `J² = -1` (`tau_sq_on_L`), so `L` is a
  complex vector space under `J`.
* `finrank_L`: `dim_ℝ L = 10` (complex dimension 5); `finrank_ker`: `dim ker τ = 6`.
* `P = span{vr, vc, vtr, vtc}` (the complex span of the constraint plane): `finrank_P = 4`
  (complex dimension 2), `P ≤ L`, `τ P ≤ P`.
* `W_eq_neg_on_P`: `W = -1` on `P`; `W_eq_id_on_perp`: `W = +1` on `Pᗮ`.
* `finrank_L_perp`: `dim (Pᗮ ⊓ L) = 6` (complex dimension 3); `tau_preserves_L_perp`.
* `W_preserves_L`, `W_comm_tau`: W is a J-complex-linear map of `L`.

Together: on the complex 5-space `(L, J)`, W is the J-linear involution that is `-1` on a
J-invariant complex 2-plane and `+1` on its J-invariant complex 3-dimensional complement, i.e.
`diag(-1,-1,1,1,1)` in an adapted complex basis.

Draft for review; not admitted.
-/

noncomputable section

namespace ToE.WNoGo

open ToE.SpineJoin Matrix Module
open scoped InnerProductSpace

/-! ## τ³ = -3τ -/

theorem tau_cube (x : E (Fin 4)) : tau σ4 (tau σ4 (tau σ4 x)) = (-3 : ℝ) • tau σ4 x := by
  ext ⟨i, j⟩
  simp only [tau_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [σ4] <;> ring

abbrev L : Submodule ℝ (E (Fin 4)) := LinearMap.range (tau σ4).toLinearMap

theorem tau_sq_on_L {v : E (Fin 4)} (hv : v ∈ L) : tau σ4 (tau σ4 v) = (-3 : ℝ) • v := by
  obtain ⟨y, rfl⟩ := hv
  exact tau_cube y

theorem mem_L_of_sq {v : E (Fin 4)} (h : tau σ4 (tau σ4 v) = (-3 : ℝ) • v) : v ∈ L :=
  ⟨(-1/3 : ℝ) • tau σ4 v, by
    simp only [ContinuousLinearMap.coe_coe, map_smul, h, smul_smul]; norm_num⟩

theorem W_preserves_L {v : E (Fin 4)} (hv : v ∈ L) : W v ∈ L := by
  obtain ⟨y, rfl⟩ := hv
  exact ⟨W y, (W_comm_tau y).symm⟩

/-! ## Integer coordinates -/

def zE (M : Matrix (Fin 4) (Fin 4) ℤ) : E (Fin 4) := toE (M.map (Int.cast : ℤ → ℝ))

def tauZ (M : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => M (σ4.symm i) (σ4.symm j) - M (σ4 i) (σ4 j)

theorem tau_zE (M : Matrix (Fin 4) (Fin 4) ℤ) : tau σ4 (zE M) = zE (tauZ M) := by
  ext ⟨i, j⟩
  rw [tau_apply]
  simp [zE, toE, tauZ]

theorem inner_zE (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    ⟪zE A, zE B⟫_ℝ = ((∑ i, ∑ j, A i j * B i j : ℤ) : ℝ) := by
  rw [zE, zE, inner_toE]; push_cast; rfl

theorem zE_ne_zero {M : Matrix (Fin 4) (Fin 4) ℤ} (h : (∑ i, ∑ j, M i j * M i j : ℤ) ≠ 0) :
    zE M ≠ 0 := by
  intro h0
  have := inner_zE M M
  rw [h0, inner_zero_left] at this
  exact h (by exact_mod_cast this.symm)

/-- Ten pairwise orthogonal integer vectors in the lasting sector (the first four span P). -/
def LB : Fin 10 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![1, 1, 1, 1; -1, -1, -1, -1; 0, 0, 0, 0; 0, 0, 0, 0]
  | 1 => !![1, -1, 0, 0; 1, -1, 0, 0; 1, -1, 0, 0; 1, -1, 0, 0]
  | 2 => !![1, 1, 1, 1; 1, 1, 1, 1; -2, -2, -2, -2; 0, 0, 0, 0]
  | 3 => !![1, 1, -2, 0; 1, 1, -2, 0; 1, 1, -2, 0; 1, 1, -2, 0]
  | 4 => !![0, -1, 1, 0; -1, 2, 0, -1; 1, 0, -2, 1; 0, -1, 1, 0]
  | 5 => !![4, -1, -3, 0; -1, -2, 8, -5; -7, 4, -2, 5; 4, -1, -3, 0]
  | 6 => !![-2, 2, 0, 0; 5, 1, -1, -5; -1, -5, 1, 5; -2, 2, 0, 0]
  | 7 => !![2, 2, -14, 10; 7, -1, -1, -5; -1, 7, -1, -5; -8, -8, 16, 0]
  | 8 => !![-12, 2, 0, 10; 0, 6, -1, -5; -1, 0, 6, -5; 13, -8, -5, 0]
  | 9 => !![0, -2, 0, 2; 0, 0, 1, -1; 1, 0, 0, -1; -1, 2, -1, 0]

/-- Six pairwise orthogonal integer vectors in ker τ (indicators of the σ×σ orbits). -/
def KB : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
  | 1 => !![0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0; 0, 0, 0, 0]
  | 2 => !![0, 0, 1, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0]
  | 3 => !![0, 0, 0, 1; 0, 0, 0, 1; 0, 0, 0, 1; 0, 0, 0, 0]
  | 4 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 1, 1, 0]
  | 5 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]

theorem LB_sq : ∀ k, tauZ (tauZ (LB k)) = Matrix.of (fun i j => -3 * LB k i j) := by decide
theorem LB_orth : ∀ k l, k ≠ l → (∑ i, ∑ j, LB k i j * LB l i j : ℤ) = 0 := by decide
theorem LB_ne : ∀ k, (∑ i, ∑ j, LB k i j * LB k i j : ℤ) ≠ 0 := by decide
theorem KB_ker : ∀ k, tauZ (KB k) = 0 := by decide
theorem KB_orth : ∀ k l, k ≠ l → (∑ i, ∑ j, KB k i j * KB l i j : ℤ) = 0 := by decide
theorem KB_ne : ∀ k, (∑ i, ∑ j, KB k i j * KB k i j : ℤ) ≠ 0 := by decide

theorem zE_neg3 (M : Matrix (Fin 4) (Fin 4) ℤ) :
    zE (Matrix.of (fun i j => -3 * M i j)) = (-3 : ℝ) • zE M := by
  ext ⟨i, j⟩
  simp only [zE, toE, PiLp.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.of_apply]
  push_cast; ring

theorem zE_zero : zE 0 = 0 := by ext ⟨i, j⟩; simp [zE, toE]

theorem LB_mem (k : Fin 10) : zE (LB k) ∈ L := by
  apply mem_L_of_sq
  rw [tau_zE, tau_zE, LB_sq, zE_neg3]

theorem KB_mem (k : Fin 6) : zE (KB k) ∈ LinearMap.ker (tau σ4).toLinearMap := by
  simp [LinearMap.mem_ker, tau_zE, KB_ker, zE_zero]

theorem LB_li : LinearIndependent ℝ (fun k => zE (LB k)) :=
  linearIndependent_of_ne_zero_of_inner_eq_zero (fun k => zE_ne_zero (LB_ne k))
    (fun k l hkl => by
      show ⟪zE (LB k), zE (LB l)⟫_ℝ = 0
      rw [inner_zE, LB_orth k l hkl]; simp)

theorem KB_li : LinearIndependent ℝ (fun k => zE (KB k)) :=
  linearIndependent_of_ne_zero_of_inner_eq_zero (fun k => zE_ne_zero (KB_ne k))
    (fun k l hkl => by
      show ⟪zE (KB k), zE (KB l)⟫_ℝ = 0
      rw [inner_zE, KB_orth k l hkl]; simp)

theorem ten_le : 10 ≤ finrank ℝ L := by
  have h2 : Submodule.span ℝ (Set.range fun k => zE (LB k)) ≤ L :=
    Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact LB_mem k)
  have h3 := Submodule.finrank_mono h2
  rw [finrank_span_eq_card LB_li] at h3
  simpa using h3

theorem six_le : 6 ≤ finrank ℝ (LinearMap.ker (tau σ4).toLinearMap) := by
  have h2 : Submodule.span ℝ (Set.range fun k => zE (KB k)) ≤
      LinearMap.ker (tau σ4).toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact KB_mem k)
  have h3 := Submodule.finrank_mono h2
  rw [finrank_span_eq_card KB_li] at h3
  simpa using h3

theorem finrank_E : finrank ℝ (E (Fin 4)) = 16 := by simp

theorem rank_nullity :
    finrank ℝ L + finrank ℝ (LinearMap.ker (tau σ4).toLinearMap) = 16 := by
  rw [← finrank_E]; exact LinearMap.finrank_range_add_finrank_ker _

/-- **The lasting sector has real dimension 10 (complex dimension 5).** -/
theorem finrank_L : finrank ℝ L = 10 := by
  have := rank_nullity; have := ten_le; have := six_le; omega

theorem finrank_ker : finrank ℝ (LinearMap.ker (tau σ4).toLinearMap) = 6 := by
  have := rank_nullity; have := ten_le; have := six_le; omega

/-! ## The plane P and the action of W -/

def P : Submodule ℝ (E (Fin 4)) := Submodule.span ℝ {vr, vc, vtr, vtc}

theorem vr_eq : vr = zE (LB 0) := by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [vr, zE, toE, mr, LB]
theorem vc_eq : vc = zE (LB 1) := by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [vc, zE, toE, mc, LB]
theorem vtr_eq : vtr = zE (LB 2) := by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [vtr, zE, toE, mtr, LB]
theorem vtc_eq : vtc = zE (LB 3) := by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [vtc, zE, toE, mtc, LB]

theorem P_le_L : P ≤ L := by
  refine Submodule.span_le.2 ?_
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · rw [vr_eq]; exact LB_mem 0
  · rw [vc_eq]; exact LB_mem 1
  · rw [vtr_eq]; exact LB_mem 2
  · rw [vtc_eq]; exact LB_mem 3

theorem finrank_P : finrank ℝ P = 4 := by
  have hli : LinearIndependent ℝ (fun k : Fin 4 => zE (LB (Fin.castLE (by norm_num) k))) :=
    LB_li.comp _ (Fin.castLE_injective _)
  have h1 := finrank_span_eq_card hli
  have hset : Set.range (fun k : Fin 4 => zE (LB (Fin.castLE (by norm_num) k))) =
      {vr, vc, vtr, vtc} := by
    rw [vr_eq, vc_eq, vtr_eq, vtc_eq]
    ext v; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hP : P = Submodule.span ℝ
      (Set.range (fun k : Fin 4 => zE (LB (Fin.castLE (by norm_num) k)))) := by
    rw [hset]; rfl
  rw [hP, h1]; simp

theorem tau_P_le_P {v : E (Fin 4)} (hv : v ∈ P) : tau σ4 v ∈ P := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [tau_vr]; exact Submodule.subset_span (by simp)
    · rw [tau_vc]; exact Submodule.subset_span (by simp)
    · rw [tau_vtr]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [tau_vtc]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem W_add (x y : E (Fin 4)) : W (x + y) = W x + W y := by
  simp only [W, inner_add_right, add_smul]; module

theorem W_smul (a : ℝ) (x : E (Fin 4)) : W (a • x) = a • W x := by
  simp only [W, real_inner_smul_right, mul_smul]; module

theorem W_zero : W 0 = 0 := by simpa using W_smul 0 0

/-- **W = -1 on P.** -/
theorem W_eq_neg_on_P {v : E (Fin 4)} (hv : v ∈ P) : W v = -v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    obtain ⟨h1, h2, h3, h4⟩ := W_neg_plane
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  | zero => simp [W_zero]
  | add x y _ _ hx hy => rw [W_add, hx, hy, neg_add]
  | smul a x _ hx => rw [W_smul, hx, smul_neg]

/-- **W = +1 on Pᗮ.** -/
theorem W_eq_id_on_perp {v : E (Fin 4)} (hv : v ∈ Pᗮ) : W v = v := by
  have h : ∀ u ∈ ({vr, vc, vtr, vtc} : Set (E (Fin 4))), ⟪u, v⟫_ℝ = 0 := fun u hu =>
    (Submodule.mem_orthogonal P v).1 hv u (Submodule.subset_span hu)
  simp [W, h vr (by simp), h vc (by simp), h vtr (by simp), h vtc (by simp)]

/-- **The complement of P in L has real dimension 6 (complex dimension 3).** -/
theorem finrank_L_perp : finrank ℝ (Pᗮ ⊓ L : Submodule ℝ (E (Fin 4))) = 6 := by
  have := Submodule.finrank_add_inf_finrank_orthogonal P_le_L
  rw [finrank_P, finrank_L] at this
  omega

/-- τ (hence J) preserves Pᗮ ⊓ L. -/
theorem tau_preserves_L_perp {v : E (Fin 4)} (hv : v ∈ (Pᗮ ⊓ L : Submodule ℝ (E (Fin 4)))) :
    tau σ4 v ∈ (Pᗮ ⊓ L : Submodule ℝ (E (Fin 4))) := by
  rw [Submodule.mem_inf] at hv ⊢
  obtain ⟨hp, _⟩ := hv
  refine ⟨?_, ⟨v, rfl⟩⟩
  rw [Submodule.mem_orthogonal] at hp ⊢
  intro u hu
  rw [tau_adj, hp _ (tau_P_le_P hu), neg_zero]

/-- **Summary: on the complex 5-space (L, J = τ/√3), W is the J-linear involution that is -1 on
the J-invariant complex 2-plane P and +1 on its J-invariant complex 3-dimensional complement.** -/
theorem W_is_diag_on_L :
    (∀ v ∈ L, tau σ4 (tau σ4 v) = (-3 : ℝ) • v) ∧ finrank ℝ L = 10 ∧
    P ≤ L ∧ finrank ℝ P = 4 ∧ (∀ v ∈ P, tau σ4 v ∈ P) ∧ (∀ v ∈ P, W v = -v) ∧
    finrank ℝ (Pᗮ ⊓ L : Submodule ℝ (E (Fin 4))) = 6 ∧
    (∀ v ∈ (Pᗮ ⊓ L : Submodule ℝ (E (Fin 4))), tau σ4 v ∈ (Pᗮ ⊓ L : Submodule ℝ (E (Fin 4)))) ∧
    (∀ v ∈ Pᗮ, W v = v) ∧ (∀ x, W (tau σ4 x) = tau σ4 (W x)) :=
  ⟨fun _ hv => tau_sq_on_L hv, finrank_L, P_le_L, finrank_P, fun _ hv => tau_P_le_P hv,
    fun _ hv => W_eq_neg_on_P hv, finrank_L_perp, fun _ hv => tau_preserves_L_perp hv,
    fun _ hv => W_eq_id_on_perp hv, W_comm_tau⟩

end ToE.WNoGo
