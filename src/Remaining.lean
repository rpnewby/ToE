import Mathlib
import CycleTable
import OmegaLaw
import SchurScalar

/-!
# Four remaining items: two exact cone stabilisers, the `[5]` commutant, the quartic Schur step

Everything below is proved in Lean (no `sorry`, no `native_decide`; finite checks by
`decide +kernel`). Nothing is adopted as a premise beyond the data of the cited modules
(σ is extra data, as in `CycleTable`).

## 1. `n = 3`, σ = [3] (`CycleTable.cdata_n3`): `Stab(K) = U(2) × ℤ₃`, the `ℤ₃` on one line

Here `ℂ³ = ℂ² ⊕ ℂ¹`: the two constraint lines `0, 1` and one remaining line `2` (in `OmegaLaw`,
`n = 4`, the split was `2 + 3`). The vertex method of `OmegaLaw` carries over with two used
vertices, the anti-diagonal relabellings `i + j ≡ 2` and `i + j ≡ 1` (mod 3), whose difference is
the frame vector `w₂` (`w3_decomp`).
* `uv3_cand`, `uv3_link` (kernel decisions), `vertex_image3`, `vertex_same3`, `stab_col3`: the
  column of a K-keeping unitary on line `2` is `ω^j e₂`.
* `stab_form3`, `act_form_K3`, `stab_iff3`, `stab_iff_into3`: **a unitary maps K onto
  (equivalently into) K iff it is block diagonal for `{0, 1} ⊔ {2}`, with any `U(2)` block on the
  constraint lines and `W₂₂ ∈ {1, ω, ω²}`.** On K it acts as the relabelling `A^j`. So the exact
  group is `U(2) × ℤ₃`, the `ℤ₃` acting on the single line `2`; it contains the scalar `ω · 1`
  of `cone_ω_n3` (`ω_form3`) and the `U(2)` of `cone_U2_n3`.

## 2. `n = 4`, σ = [4] (`CycleTable.cdata_n4c4`): `Stab(K) = U(2) × ℤ₂`

`ℂ⁴ = ℂ² ⊕ ℂ²`. Seven used vertices (`uv4`), candidates under `x ↦ x + σ²·x` (the kernel part,
`pair_sum4`), linking, `w₂ = P₁ - P₂ - P₃ + P₄`, `w₃ = P₆ - P₅`.
* `stab_iff4`, `stab_iff_into4`: **a unitary keeps K iff it is block diagonal for
  `{0, 1} ⊔ {2, 3}` with any `U(2)` on the constraint lines and `±1` on the other two.** On K it
  acts as the relabelling by `σ^{2j}`.
* `I_not_K`: `i · 1` does not keep K; `I_not_relabel`: it agrees with no independent relabelling
  of rows and columns; `I_ne_A`: in particular it is not `A = (σ × σ)⁎`. (These were "computed,
  not proved" in `CycleTable`.)

## 3. `n = 5`, σ = [5]: the commutant is `U(5) × U(5)`

An explicit ten-line frame `e5` for the native `J = polarJ`: on each diagonal orbit `j - i ≡ d`
the vector `(τσ)³δ - μ'(τσ)δ` (`μ'` the other root of `μ² + 5μ + 5`) is an eigenvector of `(τσ)²`
for `μ` (`uvec_eig`, from the quintic); its Gram data are integers (`dots5`, kernel decision)
combined with `μ₁ + μ₂ = -5`, `μ₁μ₂ = 5`. So the entries lie in `ℚ(√5)` up to the normalisation
`√(20 + 12μ' + 2μ'²)`.
* `frame5`, `hspan5`, `frame_freq`: the frame, its span, and its lines on the two frequencies.
* `comm_block`: `act W` commutes with `|τσ|` iff `W` is block diagonal by frequency.
* `blk`, `blk_mul`, `blk_inj`, `blk_unitary`, `block_blk`: `diag(W₁, W₂)`.
* `commutant_n5`: **`(W₁, W₂) ↦ act J (diag(W₁, W₂))` is an injective homomorphism, and the burden
  isometries commuting with `τσ` and fixing its kernel are exactly its values on
  `U(5) × U(5)`.**

## 4. The quartic Schur step (the evenness caveat of `NativeScalar`)

* `quartic_schur`: **every homogeneous quartic `φ ↦ B(φ, φ, φ, φ)` on `ℂ² × ℂ³ ≅ ℝ¹⁰`, with `B` any
  real 4-linear form, invariant under `S(U(2) × U(1)³)`, equals `Σ L_kl n_k n_l` in the four
  norms with `L` symmetric.** `quartic_schur_iff`: conversely every such expression is invariant.
* Method: transitivity (`NativeScalar.nat_transitive`, built from the doublet `SU(2)` and phase
  elements) moves `φ` to the real slice `a₀ eS + a₁ eD₀ + a₂ eD₁ + a₃ eD₂`, `a_k = √n_k`; the
  sign flips `a_k ↦ ±a_k` keep the norms, so averaging over the sixteen sign patterns kills every
  monomial with an odd exponent (`sgnSum_cases`, kernel decision over all 256 index words).
* Scope: the quartic is given by a 4-linear form. Every homogeneous quartic polynomial on `ℝ¹⁰`
  is of this form (polarisation), but that standard step is not formalised here.
-/

namespace ToE.Remaining

open scoped InnerProductSpace Matrix
open ToE.SpineJoin (E K toE)
open ToE.NativeComplex (act chiL Phi IsFrame Aσ Aσ_apply Tσ skew_Tσ polarJ ω3 act_mul act_one
  chi_act chi_e act_norm unitary_block act_apply)
open ToE.CycleTable (zE zE_apply inner_zE zT T_zE zdot ef Aσ_pt)

set_option linter.unusedSectionVars false

/-! ## Generic facts on vertices of K -/

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The completed registration (integer array) of a map `f`. -/
def vF (f : ι → ι) : ι × ι → ℤ := fun p => if f p.1 = p.2 then 1 else 0

/-- The relabelling by `τ` on integer arrays. -/
def zA (τ : Equiv.Perm ι) (v : ι × ι → ℤ) : ι × ι → ℤ := fun p => v (τ.symm p.1, τ.symm p.2)

theorem zE_zA (τ : Equiv.Perm ι) (v : ι × ι → ℤ) : zE (zA τ v) = Aσ τ (zE v) := by
  ext ⟨a, b⟩; simp [zA, Aσ_pt, zE_apply]

theorem zE_zA_iter (τ : Equiv.Perm ι) (j : ℕ) (v : ι × ι → ℤ) :
    zE ((zA τ)^[j] v) = (Aσ τ ^ j) (zE v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', zE_zA, ih, pow_succ', Module.End.mul_apply]

theorem zE_inj {u v : ι × ι → ℤ} (h : zE u = zE v) : u = v := by
  funext p
  have := congrArg (fun x : E ι => x p) h
  simp only [zE_apply] at this
  exact_mod_cast this

theorem zE_add (u v : ι × ι → ℤ) : zE (u + v) = zE u + zE v := by ext p; simp [zE_apply]

theorem zE_sub (u v : ι × ι → ℤ) : zE (u - v) = zE u - zE v := by ext p; simp [zE_apply]

theorem rowSum_zE (v : ι × ι → ℤ) (i : ι) :
    ToE.LawSelection.rowSum (zE v) i = ((∑ j, v (i, j) : ℤ) : ℝ) := by
  simp [ToE.LawSelection.rowSum, zE_apply]

theorem colSum_zE (v : ι × ι → ℤ) (j : ι) :
    ToE.LawSelection.colSum (zE v) j = ((∑ i, v (i, j) : ℤ) : ℝ) := by
  simp [ToE.LawSelection.colSum, zE_apply]

theorem zE_vF_K (f : ι → ι) (hr : ∀ i, ∑ j, vF f (i, j) = 1) (hc : ∀ j, ∑ i, vF f (i, j) = 1) :
    zE (vF f) ∈ K ι := by
  rw [ToE.LawSelection.K_eq]
  refine ⟨fun p => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [zE_apply, vF]; split_ifs <;> norm_num
  · rw [rowSum_zE, hr]; simp
  · rw [colSum_zE, hc]; simp

/-- A point of K with burden `n` (the burden of a vertex) has 0/1 weights. -/
theorem zero_one_of_K {y : E ι} (hy : y ∈ K ι) (hn : ⟪y, y⟫_ℝ = Fintype.card ι) :
    ∀ p, y p = 0 ∨ y p = 1 := by
  rw [ToE.LawSelection.K_eq] at hy
  obtain ⟨h0, hr, -⟩ := hy
  have hle : ∀ p : ι × ι, y p ≤ 1 := by
    rintro ⟨i, j⟩
    have := Finset.single_le_sum (f := fun j => y (i, j)) (fun j _ => h0 (i, j))
      (Finset.mem_univ j)
    have hri := hr i
    simp only [ToE.LawSelection.rowSum] at hri
    linarith
  have hsum : ∑ p : ι × ι, y p = Fintype.card ι := by
    rw [Fintype.sum_prod_type]
    simp only [show ∀ i, ∑ j, y (i, j) = 1 from hr]
    simp
  have hsq : ∑ p : ι × ι, y p * y p = Fintype.card ι := by
    rw [← hn, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  have hz : ∑ p : ι × ι, y p * (1 - y p) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, hsq, sub_self]
  intro p
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ =>
    mul_nonneg (h0 p) (sub_nonneg.2 (hle p)))).1 hz p (Finset.mem_univ p)
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- A 0/1 state whose rows each sum to one is the completed registration of a map. -/
theorem exists_vF {y : E ι} (h01 : ∀ p, y p = 0 ∨ y p = 1)
    (hr : ∀ i, ToE.LawSelection.rowSum y i = 1) : ∃ f : ι → ι, y = zE (vF f) := by
  have hex : ∀ i, ∃ j, y (i, j) = 1 := by
    intro i
    by_contra hno
    push Not at hno
    have : ∀ j, y (i, j) = 0 := fun j => (h01 (i, j)).resolve_right (hno j)
    have := hr i
    simp [ToE.LawSelection.rowSum, *] at this
  choose f hf using hex
  refine ⟨f, ?_⟩
  ext ⟨i, j⟩
  simp only [zE_apply, vF]
  split_ifs with h
  · rw [← h, hf]; simp
  · rcases h01 (i, j) with h' | h'
    · rw [h']; simp
    · exfalso
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => y (i, j))
        (Finset.subset_univ {f i, j})
        (fun k _ _ => by rcases h01 (i, k) with h | h <;> rw [h]; norm_num)
      rw [Finset.sum_pair h, hf, h'] at hpair
      have := hr i
      simp only [ToE.LawSelection.rowSum] at this
      linarith

/-- A vertex in K, read back: its columns sum to one. -/
theorem cols_of_K {f : ι → ι} (h : zE (vF f) ∈ K ι) : ∀ j, ∑ i, vF f (i, j) = 1 := by
  rw [ToE.LawSelection.K_eq] at h
  intro j
  have := h.2.2 j
  rw [colSum_zE] at this
  exact_mod_cast this

theorem Aσ_mem_K (τ : Equiv.Perm ι) {x : E ι} (hx : x ∈ K ι) : Aσ τ x ∈ K ι := by
  have : Aσ τ x = ToE.LawSelection.rl τ τ x := by
    ext p; rw [ToE.LawSelection.rl_apply]; rfl
  rw [this]; exact (ToE.LawSelection.rl_mem_K τ τ x).2 hx

theorem Aσ_pow_mem_K (τ : Equiv.Perm ι) (j : ℕ) {x : E ι} (hx : x ∈ K ι) :
    (Aσ τ ^ j) x ∈ K ι := by
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact Aσ_mem_K τ ih

end Generic

/-! ## Item 1. `n = 3`, σ = [3]: the exact stabiliser of K -/

section N3

open ToE.CycleTable (σ_n3 w_n3 N_n3 cdata_n3 act_ω_n3 U_n3)
open ToE.OmegaLaw (ω3_sum ω3_cube)

/-- The native complex structure, frame and relabelling for `n = 3`, σ = (0 1 2). -/
noncomputable abbrev J3 : E (Fin 3) →ₗ[ℝ] E (Fin 3) := polarJ (skew_Tσ σ_n3)
noncomputable abbrev e3 : Fin 3 → E (Fin 3) := ef w_n3 N_n3
noncomputable abbrev A3 : E (Fin 3) →ₗ[ℝ] E (Fin 3) := Aσ σ_n3

theorem frame3 : IsFrame J3 e3 := cdata_n3.frame

variable {W : Matrix (Fin 3) (Fin 3) ℂ}

theorem act_ω_pow3 (j : ℕ) :
    act J3 e3 ((ω3 • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ^ j) = A3 ^ j := by
  induction j with
  | zero => ext x; simp [act_one]
  | succ j ih =>
    refine LinearMap.ext fun x => ?_
    rw [pow_succ, pow_succ, Module.End.mul_apply, act_mul frame3, act_ω_n3, ih]

theorem ω_pow_smul_one3 (j : ℕ) :
    (ω3 • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ^ j = ω3 ^ j • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [smul_pow, one_pow]

theorem chi_A_pow3 (j : ℕ) (x : E (Fin 3)) :
    chiL J3 e3 ((A3 ^ j) x) = ω3 ^ j • chiL J3 e3 x := by
  rw [← act_ω_pow3, chi_act frame3, ω_pow_smul_one3, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem act_inner3 (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) (x y : E (Fin 3)) :
    ⟪act J3 e3 W x, act J3 e3 W y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (⟨act J3 e3 W, act_norm frame3 hW⟩ : E (Fin 3) →ₗᵢ[ℝ] E (Fin 3)).inner_map_map x y

theorem act_tau3 (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) (y : E (Fin 3)) :
    act J3 e3 W (Tσ σ_n3 y) = Tσ σ_n3 (act J3 e3 W y) := by
  have hc := ((U_n3 (act J3 e3 W)).2 ⟨W, hW, rfl⟩).2.1
  have := congrArg (fun F => F y) hc
  simpa [Module.End.mul_apply] using this

/-- The part of a state in `ker τσ`. -/
noncomputable def kp3 (x : E (Fin 3)) : E (Fin 3) := x - Phi J3 e3 (chiL J3 e3 x)

theorem kp3_act (W : Matrix (Fin 3) (Fin 3) ℂ) (x : E (Fin 3)) :
    kp3 (act J3 e3 W x) = kp3 x := by
  rw [kp3, kp3, chi_act frame3, act_apply]; abel

/-- `x + A x + A² x = 3 · (ker part of x)`. -/
theorem orbit_sum3 (x : E (Fin 3)) : x + A3 x + A3 (A3 x) = (3 : ℝ) • kp3 x := by
  have h1 : A3 x = (A3 ^ 1) x := by rw [pow_one]
  have h2 : A3 (A3 x) = (A3 ^ 2) x := by rw [sq, Module.End.mul_apply]
  rw [h2, h1, ← act_ω_pow3, ← act_ω_pow3, act_apply, act_apply, ω_pow_smul_one3,
    ω_pow_smul_one3, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, kp3, pow_one]
  have : Phi J3 e3 (ω3 • chiL J3 e3 x) + Phi J3 e3 (ω3 ^ 2 • chiL J3 e3 x) =
      -Phi J3 e3 (chiL J3 e3 x) := by
    rw [← map_add, ← add_smul, ω3_sum, neg_one_smul, map_neg]
  have e : x + (x - Phi J3 e3 (chiL J3 e3 x) + Phi J3 e3 (ω3 • chiL J3 e3 x)) +
      (x - Phi J3 e3 (chiL J3 e3 x) + Phi J3 e3 (ω3 ^ 2 • chiL J3 e3 x)) =
      (3 : ℝ) • x - (2 : ℝ) • Phi J3 e3 (chiL J3 e3 x) +
        (Phi J3 e3 (ω3 • chiL J3 e3 x) + Phi J3 e3 (ω3 ^ 2 • chiL J3 e3 x)) := by module
  rw [e, this]; module

/-- Orbit sum on integer arrays. -/
def osz3 (v : Fin 3 × Fin 3 → ℤ) : Fin 3 × Fin 3 → ℤ :=
  fun p => v p + zA σ_n3 v p + zA σ_n3 (zA σ_n3 v) p

theorem zE_osz3 (v : Fin 3 × Fin 3 → ℤ) :
    zE (osz3 v) = zE v + A3 (zE v) + A3 (A3 (zE v)) := by
  rw [← zE_zA, ← zE_zA, ← zE_add, ← zE_add]; rfl

/-- Two used vertices: the anti-diagonal relabellings `i + j ≡ 2` and `i + j ≡ 1` (mod 3). -/
def uv3 : Fin 2 → Fin 3 → Fin 3 := ![![2, 1, 0], ![1, 0, 2]]

theorem uv3_rows : ∀ m : Fin 2, ∀ i, ∑ j, vF (uv3 m) (i, j) = 1 := by decide +kernel
theorem uv3_cols : ∀ m : Fin 2, ∀ j, ∑ i, vF (uv3 m) (i, j) = 1 := by decide +kernel
theorem uv3_norm : ∀ m : Fin 2, zdot (vF (uv3 m)) (vF (uv3 m)) = 3 := by decide +kernel

/-- **Candidates (kernel decision)**: a vertex with the same orbit sum as a used vertex is that
vertex or one of its relabellings. -/
theorem uv3_cand : ∀ m : Fin 2, ∀ a b c : Fin 3, (∀ j, ∑ i, vF ![a, b, c] (i, j) = 1) →
    osz3 (vF ![a, b, c]) = osz3 (vF (uv3 m)) →
    vF ![a, b, c] = vF (uv3 m) ∨ vF ![a, b, c] = zA σ_n3 (vF (uv3 m)) ∨
      vF ![a, b, c] = zA σ_n3 (zA σ_n3 (vF (uv3 m))) := by
  decide +kernel

/-- **Linking (kernel decision).** -/
theorem uv3_link : ∀ j l : Fin 3,
    zdot ((zA σ_n3)^[j] (vF (uv3 0))) ((zA σ_n3)^[l] (vF (uv3 1))) =
      zdot (vF (uv3 0)) (vF (uv3 1)) →
    zdot ((zA σ_n3)^[j] (vF (uv3 0))) (zT σ_n3 ((zA σ_n3)^[l] (vF (uv3 1)))) =
      zdot (vF (uv3 0)) (zT σ_n3 (vF (uv3 1))) →
    j = l := by
  decide +kernel

/-- The frame vector `w₂` is the difference of the two used vertices. -/
theorem w3_decomp : w_n3 2 = vF (uv3 0) - vF (uv3 1) := by
  funext p; revert p; decide +kernel

noncomputable def P3 (m : Fin 2) : E (Fin 3) := zE (vF (uv3 m))

theorem P3_K (m : Fin 2) : P3 m ∈ K (Fin 3) := zE_vF_K _ (uv3_rows m) (uv3_cols m)

/-- **Each used vertex is moved by a K-keeping unitary to one of its relabellings.** -/
theorem vertex_image3 (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hK : ∀ x ∈ K (Fin 3), act J3 e3 W x ∈ K (Fin 3)) (m : Fin 2) :
    ∃ j : Fin 3, act J3 e3 W (P3 m) = (A3 ^ (j : ℕ)) (P3 m) := by
  set y := act J3 e3 W (P3 m) with hy
  have hyK : y ∈ K (Fin 3) := hK _ (P3_K m)
  have hn : ⟪y, y⟫_ℝ = Fintype.card (Fin 3) := by
    rw [hy, act_inner3 hW, P3, inner_zE, uv3_norm]; simp
  have h01 := zero_one_of_K hyK hn
  have hyK' := hyK
  rw [ToE.LawSelection.K_eq] at hyK'
  obtain ⟨f, hf⟩ := exists_vF h01 hyK'.2.1
  have hcol : ∀ j, ∑ i, vF f (i, j) = 1 := cols_of_K (hf ▸ hyK)
  have hos : osz3 (vF f) = osz3 (vF (uv3 m)) := by
    apply zE_inj
    rw [zE_osz3, zE_osz3, ← hf, orbit_sum3, orbit_sum3, hy, kp3_act]; rfl
  have hfv : vF f = vF ![f 0, f 1, f 2] := by
    congr 1; funext i; fin_cases i <;> rfl
  rw [hfv] at hcol hos hf
  rcases uv3_cand m _ _ _ hcol hos with h | h | h
  · exact ⟨0, by rw [hf, h]; simp [P3]⟩
  · exact ⟨1, by rw [hf, h, zE_zA]; simp [P3]⟩
  · refine ⟨2, ?_⟩
    rw [hf, h, zE_zA, zE_zA]
    simp [P3, sq, Module.End.mul_apply]

/-- **Both used vertices are moved by the same power of A.** -/
theorem vertex_same3 (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hK : ∀ x ∈ K (Fin 3), act J3 e3 W x ∈ K (Fin 3)) :
    ∃ j : Fin 3, ∀ m, act J3 e3 W (P3 m) = (A3 ^ (j : ℕ)) (P3 m) := by
  choose jj hj using vertex_image3 hW hK
  refine ⟨jj 0, fun m => ?_⟩
  fin_cases m
  · exact hj 0
  · have e1 : zdot ((zA σ_n3)^[jj 0] (vF (uv3 0))) ((zA σ_n3)^[jj 1] (vF (uv3 1))) =
        zdot (vF (uv3 0)) (vF (uv3 1)) := by
      have := act_inner3 hW (P3 0) (P3 1)
      rw [hj 0, hj 1, P3, P3, ← zE_zA_iter, ← zE_zA_iter, inner_zE, inner_zE] at this
      exact_mod_cast this
    have e2 : zdot ((zA σ_n3)^[jj 0] (vF (uv3 0))) (zT σ_n3 ((zA σ_n3)^[jj 1] (vF (uv3 1)))) =
        zdot (vF (uv3 0)) (zT σ_n3 (vF (uv3 1))) := by
      have := act_inner3 hW (P3 0) (Tσ σ_n3 (P3 1))
      rw [act_tau3 hW, hj 0, hj 1, P3, P3, ← zE_zA_iter, ← zE_zA_iter, T_zE, T_zE, inner_zE,
        inner_zE] at this
      exact_mod_cast this
    have := uv3_link _ _ e1 e2
    simp only [Fin.mk_one, Fin.isValue]
    rw [this]; exact hj 1

theorem chi_zE_w3 (l : Fin 3) :
    chiL J3 e3 (zE (w_n3 l)) = (Real.sqrt (N_n3 l)) • Pi.single l 1 := by
  have : zE (w_n3 l) = Real.sqrt (N_n3 l) • e3 l := by
    rw [e3, ef, smul_smul, mul_inv_cancel₀ (cdata_n3.sqrtN l), one_smul]
  rw [this, map_smul, chi_e frame3]

/-- A column of `W` from the action on one frame vector. -/
theorem col_of3 {j : ℕ} (l : Fin 3)
    (hl : act J3 e3 W (zE (w_n3 l)) = (A3 ^ j) (zE (w_n3 l))) :
    ∀ k, W k l = if k = l then ω3 ^ j else 0 := by
  have h := congrArg (chiL J3 e3) hl
  rw [chi_act frame3, chi_A_pow3, chi_zE_w3, Matrix.mulVec_smul, Matrix.mulVec_single_one] at h
  intro k
  have hk := congrFun h k
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul] at hk
  change ((Real.sqrt (N_n3 l) : ℝ) : ℂ) * W k l = _ at hk
  have hr : ((Real.sqrt (N_n3 l) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast cdata_n3.sqrtN l
  by_cases hkl : k = l
  · subst hkl
    simp only [Pi.single_eq_same, mul_one] at hk
    simp only [ite_true]
    exact mul_left_cancel₀ hr (by rw [hk]; ring)
  · simp only [Pi.single_eq_of_ne hkl, mul_zero] at hk
    simp only [hkl, ite_false]
    exact (mul_eq_zero.1 hk).resolve_left hr

/-- **The third column of a K-keeping unitary is a cube root of unity times `e₂`.** -/
theorem stab_col3 (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hK : ∀ x ∈ K (Fin 3), act J3 e3 W x ∈ K (Fin 3)) :
    ∃ j : Fin 3, ∀ k, W k 2 = if k = 2 then ω3 ^ (j : ℕ) else 0 := by
  obtain ⟨j, hj⟩ := vertex_same3 hW hK
  simp only [P3] at hj
  refine ⟨j, col_of3 2 ?_⟩
  rw [w3_decomp, zE_sub]; simp only [map_sub, hj]

/-- The form `U(2) × ℤ₃` at `n = 3`: block diagonal for `{0, 1} ⊔ {2}`, any block on the two
constraint lines, a cube root of unity on the remaining line. -/
def StabForm3 (W : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (∀ k, k ≠ 2 → W k 2 = 0 ∧ W 2 k = 0) ∧ ∃ j : Fin 3, W 2 2 = ω3 ^ (j : ℕ)

/-- **Forward: every K-keeping unitary has the form `U(2) × ℤ₃`.** -/
theorem stab_form3 (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (hK : ∀ x ∈ K (Fin 3), act J3 e3 W x ∈ K (Fin 3)) : StabForm3 W := by
  obtain ⟨j, hj⟩ := stab_col3 hW hK
  have hrow : ∀ k ∈ ({0, 1} : Finset (Fin 3)), ∀ l ∉ ({0, 1} : Finset (Fin 3)), W k l = 0 := by
    intro k hk l hl
    have hl2 : l = 2 := by fin_cases l <;> simp_all
    subst hl2
    rw [hj k]
    have : k ≠ 2 := by rintro rfl; simp at hk
    simp [this]
  have hcol := unitary_block hW _ hrow
  refine ⟨fun k hk => ⟨by rw [hj k]; simp [hk], hcol k (by fin_cases k <;> simp_all) 2
    (by simp)⟩, j, by rw [hj 2]; simp⟩

theorem A3_cube : A3 ^ 3 = 1 := by
  rw [← act_ω_pow3, ω_pow_smul_one3, ω3_cube, one_smul]
  ext x; simp [act_one]

/-- **Converse: on K a unitary of the form `U(2) × ℤ₃` acts as the relabelling `A^j`.** -/
theorem act_form_K3 (hF : StabForm3 W) :
    ∃ j : ℕ, ∀ x ∈ K (Fin 3), act J3 e3 W x = (A3 ^ j) x := by
  obtain ⟨hb, j, hj⟩ := hF
  refine ⟨j, fun x hx => ?_⟩
  rw [ToE.LawSelection.K_eq] at hx
  have h0 : chiL J3 e3 x 0 = 0 := cdata_n3.chi_rows (s := 1) hx.2.1
  have h1 : chiL J3 e3 x 1 = 0 := cdata_n3.chi_cols (s := 1) hx.2.2
  have hv : W *ᵥ chiL J3 e3 x = ω3 ^ (j : ℕ) • chiL J3 e3 x := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, h0, h1,
      mul_zero, zero_add]
    fin_cases k
    · simp [(hb 0 (by decide)).1, h0]
    · simp [(hb 1 (by decide)).1, h1]
    · simp [hj]
  rw [← act_ω_pow3, act_apply, act_apply, hv, ω_pow_smul_one3, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- **`Stab(K) = U(2) × ℤ₃` at `n = 3`, σ = [3]** (proved): a unitary maps K onto K iff it is
block diagonal for `{0, 1} ⊔ {2}` with any `U(2)` block on the two constraint lines and a cube
root of unity on the third line. -/
theorem stab_iff3 (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    act J3 e3 W '' K (Fin 3) = K (Fin 3) ↔ StabForm3 W := by
  constructor
  · intro h
    exact stab_form3 hW fun x hx => h ▸ ⟨x, hx, rfl⟩
  · intro hF
    obtain ⟨j, hj⟩ := act_form_K3 hF
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [hj x hx]; exact Aσ_pow_mem_K σ_n3 j hx
    · intro hy
      refine ⟨(A3 ^ (2 * j)) y, Aσ_pow_mem_K σ_n3 _ hy, ?_⟩
      rw [hj _ (Aσ_pow_mem_K σ_n3 _ hy), ← Module.End.mul_apply, ← pow_add,
        show j + 2 * j = 3 * j by ring, pow_mul, A3_cube, one_pow, Module.End.one_apply]

/-- Mapping K into K already suffices. -/
theorem stab_iff_into3 (hW : W ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    (∀ x ∈ K (Fin 3), act J3 e3 W x ∈ K (Fin 3)) ↔ act J3 e3 W '' K (Fin 3) = K (Fin 3) :=
  ⟨fun h => (stab_iff3 hW).2 (stab_form3 hW h), fun h x hx => h ▸ ⟨x, hx, rfl⟩⟩

theorem ω_form3 : StabForm3 (ω3 • (1 : Matrix (Fin 3) (Fin 3) ℂ)) :=
  ⟨fun k hk => by simp [hk, Ne.symm hk], 1, by simp⟩

end N3

/-! ## Item 2. `n = 4`, σ = [4]: the exact stabiliser of K -/

section N4C4

open ToE.CycleTable (σ_n4c4 w_n4c4 N_n4c4 cdata_n4c4 act_neg_n4c4 U_n4c4)

noncomputable abbrev J4c : E (Fin 4) →ₗ[ℝ] E (Fin 4) := polarJ (skew_Tσ σ_n4c4)
noncomputable abbrev e4c : Fin 4 → E (Fin 4) := ef w_n4c4 N_n4c4
/-- `σ²`, the square of the four-cycle. -/
def τ4 : Equiv.Perm (Fin 4) := σ_n4c4 * σ_n4c4
/-- The relabelling by `σ²` (it is `act (-1)`). -/
noncomputable abbrev B4 : E (Fin 4) →ₗ[ℝ] E (Fin 4) := Aσ τ4

theorem frame4c : IsFrame J4c e4c := cdata_n4c4.frame

variable {W : Matrix (Fin 4) (Fin 4) ℂ}

theorem act_neg_pow (j : ℕ) :
    act J4c e4c (((-1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ^ j) = B4 ^ j := by
  induction j with
  | zero => ext x; simp [act_one]
  | succ j ih =>
    refine LinearMap.ext fun x => ?_
    rw [pow_succ, pow_succ, Module.End.mul_apply, act_mul frame4c, act_neg_n4c4, ih]; rfl

theorem neg_pow_smul_one (j : ℕ) :
    ((-1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ^ j = (-1 : ℂ) ^ j • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [smul_pow, one_pow]

theorem chi_B_pow (j : ℕ) (x : E (Fin 4)) :
    chiL J4c e4c ((B4 ^ j) x) = (-1 : ℂ) ^ j • chiL J4c e4c x := by
  rw [← act_neg_pow, chi_act frame4c, neg_pow_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem act_inner4c (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ) (x y : E (Fin 4)) :
    ⟪act J4c e4c W x, act J4c e4c W y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (⟨act J4c e4c W, act_norm frame4c hW⟩ : E (Fin 4) →ₗᵢ[ℝ] E (Fin 4)).inner_map_map x y

theorem act_tau4c (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ) (y : E (Fin 4)) :
    act J4c e4c W (Tσ σ_n4c4 y) = Tσ σ_n4c4 (act J4c e4c W y) := by
  have hc := ((U_n4c4 (act J4c e4c W)).2 ⟨W, hW, rfl⟩).2.1
  have := congrArg (fun F => F y) hc
  simpa [Module.End.mul_apply] using this

noncomputable def kp4 (x : E (Fin 4)) : E (Fin 4) := x - Phi J4c e4c (chiL J4c e4c x)

theorem kp4_act (W : Matrix (Fin 4) (Fin 4) ℂ) (x : E (Fin 4)) :
    kp4 (act J4c e4c W x) = kp4 x := by
  rw [kp4, kp4, chi_act frame4c, act_apply]; abel

/-- `x + σ²·x = 2 · (ker part of x)`. -/
theorem pair_sum4 (x : E (Fin 4)) : x + B4 x = (2 : ℝ) • kp4 x := by
  have h1 : B4 x = (B4 ^ 1) x := by rw [pow_one]
  rw [h1, ← act_neg_pow, act_apply, neg_pow_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    pow_one, neg_one_smul, map_neg, kp4]
  module

def osz4 (v : Fin 4 × Fin 4 → ℤ) : Fin 4 × Fin 4 → ℤ := fun p => v p + zA τ4 v p

theorem zE_osz4 (v : Fin 4 × Fin 4 → ℤ) : zE (osz4 v) = zE v + B4 (zE v) := by
  rw [← zE_zA, ← zE_add]; rfl

/-- Seven used vertices. -/
def uv4 : Fin 7 → Fin 4 → Fin 4 := ![![0, 2, 3, 1], ![0, 1, 3, 2], ![1, 0, 2, 3], ![0, 2, 1, 3],
  ![3, 1, 2, 0], ![2, 3, 1, 0], ![3, 2, 0, 1]]

theorem uv4_rows : ∀ m : Fin 7, ∀ i, ∑ j, vF (uv4 m) (i, j) = 1 := by decide +kernel
theorem uv4_cols : ∀ m : Fin 7, ∀ j, ∑ i, vF (uv4 m) (i, j) = 1 := by decide +kernel
theorem uv4_norm : ∀ m : Fin 7, zdot (vF (uv4 m)) (vF (uv4 m)) = 4 := by decide +kernel

/-- **Candidates (kernel decision)**: a vertex with the same `x + σ²x` as a used vertex is that
vertex or its relabelling by `σ²`. -/
theorem uv4_cand : ∀ m : Fin 7, ∀ a b c d : Fin 4, (∀ j, ∑ i, vF ![a, b, c, d] (i, j) = 1) →
    osz4 (vF ![a, b, c, d]) = osz4 (vF (uv4 m)) →
    vF ![a, b, c, d] = vF (uv4 m) ∨ vF ![a, b, c, d] = zA τ4 (vF (uv4 m)) := by
  decide +kernel

/-- **Linking (kernel decision).** -/
theorem uv4_link : ∀ m : Fin 7, m ≠ 0 → ∀ j l : Fin 2,
    zdot ((zA τ4)^[j] (vF (uv4 0))) ((zA τ4)^[l] (vF (uv4 m))) = zdot (vF (uv4 0)) (vF (uv4 m)) →
    zdot ((zA τ4)^[j] (vF (uv4 0))) (zT σ_n4c4 ((zA τ4)^[l] (vF (uv4 m)))) =
      zdot (vF (uv4 0)) (zT σ_n4c4 (vF (uv4 m))) →
    j = l := by
  decide +kernel

theorem w4_decomp : w_n4c4 2 = vF (uv4 1) - vF (uv4 2) - vF (uv4 3) + vF (uv4 4) ∧
    w_n4c4 3 = vF (uv4 6) - vF (uv4 5) := by
  refine ⟨?_, ?_⟩ <;> funext p <;> revert p <;> decide +kernel

noncomputable def P4 (m : Fin 7) : E (Fin 4) := zE (vF (uv4 m))

theorem P4_K (m : Fin 7) : P4 m ∈ K (Fin 4) := zE_vF_K _ (uv4_rows m) (uv4_cols m)

theorem vertex_image4 (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    (hK : ∀ x ∈ K (Fin 4), act J4c e4c W x ∈ K (Fin 4)) (m : Fin 7) :
    ∃ j : Fin 2, act J4c e4c W (P4 m) = (B4 ^ (j : ℕ)) (P4 m) := by
  set y := act J4c e4c W (P4 m) with hy
  have hyK : y ∈ K (Fin 4) := hK _ (P4_K m)
  have hn : ⟪y, y⟫_ℝ = Fintype.card (Fin 4) := by
    rw [hy, act_inner4c hW, P4, inner_zE, uv4_norm]; simp
  have h01 := zero_one_of_K hyK hn
  have hyK' := hyK
  rw [ToE.LawSelection.K_eq] at hyK'
  obtain ⟨f, hf⟩ := exists_vF h01 hyK'.2.1
  have hcol : ∀ j, ∑ i, vF f (i, j) = 1 := cols_of_K (hf ▸ hyK)
  have hos : osz4 (vF f) = osz4 (vF (uv4 m)) := by
    apply zE_inj
    rw [zE_osz4, zE_osz4, ← hf, pair_sum4, pair_sum4, hy, kp4_act]; rfl
  have hfv : vF f = vF ![f 0, f 1, f 2, f 3] := by
    congr 1; funext i; fin_cases i <;> rfl
  rw [hfv] at hcol hos hf
  rcases uv4_cand m _ _ _ _ hcol hos with h | h
  · exact ⟨0, by rw [hf, h]; simp [P4]⟩
  · exact ⟨1, by rw [hf, h, zE_zA]; simp [P4]⟩

theorem vertex_same4 (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    (hK : ∀ x ∈ K (Fin 4), act J4c e4c W x ∈ K (Fin 4)) :
    ∃ j : Fin 2, ∀ m, act J4c e4c W (P4 m) = (B4 ^ (j : ℕ)) (P4 m) := by
  choose jj hj using vertex_image4 hW hK
  refine ⟨jj 0, fun m => ?_⟩
  by_cases hm : m = 0
  · rw [hm]; exact hj 0
  · have e1 : zdot ((zA τ4)^[jj 0] (vF (uv4 0))) ((zA τ4)^[jj m] (vF (uv4 m))) =
        zdot (vF (uv4 0)) (vF (uv4 m)) := by
      have := act_inner4c hW (P4 0) (P4 m)
      rw [hj 0, hj m, P4, P4, ← zE_zA_iter, ← zE_zA_iter, inner_zE, inner_zE] at this
      exact_mod_cast this
    have e2 : zdot ((zA τ4)^[jj 0] (vF (uv4 0))) (zT σ_n4c4 ((zA τ4)^[jj m] (vF (uv4 m)))) =
        zdot (vF (uv4 0)) (zT σ_n4c4 (vF (uv4 m))) := by
      have := act_inner4c hW (P4 0) (Tσ σ_n4c4 (P4 m))
      rw [act_tau4c hW, hj 0, hj m, P4, P4, ← zE_zA_iter, ← zE_zA_iter, T_zE, T_zE, inner_zE,
        inner_zE] at this
      exact_mod_cast this
    rw [uv4_link m hm _ _ e1 e2]
    exact hj m

theorem chi_zE_w4 (l : Fin 4) :
    chiL J4c e4c (zE (w_n4c4 l)) = (Real.sqrt (N_n4c4 l)) • Pi.single l 1 := by
  have : zE (w_n4c4 l) = Real.sqrt (N_n4c4 l) • e4c l := by
    rw [e4c, ef, smul_smul, mul_inv_cancel₀ (cdata_n4c4.sqrtN l), one_smul]
  rw [this, map_smul, chi_e frame4c]

theorem col_of4 {j : ℕ} (l : Fin 4)
    (hl : act J4c e4c W (zE (w_n4c4 l)) = (B4 ^ j) (zE (w_n4c4 l))) :
    ∀ k, W k l = if k = l then (-1 : ℂ) ^ j else 0 := by
  have h := congrArg (chiL J4c e4c) hl
  rw [chi_act frame4c, chi_B_pow, chi_zE_w4, Matrix.mulVec_smul, Matrix.mulVec_single_one] at h
  intro k
  have hk := congrFun h k
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul] at hk
  change ((Real.sqrt (N_n4c4 l) : ℝ) : ℂ) * W k l = _ at hk
  have hr : ((Real.sqrt (N_n4c4 l) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast cdata_n4c4.sqrtN l
  by_cases hkl : k = l
  · subst hkl
    simp only [Pi.single_eq_same, mul_one] at hk
    simp only [ite_true]
    exact mul_left_cancel₀ hr (by rw [hk]; ring)
  · simp only [Pi.single_eq_of_ne hkl, mul_zero] at hk
    simp only [hkl, ite_false]
    exact (mul_eq_zero.1 hk).resolve_left hr

theorem stab_cols4 (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    (hK : ∀ x ∈ K (Fin 4), act J4c e4c W x ∈ K (Fin 4)) :
    ∃ j : Fin 2, ∀ l : Fin 4, l ≠ 0 → l ≠ 1 → ∀ k,
      W k l = if k = l then (-1 : ℂ) ^ (j : ℕ) else 0 := by
  obtain ⟨j, hj⟩ := vertex_same4 hW hK
  simp only [P4] at hj
  obtain ⟨d2, d3⟩ := w4_decomp
  have h2 : act J4c e4c W (zE (w_n4c4 2)) = (B4 ^ (j : ℕ)) (zE (w_n4c4 2)) := by
    rw [d2, zE_add, zE_sub, zE_sub]; simp only [map_sub, map_add, hj]
  have h3 : act J4c e4c W (zE (w_n4c4 3)) = (B4 ^ (j : ℕ)) (zE (w_n4c4 3)) := by
    rw [d3, zE_sub]; simp only [map_sub, hj]
  refine ⟨j, fun l h0 h1 => col_of4 l ?_⟩
  fin_cases l
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact h2
  · exact h3

/-- The form `U(2) × ℤ₂` at `n = 4`, σ = [4]: block diagonal for `{0, 1} ⊔ {2, 3}`, any block on
the two constraint lines, `±1` times the identity on the other two lines. -/
def StabForm4 (W : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  (∀ k l, (k = 0 ∨ k = 1) → l ≠ 0 → l ≠ 1 → W k l = 0 ∧ W l k = 0) ∧
    ∃ j : Fin 2, ∀ k l, k ≠ 0 → k ≠ 1 → l ≠ 0 → l ≠ 1 →
      W k l = if k = l then (-1 : ℂ) ^ (j : ℕ) else 0

theorem stab_form4 (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ)
    (hK : ∀ x ∈ K (Fin 4), act J4c e4c W x ∈ K (Fin 4)) : StabForm4 W := by
  obtain ⟨j, hj⟩ := stab_cols4 hW hK
  have hrow : ∀ k ∈ ({0, 1} : Finset (Fin 4)), ∀ l ∉ ({0, 1} : Finset (Fin 4)), W k l = 0 := by
    intro k hk l hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
    rw [hj l hl.1 hl.2 k]
    have : k ≠ l := by rintro rfl; rcases hk with rfl | rfl <;> simp_all
    simp [this]
  have hcol := unitary_block hW _ hrow
  refine ⟨fun k l hk h0 h1 => ⟨hrow k (by simpa using hk) l (by simp [h0, h1]),
    hcol k (by simpa using hk) l (by simp [h0, h1])⟩, j, fun k l _ _ h0 h1 => hj l h0 h1 k⟩

theorem B4_sq : B4 ^ 2 = 1 := by
  rw [← act_neg_pow, neg_pow_smul_one]
  ext x; simp [act_one]

theorem act_form_K4 (hF : StabForm4 W) :
    ∃ j : ℕ, ∀ x ∈ K (Fin 4), act J4c e4c W x = (B4 ^ j) x := by
  obtain ⟨hb, j, hj⟩ := hF
  refine ⟨j, fun x hx => ?_⟩
  rw [ToE.LawSelection.K_eq] at hx
  have h0 : chiL J4c e4c x 0 = 0 := cdata_n4c4.chi_rows (s := 1) hx.2.1
  have h1 : chiL J4c e4c x 1 = 0 := cdata_n4c4.chi_cols (s := 1) hx.2.2
  have Wf : ∀ k l, (l = 2 ∨ l = 3) → W k l = if k = l then (-1 : ℂ) ^ (j : ℕ) else 0 := by
    intro k l hl
    have hl0 : l ≠ 0 := by rcases hl with rfl | rfl <;> decide
    have hl1 : l ≠ 1 := by rcases hl with rfl | rfl <;> decide
    by_cases hk : k = 0 ∨ k = 1
    · rw [(hb k l hk hl0 hl1).1]
      have : k ≠ l := by rintro rfl; rcases hk with rfl | rfl <;> simp_all
      simp [this]
    · push Not at hk; exact hj k l hk.1 hk.2 hl0 hl1
  have hv : W *ᵥ chiL J4c e4c x = (-1 : ℂ) ^ (j : ℕ) • chiL J4c e4c x := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, h0, h1,
      mul_zero, zero_add, Wf k 2 (by simp), Wf k 3 (by simp)]
    fin_cases k <;> simp [h0, h1]
  rw [← act_neg_pow, act_apply, act_apply, hv, neg_pow_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- **`Stab(K) = U(2) × ℤ₂` at `n = 4`, σ = [4]** (proved). -/
theorem stab_iff4 (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    act J4c e4c W '' K (Fin 4) = K (Fin 4) ↔ StabForm4 W := by
  constructor
  · intro h
    exact stab_form4 hW fun x hx => h ▸ ⟨x, hx, rfl⟩
  · intro hF
    obtain ⟨j, hj⟩ := act_form_K4 hF
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [hj x hx]; exact Aσ_pow_mem_K τ4 j hx
    · intro hy
      refine ⟨(B4 ^ j) y, Aσ_pow_mem_K τ4 _ hy, ?_⟩
      rw [hj _ (Aσ_pow_mem_K τ4 _ hy), ← Module.End.mul_apply, ← pow_add, ← two_mul, pow_mul,
        B4_sq, one_pow, Module.End.one_apply]

theorem stab_iff_into4 (hW : W ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    (∀ x ∈ K (Fin 4), act J4c e4c W x ∈ K (Fin 4)) ↔ act J4c e4c W '' K (Fin 4) = K (Fin 4) :=
  ⟨fun h => (stab_iff4 hW).2 (stab_form4 hW h), fun h x hx => h ▸ ⟨x, hx, rfl⟩⟩

theorem I_unitary : Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
  ToE.CycleTable.scalar_unitary _ (by simp)

/-- **`i · 1` does not keep K** (proved): it is not of the form `U(2) × ℤ₂`, since `i ≠ ±1`. -/
theorem I_not_K : ¬ ∀ x ∈ K (Fin 4), act J4c e4c (Complex.I • 1) x ∈ K (Fin 4) := by
  intro h
  obtain ⟨-, j, hj⟩ := stab_form4 I_unitary h
  have := hj 2 2 (by decide) (by decide) (by decide) (by decide)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ite_true] at this
  fin_cases j <;>
  · have h' := congrArg Complex.im this
    simp at h'

/-- **`i · 1` is not a relabelling** (proved): no independent relabelling of rows and columns,
in particular not `A = (σ × σ)⁎`, agrees with it, since every relabelling keeps K. -/
theorem I_not_relabel (π ρ : Equiv.Perm (Fin 4)) :
    ¬ ∀ x, act J4c e4c (Complex.I • 1) x = ToE.LawSelection.rl π ρ x := by
  intro h
  exact I_not_K fun x hx => by rw [h]; exact (ToE.LawSelection.rl_mem_K π ρ x).2 hx

theorem I_ne_A : act J4c e4c (Complex.I • 1) ≠ Aσ σ_n4c4 := by
  intro h
  exact I_not_K fun x hx => by rw [h]; exact Aσ_mem_K σ_n4c4 hx

end N4C4

/-! ## Item 3. `n = 5`, σ = [5]: the commutant is `U(5) × U(5)` -/

section N5

open ToE.CycleTable (σ_n5 μ₁ μ₂ two_freq_n5 finrank_n5 quintic_div10 σ_n5_pow sqrt5_sq)
open ToE.NativeComplex (spec fc fc_eigen cs cs_skew cs_mem_range cs_ker cs_comm cs_comm_T T_fc
  absT polar_decomp commutant_iff gInv isCS_gInv frame_unitary span_of_finrank chi_Phi Phi_apply
  mem_spec)

noncomputable abbrev J5 : E (Fin 5) →ₗ[ℝ] E (Fin 5) := polarJ (skew_Tσ σ_n5)
noncomputable abbrev Ab5 : E (Fin 5) →ₗ[ℝ] E (Fin 5) := absT (skew_Tσ σ_n5)

/-- The unit array at `(0, d)`; the five σ × σ orbits are the diagonals `j - i ≡ d`. -/
def δ5 (d : Fin 5) : Fin 5 × Fin 5 → ℤ := fun p => if p = (0, d) then 1 else 0

/-- `(τσ)^k δ_d` on integer arrays. -/
def it5 (k : ℕ) (d : Fin 5) : Fin 5 × Fin 5 → ℤ := (zT σ_n5)^[k] (δ5 d)

/-- **Integer Gram data (kernel decision).** -/
theorem dots5 : ∀ d e : Fin 5,
    zdot (it5 1 d) (it5 1 e) = (if d = e then 2 else 0) ∧
    zdot (it5 1 d) (it5 3 e) = (if d = e then -6 else 0) ∧
    zdot (it5 3 d) (it5 1 e) = (if d = e then -6 else 0) ∧
    zdot (it5 3 d) (it5 3 e) = (if d = e then 20 else 0) ∧
    zdot (it5 1 d) (it5 2 e) = 0 ∧ zdot (it5 1 d) (it5 4 e) = 0 ∧
    zdot (it5 3 d) (it5 2 e) = 0 ∧ zdot (it5 3 d) (it5 4 e) = 0 := by
  decide +kernel

noncomputable def X5 (k : ℕ) (d : Fin 5) : E (Fin 5) := zE (it5 k d)

theorem T_X5 (k : ℕ) (d : Fin 5) : Tσ σ_n5 (X5 k d) = X5 (k + 1) d := by
  rw [X5, X5, T_zE, it5, it5, Function.iterate_succ_apply']

theorem quint_X5 (d : Fin 5) : X5 5 d + (5 : ℝ) • X5 3 d + (5 : ℝ) • X5 1 d = 0 := by
  have := congrArg (fun F => F (X5 0 d)) (quintic_div10 σ_n5 σ_n5_pow)
  simpa only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, T_X5, Nat.reduceAdd] using this

/-- `(τσ)³ δ - μ' (τσ) δ`: an eigenvector of `(τσ)²` for the other root `μ`. -/
noncomputable def uvec (p : ℝ) (d : Fin 5) : E (Fin 5) := X5 3 d - p • X5 1 d

theorem uvec_eig {μ p : ℝ} (hs : μ + p = -5) (hp : μ * p = 5) (d : Fin 5) :
    Tσ σ_n5 (Tσ σ_n5 (uvec p d)) = μ • uvec p d := by
  simp only [uvec, map_sub, map_smul, T_X5, Nat.reduceAdd]
  have hq := quint_X5 d
  linear_combination (norm := module) hq - hs • X5 3 d + hp • X5 1 d

theorem inner_uvec (p p' : ℝ) (d e : Fin 5) :
    ⟪uvec p d, uvec p' e⟫_ℝ = if d = e then 20 + 6 * p + 6 * p' + 2 * p * p' else 0 := by
  obtain ⟨h11, h13, h31, h33, -, -, -, -⟩ := dots5 d e
  simp only [uvec, X5, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, inner_zE, h11, h13, h31, h33]
  split_ifs <;> push_cast <;> ring

theorem inner_uvec_T (p p' : ℝ) (d e : Fin 5) :
    ⟪uvec p d, Tσ σ_n5 (uvec p' e)⟫_ℝ = 0 := by
  obtain ⟨-, -, -, -, h12, h14, h32, h34⟩ := dots5 d e
  simp only [uvec, map_sub, map_smul, T_X5, Nat.reduceAdd]
  simp only [X5, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_zE, h12, h14, h32, h34]
  simp

theorem μsum : μ₁ + μ₂ = -5 := by unfold μ₁ μ₂; ring

theorem μprod : μ₁ * μ₂ = 5 := by unfold μ₁ μ₂; linear_combination (-1 / 4 : ℝ) * sqrt5_sq

/-- Frame lines: `inl d` on the frequency `μ₁`, `inr d` on `μ₂`, site `d`. -/
noncomputable def fq : Fin 5 ⊕ Fin 5 → ℝ := Sum.elim (fun _ => μ₁) (fun _ => μ₂)
noncomputable def pt : Fin 5 ⊕ Fin 5 → ℝ := Sum.elim (fun _ => μ₂) (fun _ => μ₁)
def st : Fin 5 ⊕ Fin 5 → Fin 5 := Sum.elim id id

theorem fq_pt_sum (c : Fin 5 ⊕ Fin 5) : fq c + pt c = -5 := by
  rcases c with d | d <;> simp [fq, pt, μsum]; linarith [μsum]

theorem fq_pt_prod (c : Fin 5 ⊕ Fin 5) : fq c * pt c = 5 := by
  rcases c with d | d <;> simp [fq, pt, μprod]; linarith [μprod]

noncomputable def nrm (c : Fin 5 ⊕ Fin 5) : ℝ := 20 + 12 * pt c + 2 * pt c ^ 2

theorem nrm_pos (c : Fin 5 ⊕ Fin 5) : 0 < nrm c := by
  unfold nrm; nlinarith [sq_nonneg (pt c + 3)]

theorem sqrt_nrm (c : Fin 5 ⊕ Fin 5) :
    (Real.sqrt (nrm c))⁻¹ * ((Real.sqrt (nrm c))⁻¹ * nrm c) = 1 := by
  have h := Real.mul_self_sqrt (nrm_pos c).le
  have h0 : Real.sqrt (nrm c) ≠ 0 := (Real.sqrt_pos.2 (nrm_pos c)).ne'
  field_simp
  linarith

/-- The normalised frame vector. -/
noncomputable def ev (c : Fin 5 ⊕ Fin 5) : E (Fin 5) := (Real.sqrt (nrm c))⁻¹ • uvec (pt c) (st c)

/-- Index `Fin 10 ≃ Fin 5 ⊕ Fin 5`. -/
def idx : Fin 10 ≃ Fin 5 ⊕ Fin 5 := (finSumFinEquiv : Fin 5 ⊕ Fin 5 ≃ Fin (5 + 5)).symm

noncomputable def e5 (k : Fin 10) : E (Fin 5) := ev (idx k)

theorem ev_eig (c : Fin 5 ⊕ Fin 5) : Tσ σ_n5 (Tσ σ_n5 (ev c)) = fq c • ev c := by
  rw [ev, map_smul, map_smul, uvec_eig (fq_pt_sum c) (fq_pt_prod c), smul_comm]

theorem fq_mem (c : Fin 5 ⊕ Fin 5) : fq c ∈ spec (skew_Tσ σ_n5) := by
  rcases c with d | d
  · exact two_freq_n5.1
  · exact two_freq_n5.2.1

theorem fq_ne (c : Fin 5 ⊕ Fin 5) : fq c ≠ 0 := by
  rcases c with d | d
  · exact two_freq_n5.2.2.2.1
  · exact two_freq_n5.2.2.2.2.1

/-- The frame lines lie in the two frequency eigenspaces: `(τσ)² e = μ₁ e` on the first five,
`μ₂ e` on the last five. -/
theorem frame_freq (k : Fin 10) :
    (Tσ σ_n5 * Tσ σ_n5) (e5 k) = fq (idx k) • e5 k := ev_eig _

theorem J5_ev (c : Fin 5 ⊕ Fin 5) : J5 (ev c) = gInv (fq c) • Tσ σ_n5 (ev c) := by
  show (Tσ σ_n5 * fc (skew_Tσ σ_n5) gInv) (ev c) = _
  rw [Module.End.mul_apply, fc_eigen _ _ (by rw [Module.End.mul_apply]; exact ev_eig c)
    (fq_mem c), map_smul]

theorem J5_T : J5 * Tσ σ_n5 = Tσ σ_n5 * J5 := cs_comm_T _ _

theorem J5_jj (c : Fin 5 ⊕ Fin 5) : J5 (J5 (ev c)) = -ev c := by
  have hc : J5 (Tσ σ_n5 (ev c)) = Tσ σ_n5 (J5 (ev c)) := by
    rw [← Module.End.mul_apply, J5_T, Module.End.mul_apply]
  rw [J5_ev, map_smul, hc, J5_ev, map_smul, ev_eig, smul_smul, smul_smul]
  have := isCS_gInv (skew_Tσ σ_n5) (fq c) (fq_mem c) (fq_ne c)
  rw [show gInv (fq c) * gInv (fq c) * fq c = -1 by linear_combination this, neg_one_smul]

theorem cross (c c' : Fin 5 ⊕ Fin 5) (hs : st c = st c') (hne : c ≠ c') :
    20 + 6 * pt c + 6 * pt c' + 2 * pt c * pt c' = 0 := by
  rcases c with d | d <;> rcases c' with e | e <;> simp only [st, pt, Sum.elim_inl, Sum.elim_inr,
    id, ne_eq, Sum.inl.injEq, Sum.inr.injEq] at hs hne ⊢
  · exact absurd hs hne
  · linear_combination 6 * μsum + 2 * μprod
  · linear_combination 6 * μsum + 2 * μprod
  · exact absurd hs hne

theorem ev_orth (c c' : Fin 5 ⊕ Fin 5) : ⟪ev c, ev c'⟫_ℝ = if c = c' then 1 else 0 := by
  rw [ev, ev, real_inner_smul_left, real_inner_smul_right, inner_uvec]
  by_cases hcc : c = c'
  · subst hcc
    simp only [↓reduceIte]
    rw [show 20 + 6 * pt c + 6 * pt c + 2 * pt c * pt c = nrm c by unfold nrm; ring, sqrt_nrm]
  · by_cases hs : st c = st c'
    · simp only [hcc, hs, ↓reduceIte]
      rw [cross c c' hs hcc]; simp
    · simp [hcc, hs]

theorem ev_orthJ (c c' : Fin 5 ⊕ Fin 5) : ⟪ev c, J5 (ev c')⟫_ℝ = 0 := by
  rw [J5_ev, ev, ev, map_smul, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_left, inner_uvec_T]
  simp

/-- **The frame**: ten complex lines, five per frequency, for the native `J`. -/
theorem frame5 : IsFrame J5 e5 where
  skew := cs_skew _ _
  jj k := J5_jj _
  orth k l := by
    rw [e5, e5, ev_orth]
    simp only [idx.injective.eq_iff]
  orthJ k l := ev_orthJ _ _

theorem range_J5 : LinearMap.range J5 = LinearMap.range (Tσ σ_n5) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩; exact cs_mem_range (skew_Tσ σ_n5) gInv x
  · rintro _ ⟨x, rfl⟩
    exact ⟨Ab5 x, by rw [← Module.End.mul_apply, polar_decomp]⟩

theorem hspan5 (x : E (Fin 5)) : J5 (x - Phi J5 e5 (chiL J5 e5 x)) = 0 :=
  span_of_finrank frame5 (by rw [range_J5, finrank_n5]) x

theorem Ab_J : Ab5 * J5 = J5 * Ab5 := cs_comm (skew_Tσ σ_n5) gInv (T_fc (skew_Tσ σ_n5) _).symm

theorem ker_iff5 (x : E (Fin 5)) : J5 x = 0 ↔ Tσ σ_n5 x = 0 := by
  constructor
  · intro h
    rw [← polar_decomp (skew_Tσ σ_n5), ← Ab_J, Module.End.mul_apply, h, map_zero]
  · exact cs_ker _ _

theorem Ab_ev (c : Fin 5 ⊕ Fin 5) : Ab5 (ev c) = Real.sqrt (-fq c) • ev c :=
  fc_eigen _ _ (by rw [Module.End.mul_apply]; exact ev_eig c) (fq_mem c)

theorem Ab_Jev (c : Fin 5 ⊕ Fin 5) : Ab5 (J5 (ev c)) = Real.sqrt (-fq c) • J5 (ev c) := by
  rw [← Module.End.mul_apply, Ab_J, Module.End.mul_apply, Ab_ev, map_smul]

theorem Ab_ker {y : E (Fin 5)} (hy : Tσ σ_n5 y = 0) : Ab5 y = 0 := by
  by_cases h0 : y = 0
  · rw [h0, map_zero]
  have hv : (Tσ σ_n5 * Tσ σ_n5) y = (0 : ℝ) • y := by
    rw [Module.End.mul_apply, hy, map_zero, zero_smul]
  rw [show Ab5 y = _ from fc_eigen _ _ hv (mem_spec _ h0 hv)]
  simp

/-- The two frequencies `√(-μ₁)`, `√(-μ₂)` on the frame lines. -/
noncomputable def fk (k : Fin 10) : ℝ := Real.sqrt (-fq (idx k))

theorem Ab_Phi (z : Fin 10 → ℂ) :
    Ab5 (Phi J5 e5 z) = Phi J5 e5 (fun k => (fk k : ℂ) * z k) := by
  simp only [Phi_apply, map_sum, map_add, map_smul, e5, Ab_ev, Ab_Jev, smul_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, fk]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (z k).re, mul_comm (z k).im]

theorem Ab_eq (x : E (Fin 5)) :
    Ab5 x = Phi J5 e5 (fun k => (fk k : ℂ) * chiL J5 e5 x k) := by
  have h : Ab5 (x - Phi J5 e5 (chiL J5 e5 x)) = 0 := Ab_ker ((ker_iff5 _).1 (hspan5 x))
  rw [map_sub, sub_eq_zero] at h
  rw [h, Ab_Phi]

/-- **Commuting with the frequency operator is block diagonality.** -/
theorem comm_block (W : Matrix (Fin 10) (Fin 10) ℂ) :
    act J5 e5 W * Ab5 = Ab5 * act J5 e5 W ↔ ∀ k l, fk k ≠ fk l → W k l = 0 := by
  have h1 : ∀ x, (act J5 e5 W * Ab5) x =
      Phi J5 e5 (W *ᵥ fun k => (fk k : ℂ) * chiL J5 e5 x k) := by
    intro x
    rw [Module.End.mul_apply, Ab_eq, act_apply, chi_Phi frame5, sub_self, zero_add]
  have h2 : ∀ x, (Ab5 * act J5 e5 W) x =
      Phi J5 e5 (fun k => (fk k : ℂ) * (W *ᵥ chiL J5 e5 x) k) := by
    intro x
    rw [Module.End.mul_apply, Ab_eq, chi_act frame5]
  constructor
  · intro h k l hkl
    have e := congrArg (fun F => chiL J5 e5 (F (e5 l))) h
    simp only [h1, h2, chi_Phi frame5, chi_e frame5] at e
    have ek := congrFun e k
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ek
    have hne : ((fk l : ℂ) - fk k) ≠ 0 := by
      rw [sub_ne_zero]; exact fun h' => hkl (Complex.ofReal_injective h').symm
    have : ((fk l : ℂ) - fk k) * W k l = 0 := by linear_combination ek
    exact (mul_eq_zero.1 this).resolve_left hne
  · intro h
    refine LinearMap.ext fun x => ?_
    rw [h1, h2]
    congr 1
    funext k
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hkl : fk k = fk l
    · rw [hkl]; ring
    · rw [h k l hkl]; ring

theorem neg_μ_nonneg (c : Fin 5 ⊕ Fin 5) : 0 ≤ -fq c := by
  have := ToE.NativeComplex.spec_nonpos _ (fq_mem c); linarith

theorem fk_eq_iff (k l : Fin 10) : fk k = fk l ↔ fq (idx k) = fq (idx l) := by
  rw [fk, fk, Real.sqrt_inj (neg_μ_nonneg _) (neg_μ_nonneg _), neg_inj]

/-! ### The block embedding `U(5) × U(5) → U(10)` -/

/-- `diag(W₁, W₂)`, with `W₁` on the `μ₁` lines and `W₂` on the `μ₂` lines. -/
def blk (W₁ W₂ : Matrix (Fin 5) (Fin 5) ℂ) : Matrix (Fin 10) (Fin 10) ℂ :=
  (Matrix.fromBlocks W₁ 0 0 W₂).submatrix idx idx

theorem sub_inj {M N : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℂ} :
    M.submatrix idx idx = N.submatrix idx idx ↔ M = N := by
  constructor
  · intro h
    have := congrArg (fun A => A.submatrix idx.symm idx.symm) h
    simpa [Matrix.submatrix_submatrix] using this
  · rintro rfl; rfl

theorem blk_mul (W₁ W₂ W₁' W₂' : Matrix (Fin 5) (Fin 5) ℂ) :
    blk (W₁ * W₁') (W₂ * W₂') = blk W₁ W₂ * blk W₁' W₂' := by
  simp [blk, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

theorem blk_inj {W₁ W₂ W₁' W₂' : Matrix (Fin 5) (Fin 5) ℂ} (h : blk W₁ W₂ = blk W₁' W₂') :
    W₁ = W₁' ∧ W₂ = W₂' := by
  rw [blk, blk, sub_inj] at h
  have := Matrix.fromBlocks_inj.1 h
  exact ⟨this.1, this.2.2.2⟩

theorem blk_unitary {W₁ W₂ : Matrix (Fin 5) (Fin 5) ℂ} :
    blk W₁ W₂ ∈ Matrix.unitaryGroup (Fin 10) ℂ ↔
      W₁ ∈ Matrix.unitaryGroup (Fin 5) ℂ ∧ W₂ ∈ Matrix.unitaryGroup (Fin 5) ℂ := by
  simp only [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have e1 : (blk W₁ W₂)ᴴ * blk W₁ W₂ =
      (Matrix.fromBlocks (W₁ᴴ * W₁) 0 0 (W₂ᴴ * W₂)).submatrix idx idx := by
    simp [blk, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  have e2 : (1 : Matrix (Fin 10) (Fin 10) ℂ) =
      (Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℂ) 0 0 1).submatrix idx idx := by
    rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  rw [e1, e2, sub_inj, Matrix.fromBlocks_inj]
  simp

theorem blk_block (W₁ W₂ : Matrix (Fin 5) (Fin 5) ℂ) (k l : Fin 10)
    (h : fq (idx k) ≠ fq (idx l)) : blk W₁ W₂ k l = 0 := by
  simp only [blk, Matrix.submatrix_apply]
  generalize idx k = c at h ⊢
  generalize idx l = c' at h ⊢
  rcases c with d | d <;> rcases c' with e | e <;> simp_all [fq]

theorem block_blk {W : Matrix (Fin 10) (Fin 10) ℂ}
    (hW : ∀ k l, fq (idx k) ≠ fq (idx l) → W k l = 0) :
    W = blk (fun i j => W (idx.symm (Sum.inl i)) (idx.symm (Sum.inl j)))
      (fun i j => W (idx.symm (Sum.inr i)) (idx.symm (Sum.inr j))) := by
  ext k l
  obtain ⟨c, rfl⟩ := idx.symm.surjective k
  obtain ⟨c', rfl⟩ := idx.symm.surjective l
  have h12 : μ₁ ≠ μ₂ := two_freq_n5.2.2.1
  rcases c with d | d <;> rcases c' with e | e
  · simp only [blk, Matrix.submatrix_apply, Equiv.apply_symm_apply]; rfl
  · simp only [blk, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    exact hW _ _ (by simpa [fq] using h12)
  · simp only [blk, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    exact hW _ _ (by simpa [fq] using h12.symm)
  · simp only [blk, Matrix.submatrix_apply, Equiv.apply_symm_apply]; rfl

/-- **`[5]`: the commutant is `U(5) × U(5)`** (proved). With the explicit ten-line frame `e5`
(five lines on each frequency eigenspace, entries in `ℚ(√5)` up to normalisation),
`(W₁, W₂) ↦ act J (diag(W₁, W₂))` is an injective group homomorphism, and a real-linear map is a
burden isometry commuting with `τσ` and fixing its kernel iff it is `act J (diag(W₁, W₂))` with
`W₁, W₂ ∈ U(5)`. -/
theorem commutant_n5 :
    (∀ W₁ W₂ W₁' W₂' x, act J5 e5 (blk (W₁ * W₁') (W₂ * W₂')) x =
        act J5 e5 (blk W₁ W₂) (act J5 e5 (blk W₁' W₂') x)) ∧
    (∀ W₁ W₂ W₁' W₂', act J5 e5 (blk W₁ W₂) = act J5 e5 (blk W₁' W₂') →
        W₁ = W₁' ∧ W₂ = W₂') ∧
    ∀ U : E (Fin 5) →ₗ[ℝ] E (Fin 5),
      ((∀ x, ‖U x‖ = ‖x‖) ∧ U * Tσ σ_n5 = Tσ σ_n5 * U ∧ ∀ x, Tσ σ_n5 x = 0 → U x = x) ↔
        ∃ W₁ ∈ Matrix.unitaryGroup (Fin 5) ℂ, ∃ W₂ ∈ Matrix.unitaryGroup (Fin 5) ℂ,
          U = act J5 e5 (blk W₁ W₂) := by
  obtain ⟨hmul, hinj, hU⟩ := frame_unitary frame5 hspan5
  refine ⟨fun W₁ W₂ W₁' W₂' x => by rw [blk_mul, hmul],
    fun W₁ W₂ W₁' W₂' h => blk_inj (hinj _ _ h), fun U => ?_⟩
  have hker : (∀ x, Tσ σ_n5 x = 0 → U x = x) ↔ (∀ x, J5 x = 0 → U x = x) := by
    simp only [ker_iff5]
  rw [commutant_iff (skew_Tσ σ_n5) U, hker]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    obtain ⟨W, hW, rfl⟩ := (hU U).1 ⟨h1, h2, h4⟩
    have hb := (comm_block W).1 h3
    have hb' : ∀ k l, fq (idx k) ≠ fq (idx l) → W k l = 0 := fun k l h =>
      hb k l (by rwa [Ne, fk_eq_iff])
    rw [block_blk hb'] at hW ⊢
    obtain ⟨hW1, hW2⟩ := blk_unitary.1 hW
    exact ⟨_, hW1, _, hW2, rfl⟩
  · rintro ⟨W₁, hW₁, W₂, hW₂, rfl⟩
    obtain ⟨h1, h2, h4⟩ := (hU _).2 ⟨_, blk_unitary.2 ⟨hW₁, hW₂⟩, rfl⟩
    refine ⟨h1, ⟨h2, (comm_block _).2 fun k l h => blk_block _ _ k l ?_⟩, h4⟩
    rwa [Ne, ← fk_eq_iff]

end N5

/-! ## Item 4. The quartic Schur step -/

section Quartic

open Matrix Complex ToE.NativeScalar ToE.SchurScalar

/-- The four unit directions `eS, eD 0, eD 1, eD 2`. -/
def fdir : Fin 4 → NScalar := ![eS, eD 0, eD 1, eD 2]

/-- The real slice `a₀ eS + a₁ eD₀ + a₂ eD₁ + a₃ eD₂`. -/
noncomputable def slice (a : Fin 4 → ℝ) : NScalar := ∑ i, a i • fdir i

theorem slice_fst (a : Fin 4 → ℝ) : (slice a).1 = ![(a 0 : ℂ), 0] := by
  funext i; fin_cases i <;> simp [slice, fdir, Fin.sum_univ_four, eS, eD]

theorem slice_snd (a : Fin 4 → ℝ) : (slice a).2 = ![(a 1 : ℂ), (a 2 : ℂ), (a 3 : ℂ)] := by
  funext i; fin_cases i <;> simp [slice, fdir, Fin.sum_univ_four, eS, eD]

theorem norms_slice (a : Fin 4 → ℝ) : norms (slice a) = fun i => a i ^ 2 := by
  funext i
  fin_cases i <;> simp [norms, slice_fst, slice_snd, dn, Complex.normSq_ofReal, sq]

theorem norms_nonneg (φ : NScalar) (i : Fin 4) : 0 ≤ norms φ i := by
  fin_cases i
  · exact dn_nonneg _
  all_goals exact Complex.normSq_nonneg _

/-- Every scalar has the same norms as a point of the real slice. -/
theorem norms_slice_sqrt (φ : NScalar) :
    norms (slice fun i => Real.sqrt (norms φ i)) = norms φ := by
  rw [norms_slice]; funext i; exact Real.sq_sqrt (norms_nonneg φ i)

/-- Multilinear expansion of a quartic on the slice. -/
theorem expand (B : MultilinearMap ℝ (fun _ : Fin 4 => NScalar) ℝ) (a : Fin 4 → ℝ) :
    B (fun _ => slice a) = ∑ r : Fin 4 → Fin 4, (∏ j, a (r j)) * B (fun j => fdir (r j)) := by
  have h := B.map_sum (fun (_ : Fin 4) (i : Fin 4) => a i • fdir i)
  simp only [slice]
  rw [h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [B.map_smul_univ (fun j => a (r j)) (fun j => fdir (r j)), smul_eq_mul]

/-- A sign pattern. -/
def sv (s : Fin 4 → Bool) (i : Fin 4) : ℤ := if s i then -1 else 1

/-- The sign sum of an index word: `16` if every index occurs an even number of times, else `0`. -/
def sgnSum (r : Fin 4 → Fin 4) : ℤ := ∑ s : Fin 4 → Bool, ∏ j, sv s (r j)

/-- The partner index of an even word. -/
def lr (r : Fin 4 → Fin 4) : Fin 4 := if r 1 = r 0 then r 2 else r 1

theorem sgnSum_cases : ∀ r : Fin 4 → Fin 4, sgnSum r = 0 ∨ (sgnSum r = 16 ∧
    ((r 1 = r 0 ∧ r 3 = r 2) ∨ (r 2 = r 0 ∧ r 3 = r 1) ∨ (r 3 = r 0 ∧ r 2 = r 1))) := by
  decide +kernel

theorem prod_even (a : Fin 4 → ℝ) (r : Fin 4 → Fin 4)
    (h : (r 1 = r 0 ∧ r 3 = r 2) ∨ (r 2 = r 0 ∧ r 3 = r 1) ∨ (r 3 = r 0 ∧ r 2 = r 1)) :
    ∏ j, a (r j) = a (r 0) ^ 2 * a (lr r) ^ 2 := by
  rw [Fin.prod_univ_four, lr]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; simp; ring
  · rw [h1, h2]; split_ifs with h3
    · rw [h3]; ring
    · ring
  · rw [h1, h2]; split_ifs with h3
    · rw [h3]; ring
    · ring

/-- The coefficients of the quartic on the slice. -/
noncomputable def cB (B : MultilinearMap ℝ (fun _ : Fin 4 => NScalar) ℝ) (r : Fin 4 → Fin 4) : ℝ :=
  B (fun j => fdir (r j))

/-- The quartic matrix read off from the even words. -/
noncomputable def Lq (B : MultilinearMap ℝ (fun _ : Fin 4 => NScalar) ℝ) (k l : Fin 4) : ℝ :=
  ∑ r : Fin 4 → Fin 4, if sgnSum r ≠ 0 ∧ r 0 = k ∧ lr r = l then cB B r else 0

theorem quad_Lq (B : MultilinearMap ℝ (fun _ : Fin 4 => NScalar) ℝ) (n : Fin 4 → ℝ) :
    quad (Lq B) n = ∑ r : Fin 4 → Fin 4, if sgnSum r ≠ 0 then cB B r * n (r 0) * n (lr r) else 0 := by
  have e : ∀ r : Fin 4 → Fin 4, (if sgnSum r ≠ 0 then cB B r * n (r 0) * n (lr r) else 0) =
      ∑ k, ∑ l, (if sgnSum r ≠ 0 ∧ r 0 = k ∧ lr r = l then cB B r else 0) * n k * n l := by
    intro r
    by_cases h : sgnSum r ≠ 0
    · simp only [ne_eq] at h
      simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_single (r 0), Finset.sum_eq_single (lr r)]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · simp
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ => ?_
        simp [Ne.symm hk]
      · simp
    · simp [h]
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm]
  simp only [quad, Lq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

/-- The quartic on the slice. -/
noncomputable def Pq (B : MultilinearMap ℝ (fun _ : Fin 4 => NScalar) ℝ) (a : Fin 4 → ℝ) : ℝ :=
  B (fun _ => slice a)

theorem Pq_sign (B : MultilinearMap ℝ (fun _ : Fin 4 => NScalar) ℝ)
    (hB : InvNat1 fun φ : NScalar => B (fun _ => φ)) (a : Fin 4 → ℝ) (s : Fin 4 → Bool) :
    Pq B (fun i => (sv s i : ℝ) * a i) = Pq B a := by
  refine eq_of_norms hB ?_
  rw [norms_slice, norms_slice]
  funext i
  simp only [sv]
  split_ifs <;> push_cast <;> ring

theorem Pq_avg (B : MultilinearMap ℝ (fun _ : Fin 4 => NScalar) ℝ)
    (hB : InvNat1 fun φ : NScalar => B (fun _ => φ)) (a : Fin 4 → ℝ) :
    (16 : ℝ) * Pq B a = ∑ r : Fin 4 → Fin 4, cB B r * (∏ j, a (r j)) * (sgnSum r : ℝ) := by
  calc (16 : ℝ) * Pq B a = ∑ _s : Fin 4 → Bool, Pq B a := by
        rw [Finset.sum_const, Finset.card_univ]; simp
    _ = ∑ s : Fin 4 → Bool, Pq B (fun i => (sv s i : ℝ) * a i) :=
        Finset.sum_congr rfl fun s _ => (Pq_sign B hB a s).symm
    _ = ∑ s : Fin 4 → Bool, ∑ r : Fin 4 → Fin 4,
          (∏ j, ((sv s (r j) : ℝ) * a (r j))) * cB B r := by
        simp only [Pq, expand, cB]
    _ = ∑ r : Fin 4 → Fin 4, ∑ s : Fin 4 → Bool,
          (∏ j, ((sv s (r j) : ℝ) * a (r j))) * cB B r := Finset.sum_comm
    _ = ∑ r : Fin 4 → Fin 4, cB B r * (∏ j, a (r j)) * (sgnSum r : ℝ) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [sgnSum, Int.cast_sum, Int.cast_prod, Finset.mul_sum, Finset.prod_mul_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring

theorem Pq_eq (B : MultilinearMap ℝ (fun _ : Fin 4 => NScalar) ℝ)
    (hB : InvNat1 fun φ : NScalar => B (fun _ => φ)) (a : Fin 4 → ℝ) :
    Pq B a = ∑ r : Fin 4 → Fin 4,
      if sgnSum r ≠ 0 then cB B r * (a (r 0) ^ 2) * (a (lr r) ^ 2) else 0 := by
  have h := Pq_avg B hB a
  have e : ∀ r : Fin 4 → Fin 4, cB B r * (∏ j, a (r j)) * (sgnSum r : ℝ) =
      16 * (if sgnSum r ≠ 0 then cB B r * (a (r 0) ^ 2) * (a (lr r) ^ 2) else 0) := by
    intro r
    rcases sgnSum_cases r with h0 | ⟨h16, hp⟩
    · simp [h0]
    · rw [h16, prod_even a r hp]; simp; ring
  rw [Finset.sum_congr rfl fun r _ => e r, ← Finset.mul_sum] at h
  linarith

/-- **The quartic Schur step.** Every homogeneous quartic on the scalar space `ℂ² × ℂ³ ≅ ℝ¹⁰`,
given as `φ ↦ B(φ, φ, φ, φ)` for a real 4-linear form `B` (any real 4-tensor, symmetric or not),
that is invariant under `S(U(2) × U(1)³)` is a quadratic form `Σ L_kl n_k n_l` in the four norms,
with `L` symmetric. -/
theorem quartic_schur (B : MultilinearMap ℝ (fun _ : Fin 4 => NScalar) ℝ)
    (hB : InvNat1 fun φ : NScalar => B (fun _ => φ)) :
    ∃ L : Fin 4 → Fin 4 → ℝ, Sym L ∧ ∀ φ, B (fun _ => φ) = quad L (norms φ) := by
  refine ⟨fun k l => (Lq B k l + Lq B l k) / 2, fun k l => by ring, fun φ => ?_⟩
  set n := norms φ
  have h1 : quad (fun k l => Lq B l k) n = quad (Lq B) n := by
    simp only [quad]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hs : quad (fun k l => (Lq B k l + Lq B l k) / 2) n = quad (Lq B) n := by
    have key : ∀ k l, (Lq B k l + Lq B l k) / 2 * n k * n l =
        Lq B k l * n k * n l / 2 + Lq B l k * n k * n l / 2 := fun k l => by ring
    have e2 : quad (fun k l => (Lq B k l + Lq B l k) / 2) n =
        quad (Lq B) n / 2 + quad (fun k l => Lq B l k) n / 2 := by
      simp only [quad, key, Finset.sum_add_distrib, Finset.sum_div]
    rw [e2, h1]; ring
  rw [hs, quad_Lq, eq_of_norms hB (norms_slice_sqrt φ).symm]
  show Pq B _ = _
  rw [Pq_eq B hB]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Real.sq_sqrt (norms_nonneg φ _), n]

/-- Conversely, every `Σ L_kl n_k n_l` is native-invariant (with or without the determinant
condition). -/
theorem quartic_schur_iff (L : Fin 4 → Fin 4 → ℝ) : InvNat fun φ : NScalar => quad L (norms φ) :=
  (invNat_iff_norms _).2 ⟨quad L, fun _ => rfl⟩

end Quartic

end ToE.Remaining
