import Mathlib
import ConditionNeighbourhood
import OmegaLaw

/-!
# The open neighbourhood cases: −F, −C, −A (infinite) and −R

`ConditionNeighbourhood` left four cases open: the sub-stochastic cone without F, the
accumulating cone without C, the infinite case without A, and the spectral analogue without R
(there only a definitional choice, computed in `spectrum.py`). Each is settled here, in one of
the states proved, refuted, irreducible, contingent (explicit models both ways) or not
applicable (undefined, with proof). Nothing is steered toward a target; negative results are
kept.

## 1. Without F (`MinusF`, `N4F`)

* `KF` (rows at most one, columns exactly one, as R gives them at closure): `KF_eq_K`, on square
  registrations it *is* K. So with closure columns −F changes nothing: same sets, same dynamics,
  same symmetry (`stab_KF_iff`: `U(2) × ℤ₃`, `OmegaLaw.stab_iff`).
* `Ksub` (rows and columns at most one: R as injectivity only): the sub-doubly-stochastic cone.
  It contains the empty registration `0`; `K_of_Ksub`: its points of total weight `n` are K.
* τ replay: keeps the row, column and joint levels (`LawSelection.replay_Aff`, unchanged);
  `replay_Ksub_order3`: keeps `Ksub` for σ³ = 1 and |λ| ≥ 1 (any `n`); `replay_Ksub_iff`
  (`n = 4`): keeps `Ksub` iff |λ| ≥ 1, exactly as for K.
* Full step `omegaSub` (κ the normal cone of `Ksub`): `omegaSub_mem`, lands in `Ksub` for every λ
  and forcing. `zero_fixed`: the empty registration is fixed by the replay and is the unforced
  full-step image of `0` (for K this fails, `OmegaLaw.R_not_omega`).
* `minusF_J_lasting`: J and lasting motion depend only on σ; they are those of P.
* **`stab_Ksub_iff` (`n = 4`, proved): a unitary keeps `Ksub` iff it is `ω^j · 1`.** So
  `Stab(Ksub) ≅ ℤ₃` (`stab_Ksub_three`), abelian (`stab_Ksub_abelian`), finite: no continuous
  subgroup at all, in particular none non-abelian acting on `ℂ³`. Proof: keeping `Ksub` and the
  total weight (`act_sum`) gives keeping K, hence `A^j` on K (`OmegaLaw.stab_form`,
  `act_form_K`); a position state is squeezed under the completed registrations through it
  (`perm_sep`, `act_single`), so the unitary is `A^j` on a basis.

## 2. Without C (`MinusC`)

* `minusC_eventually_no_map`: for a new −C model (−C, not the six) there is a replay after which
  the registration is never the graph of a map. `minusC_no_relPerm`: no relative permutation has
  arguments there. σ, τσ and J are therefore **not applicable (undefined)** in the lasting
  regime; maps occur only in the finite transient, where every permutation is already a
  reference under the six (`ConditionNeighbourhood.six_reference_any`): no new complex structure.
* `minusC_lasting_contingent`: lasting change without C is contingent: `twoMarks` (new, static)
  and `accum` (new, never settles); when it happens it is monotone and never returns
  (`ConditionNeighbourhood.no_return`).
* `Kacc_eq_K`: the "rows ≥ 1" cone (columns at most one) is K on square registrations.
  `acc_rect`: on `n` possibilities and `m` marks it needs `n ≤ m`, and genuine accumulation
  (a row of weight ≥ 2) needs `n + 1 ≤ m`; the square self-action σ × σ has no room for it.

## 3. Without A, infinite (`MinusA`)

* `minusA_new_infinite`: every new −A model has infinitely many possibilities;
  `zshift_new`: the shift model is one, and its reference has no finite cycle.
* `no_finite_invariant`: if `g` raises an integer height by one, every finite-dimensional
  τ_g-invariant space of finitely supported real functions is zero. `shift_no_sector`: for the
  shift on ℤ, on possibilities and on spine states `ℤ × ℤ`, there is no nonzero
  finite-dimensional τσ-sector of finitely supported (ℓ²-type, finite) states, so no finite
  complex structure built from τσ.
* `periodic_sector`: for the same shift, the 3-periodic (not finitely supported) state `vper`
  has `τ² vper = -3 vper`, and `J = τ/√3` squares to `-1` on its sector.
* `zcyc_sector`: `zcyc` is a new −A model whose native reference `g3⁻¹` has a three-cycle; on the
  invariant sector `{0, 1, 2}` the finite theory gives `J ≠ 0`.
* Verdict: **contingent**. A finite-cycle reference (`zcyc`) has the complex structure on its
  finite sector; the pure shift has none on finitely supported states, and has one on periodic
  states. The ℓ²-completion (an infinite-dimensional polar part) is not treated here.

## 4. Without R (`MinusR`)

* `fibreGroup κ` (= `∏ Sym(fibres)`), `fibreGroup_eq_bot_iff`: the registration determines the
  relative permutation iff κ is injective; `fibre_preserves`: every fibre permutation preserves
  the registration.
* `covariant_one`: a rule computing σ from a one-fibre count covariantly under relabelling (a
  native derivation from the record) gives σ = 1 (`center_three`), hence no coupling, no J.
* `minusR_irreducible`: in `fib 3` the record is preserved alike by `1` (coupling `0`, `TF_one`)
  and by the three-cycle (J ≠ 0). Which one is σ is not fixed by the record: **irreducible**;
  the covariant choice is the identity.
* Fibre coupling for the three-cycle on `Fin 3 × Unit`: `TF_cube` (`τ³ = -3τ`), `polarJ_F`
  (`J = τ/√3`), `JF_sq` (`J² = -1` on the lasting sector), `JF_ne`, `finrank_range_F` (rank 2:
  one complex dimension; kernel the constant line, `ker_TF`). This replaces the computed
  spectral analogue by proofs.
* `rowF_fixed`: the row constraint has exactly one point, the constant state, which lies in
  `ker τ`, has column weight 3 (the column constraint fails) and is fixed by the replay: the
  constrained state carries no lasting motion.

## Scope

`n = 4` statements use σ the three-cycle with one fixed point and the unitaries `act W`
(`NativeComplex`), as in `OmegaLaw`. Everything stated is proved; no computed claim is used.
-/

noncomputable section

namespace ToE.NeighbourhoodCases

open ToE.SpineJoin (E toE K completed tau tau_skew)
open ToE.LawSelection (rowSum colSum RowSet ColSet Aff Nonneg K_eq rl rl_apply R rowSum_rl
  colSum_rl rowSum_add rowSum_smul colSum_add colSum_smul replay_Aff R_order3 c0 c1 c2 c_sum)
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

/-! ## 1. Without F: the sub-stochastic cone -/

section MinusF

variable {n : Type} [Fintype n] [DecidableEq n]

variable (n) in
/-- Without F, columns as R gives them at closure (each mark used once): rows sum to at most
one, columns to exactly one. -/
def KF : Set (E n) := {x | (∀ p, 0 ≤ x p) ∧ (∀ i, rowSum x i ≤ 1) ∧ ∀ j, colSum x j = 1}

variable (n) in
/-- Without F, columns as R gives them before closure (each mark used at most once): the
sub-doubly-stochastic cone. -/
def Ksub : Set (E n) := {x | (∀ p, 0 ≤ x p) ∧ (∀ i, rowSum x i ≤ 1) ∧ ∀ j, colSum x j ≤ 1}

theorem sum_rowSum (x : E n) : ∑ i, rowSum x i = ∑ p, x p := by
  simp [rowSum, Fintype.sum_prod_type]

theorem sum_colSum (x : E n) : ∑ j, colSum x j = ∑ p, x p := by
  simp only [colSum, Fintype.sum_prod_type]; exact Finset.sum_comm

theorem eq_one_of_le {f : n → ℝ} (h : ∀ i, f i ≤ 1) (hs : (Fintype.card n : ℝ) ≤ ∑ i, f i)
    (i : n) : f i = 1 := by
  by_contra hne
  have hlt : ∑ j, f j < ∑ _j : n, (1 : ℝ) :=
    Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i) hne⟩
  simp at hlt; linarith

theorem eq_one_of_ge {f : n → ℝ} (h : ∀ i, 1 ≤ f i) (hs : ∑ i, f i ≤ (Fintype.card n : ℝ))
    (i : n) : f i = 1 := by
  by_contra hne
  have hlt : ∑ _j : n, (1 : ℝ) < ∑ j, f j :=
    Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i) (Ne.symm hne)⟩
  simp at hlt; linarith

/-- **On square registrations, −F with closure columns collapses to K.** -/
theorem KF_eq_K : KF n = K n := by
  ext x
  rw [K_eq]
  constructor
  · rintro ⟨h0, hr, hc⟩
    have hs : ∑ i, rowSum x i = Fintype.card n := by
      rw [sum_rowSum, ← sum_colSum]; simp [hc]
    exact ⟨h0, eq_one_of_le hr hs.ge, hc⟩
  · rintro ⟨h0, hr, hc⟩
    exact ⟨h0, fun i => (hr i).le, hc⟩

theorem K_sub_Ksub {x : E n} (hx : x ∈ K n) : x ∈ Ksub n := by
  rw [K_eq] at hx
  exact ⟨hx.1, fun i => (hx.2.1 i).le, fun j => (hx.2.2 j).le⟩

/-- A point of `Ksub` with total weight `|n|` is in K. -/
theorem K_of_Ksub {x : E n} (hx : x ∈ Ksub n) (hs : ∑ p, x p = Fintype.card n) : x ∈ K n := by
  rw [K_eq]
  refine ⟨hx.1, eq_one_of_le hx.2.1 (by rw [sum_rowSum, hs]),
    eq_one_of_le hx.2.2 (by rw [sum_colSum, hs])⟩

theorem zero_mem_Ksub : (0 : E n) ∈ Ksub n :=
  ⟨fun _ => le_rfl, fun _ => by simp [rowSum], fun _ => by simp [colSum]⟩

/-- `Ksub` is closed downwards. -/
theorem Ksub_down {x y : E n} (hy : y ∈ Ksub n) (h0 : ∀ p, 0 ≤ x p) (hle : ∀ p, x p ≤ y p) :
    x ∈ Ksub n :=
  ⟨h0, fun i => le_trans (Finset.sum_le_sum fun j _ => hle (i, j)) (hy.2.1 i),
    fun j => le_trans (Finset.sum_le_sum fun i _ => hle (i, j)) (hy.2.2 j)⟩

theorem rl_mem_Ksub (π ρ : Equiv.Perm n) {x : E n} (hx : x ∈ Ksub n) : rl π ρ x ∈ Ksub n :=
  ⟨fun p => by rw [rl_apply]; exact hx.1 _, fun i => by rw [rowSum_rl]; exact hx.2.1 _,
    fun j => by rw [colSum_rl]; exact hx.2.2 _⟩

/-- **The τ replay keeps the sub-stochastic cone for σ³ = 1 and |λ| ≥ 1** (any `n`): it is then
a convex combination of relabellings. -/
theorem replay_Ksub_order3 (σ : Equiv.Perm n) (h3 : σ ^ 3 = 1) {lam : ℝ} (hl : 1 ≤ |lam|)
    {x : E n} (hx : x ∈ Ksub n) : R σ lam x ∈ Ksub n := by
  have hD : (0 : ℝ) < 1 + 3 * lam ^ 2 := by positivity
  have hsq : |lam| ≤ lam ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg lam]
  have h0 : 0 ≤ c0 lam := div_nonneg (by positivity) hD.le
  have h1 : 0 ≤ c1 lam := div_nonneg (by linarith [le_abs_self lam]) hD.le
  have h2 : 0 ≤ c2 lam := div_nonneg (by linarith [neg_abs_le lam]) hD.le
  have hA := rl_mem_Ksub σ σ hx
  have hB := rl_mem_Ksub (σ * σ) (σ * σ) hx
  rw [R_order3 σ h3]
  refine ⟨fun p => ?_, fun i => ?_, fun j => ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have := hx.1 p; have := hA.1 p; have := hB.1 p
    positivity
  · rw [rowSum_add, rowSum_add, rowSum_smul, rowSum_smul, rowSum_smul]
    have := hx.2.1 i; have := hA.2.1 i; have := hB.2.1 i
    nlinarith [c_sum lam, mul_le_mul_of_nonneg_left (hx.2.1 i) h0,
      mul_le_mul_of_nonneg_left (hA.2.1 i) h1, mul_le_mul_of_nonneg_left (hB.2.1 i) h2]
  · rw [colSum_add, colSum_add, colSum_smul, colSum_smul, colSum_smul]
    nlinarith [c_sum lam, mul_le_mul_of_nonneg_left (hx.2.2 j) h0,
      mul_le_mul_of_nonneg_left (hA.2.2 j) h1, mul_le_mul_of_nonneg_left (hB.2.2 j) h2]


/-! ### The full step on the sub-stochastic cone -/

/-- Any resolvent whose first part is the normal cone of `S` lands in `S`. -/
theorem resolvent_normalCone_mem {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (S : Set F) (B C : F → Set F) (lam : ℝ) (z x : F)
    (hx : x ∈ ToE.OperatorSpine.resolvent
      (ToE.OperatorSpine.addOp (ToE.OperatorSpine.addOp (ToE.OperatorSpine.normalCone S) B) C)
      lam z) : x ∈ S := by
  obtain ⟨_, ⟨_, ⟨u, hu, _⟩, _⟩, _⟩ := hx
  exact hu.1

/-- The full step with κ the normal cone of the sub-stochastic cone. -/
def omegaSub (σ : Equiv.Perm n) (c : E n) (lam : ℝ) (z : E n) : Set (E n) :=
  ToE.OperatorSpine.resolvent (ToE.OperatorSpine.addOp (ToE.OperatorSpine.addOp
    (ToE.OperatorSpine.normalCone (Ksub n)) (ToE.OperatorSpine.linOp (tau σ)))
    (ToE.OperatorSpine.subdiff (ToE.SpineJoin.linForce c))) lam z

/-- **The full step keeps `Ksub` for every λ and forcing** (enforced by κ). -/
theorem omegaSub_mem (σ : Equiv.Perm n) (c : E n) (lam : ℝ) (z x : E n)
    (hx : x ∈ omegaSub σ c lam z) : x ∈ Ksub n :=
  resolvent_normalCone_mem _ _ _ lam z x hx

/-- **The empty registration is a common fixed point.** Unlike K (`OmegaLaw.R_not_omega`), the
sub-stochastic cone contains `0`; the τ replay fixes it, and it is the image of `0` under the
unforced full step. -/
theorem zero_fixed (σ : Equiv.Perm n) (lam : ℝ) :
    R σ lam 0 = 0 ∧ (0 : E n) ∈ omegaSub σ 0 lam 0 := by
  refine ⟨ToE.LastingDynamics.replay_zero _ _ lam, ?_⟩
  refine ⟨0, ⟨0, ⟨0, ⟨zero_mem_Ksub, fun y _ => by simp⟩, tau σ 0, rfl, by simp⟩, 0,
    (ToE.OmegaLaw.subdiff_lin 0 0 0).2 rfl, by simp⟩, by simp⟩

/-- **J and lasting motion under −F are those of P.** Both depend only on σ, not on the
feasible set: the native complex structure is nonzero iff σ is not an involution, iff lasting
motion exists. -/
theorem minusF_J_lasting (σ : Equiv.Perm n) {lam : ℝ} (hlam : lam ≠ 0) :
    (ToE.NativeComplex.polarJ (ToE.NativeComplex.skew_Tσ σ) ≠ 0 ↔ ∃ a, σ (σ a) ≠ a) ∧
      (ToE.NativeComplex.polarJ (ToE.NativeComplex.skew_Tσ σ) ≠ 0 ↔
        ∃ y : E n, ∀ k,
          (R σ lam)^[k + 1] y ≠ (R σ lam)^[k] y ∧ ‖(R σ lam)^[k + 1] y‖ < ‖(R σ lam)^[k] y‖) :=
  ⟨ToE.NativeComplex.spine_J_ne_zero_iff σ, ToE.NativeComplex.native_complex_iff_lasting σ hlam⟩

theorem sum_K {x : E n} (hx : x ∈ K n) : ∑ p, x p = Fintype.card n := by
  rw [K_eq] at hx
  have hr : ∀ i, rowSum x i = 1 := hx.2.1
  rw [← sum_rowSum]; simp [hr]

end MinusF

/-! ### `n = 4`, σ the three-cycle with one fixed point -/

section N4F

open ToE.NativeComplex (σ4 σ4_cube act J4 e4 frame4 castE ω3)
open ToE.OmegaLaw (A4 act_inner act_ω_pow ω_pow_smul_one stab_form act_form_K ω3_cube)
open ToE.LawSelection (replay_K_iff vU T_vU T_castE_zero act_fix)

/-- **The τ replay keeps `Ksub` iff |λ| ≥ 1** (`n = 4`, λ ≠ 0), exactly as for K. -/
theorem replay_Ksub_iff {lam : ℝ} (hl : lam ≠ 0) :
    (∀ x ∈ Ksub (Fin 4), R σ4 lam x ∈ Ksub (Fin 4)) ↔ 1 ≤ |lam| := by
  refine ⟨fun h => (replay_K_iff hl).1 fun x hx => ?_,
    fun h x hx => replay_Ksub_order3 σ4 σ4_cube h hx⟩
  have h1 := h x (K_sub_Ksub hx)
  have hx' := hx
  rw [K_eq] at hx'
  rw [K_eq]
  exact ⟨h1.1, replay_Aff σ4 lam hx'.2⟩

variable {W : Matrix (Fin 5) (Fin 5) ℂ}

theorem inner_vU (x : E (Fin 4)) : ⟪castE vU, x⟫_ℝ = ∑ p, x p := by
  simp [castE, vU, PiLp.inner_apply]

/-- Unitaries keep the total weight (the all-ones state lies in `ker τσ`). -/
theorem act_sum (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) (x : E (Fin 4)) :
    ∑ p, act J4 e4 W x p = ∑ p, x p := by
  rw [← inner_vU, ← inner_vU]
  conv_lhs => rw [← act_fix W (T_castE_zero T_vU)]
  exact act_inner hW _ _

/-- The relabelling σ × σ on positions. -/
abbrev ρ4 : Equiv.Perm (Fin 4 × Fin 4) := σ4.prodCongr σ4

theorem A4_pow_apply (j : ℕ) (x : E (Fin 4)) (r : Fin 4 × Fin 4) :
    (A4 ^ j) x r = x ((ρ4 ^ j)⁻¹ r) := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ToE.NativeComplex.Aσ_apply, ih, pow_succ', mul_inv_rev,
      Equiv.Perm.mul_apply]
    rfl

theorem A4_pow_mem_Ksub (j : ℕ) {x : E (Fin 4)} (hx : x ∈ Ksub (Fin 4)) :
    (A4 ^ j) x ∈ Ksub (Fin 4) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    have : A4 ((A4 ^ j) x) = rl σ4 σ4 ((A4 ^ j) x) := by ext p; rw [rl_apply]; rfl
    rw [this]
    exact rl_mem_Ksub _ _ ih

theorem completed_apply (π : Equiv.Perm (Fin 4)) (r : Fin 4 × Fin 4) :
    completed π r = if π r.1 = r.2 then 1 else 0 := by
  rw [completed, ToE.SpineJoin.toE_apply, ToE.SpineJoin.permMatrix_entry]

theorem completed_mem_K (π : Equiv.Perm (Fin 4)) : completed π ∈ K (Fin 4) :=
  ⟨_, permMatrix_mem_doublyStochastic, rfl⟩

theorem exists_ne_two : ∀ b d : Fin 4, ∃ e : Fin 4, e ≠ b ∧ e ≠ d := by decide

/-- Two different positions are separated by a completed registration. -/
theorem perm_sep (a b c d : Fin 4) (h : (a, b) ≠ (c, d)) :
    ∃ π : Equiv.Perm (Fin 4), π a = b ∧ π c ≠ d := by
  by_cases hca : c = a
  · subst hca
    refine ⟨Equiv.swap c b, Equiv.swap_apply_left _ _, ?_⟩
    rw [Equiv.swap_apply_left]
    exact fun hb => h (by rw [hb])
  · by_cases hd : Equiv.swap a b c = d
    · obtain ⟨e, heb, hed⟩ := exists_ne_two b d
      have hbd : b ≠ d := by
        intro hbd
        apply hca
        apply (Equiv.swap a b).injective
        rw [hd, Equiv.swap_apply_left, hbd]
      refine ⟨(Equiv.swap a b).trans (Equiv.swap d e), ?_, ?_⟩
      · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
        exact Equiv.swap_apply_of_ne_of_ne hbd (Ne.symm heb)
      · simp only [Equiv.trans_apply, hd, Equiv.swap_apply_left]
        exact hed
    · exact ⟨Equiv.swap a b, Equiv.swap_apply_left _ _, hd⟩

theorem single_apply' (p r : Fin 4 × Fin 4) :
    (EuclideanSpace.single p (1 : ℝ)) r = if r = p then 1 else 0 :=
  PiLp.single_apply 2 ℝ p 1 r

theorem rest_mem_Ksub (π : Equiv.Perm (Fin 4)) (p : Fin 4 × Fin 4) (hπ : π p.1 = p.2) :
    completed π - EuclideanSpace.single p 1 ∈ Ksub (Fin 4) := by
  refine Ksub_down (K_sub_Ksub (completed_mem_K π)) (fun r => ?_) (fun r => ?_)
  · rw [PiLp.sub_apply, completed_apply, single_apply']
    by_cases hr : r = p
    · subst hr; simp [hπ]
    · simp only [hr, ite_false, sub_zero]; split_ifs <;> norm_num
  · rw [PiLp.sub_apply, single_apply']
    split_ifs <;> norm_num

theorem single_mem_Ksub (p : Fin 4 × Fin 4) : EuclideanSpace.single p (1 : ℝ) ∈ Ksub (Fin 4) := by
  refine Ksub_down (K_sub_Ksub (completed_mem_K (Equiv.swap p.1 p.2))) (fun r => ?_) (fun r => ?_)
  · rw [single_apply']; split_ifs <;> norm_num
  · rw [single_apply', completed_apply]
    by_cases hr : r = p
    · subst hr; simp
    · simp only [hr, ite_false]; split_ifs <;> norm_num

/-- A `Ksub`-keeping unitary acting as `A^j` on K acts as `A^j` on every position state. -/
theorem act_single (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ)
    (hsub : ∀ x ∈ Ksub (Fin 4), act J4 e4 W x ∈ Ksub (Fin 4)) {j : ℕ}
    (hj : ∀ x ∈ K (Fin 4), act J4 e4 W x = (A4 ^ j) x) (p : Fin 4 × Fin 4) :
    act J4 e4 W (EuclideanSpace.single p 1) = (A4 ^ j) (EuclideanSpace.single p 1) := by
  set y := act J4 e4 W (EuclideanSpace.single p 1) with hy_def
  have hy := hsub _ (single_mem_Ksub p)
  have hzero : ∀ r, r ≠ (ρ4 ^ j) p → y r = 0 := by
    intro r hr
    have hqp : (ρ4 ^ j)⁻¹ r ≠ p := fun h => hr (by rw [← h]; simp)
    obtain ⟨π, hπ1, hπ2⟩ := perm_sep p.1 p.2 ((ρ4 ^ j)⁻¹ r).1 ((ρ4 ^ j)⁻¹ r).2
      (fun h => hqp (by rw [Prod.mk.eta, Prod.mk.eta] at h; exact h.symm))
    have hle : y r ≤ (A4 ^ j) (completed π) r := by
      rw [← hj _ (completed_mem_K π)]
      have hdecomp : completed π =
          EuclideanSpace.single p 1 + (completed π - EuclideanSpace.single p 1) := by abel
      have hrest := hsub _ (rest_mem_Ksub π p hπ1)
      rw [hdecomp, map_add, PiLp.add_apply, ← hy_def]
      linarith [hrest.1 r]
    simp only [A4_pow_apply, completed_apply, hπ2, ite_false] at hle
    exact le_antisymm hle (hy.1 r)
  have hsum : ∑ r, y r = 1 := by rw [hy_def, act_sum hW]; simp
  ext r
  rw [A4_pow_apply, single_apply']
  by_cases hr : r = (ρ4 ^ j) p
  · have h1 : y r = 1 := by
      rw [← hsum, Finset.sum_eq_single r (fun b _ hb => hzero b (hr ▸ hb)) (by simp)]
    rw [h1, hr]; simp
  · rw [hzero r hr]
    have : (ρ4 ^ j)⁻¹ r ≠ p := fun h => hr (by rw [← h]; simp)
    split_ifs with h
    · exact absurd h this
    · rfl

/-- **`Stab(Ksub) = ℤ₃` at `n = 4`** (proved): a unitary maps the sub-stochastic cone into
itself iff it is a cube root of unity times the identity (equivalently the relabelling `A^j`). -/
theorem stab_Ksub_iff (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    (∀ x ∈ Ksub (Fin 4), act J4 e4 W x ∈ Ksub (Fin 4)) ↔ ∃ j : ℕ, W = ω3 ^ j • 1 := by
  constructor
  · intro hsub
    have hK : ∀ x ∈ K (Fin 4), act J4 e4 W x ∈ K (Fin 4) := fun x hx =>
      K_of_Ksub (hsub x (K_sub_Ksub hx)) (by rw [act_sum hW]; exact sum_K hx)
    obtain ⟨j, hj⟩ := act_form_K (stab_form hW hK)
    refine ⟨j, ?_⟩
    have hlin : act J4 e4 W = A4 ^ j := (EuclideanSpace.basisFun _ ℝ).toBasis.ext fun p => by
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact act_single hW hsub hj p
    rw [← act_ω_pow, ω_pow_smul_one] at hlin
    exact ToE.NativeComplex.act_injective frame4 hlin
  · rintro ⟨j, rfl⟩ x hx
    rw [← ω_pow_smul_one, act_ω_pow]
    exact A4_pow_mem_Ksub j hx

/-- The stabiliser of `Ksub` has exactly three elements. -/
theorem stab_Ksub_three (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ)
    (h : ∀ x ∈ Ksub (Fin 4), act J4 e4 W x ∈ Ksub (Fin 4)) :
    W = 1 ∨ W = ω3 • 1 ∨ W = ω3 ^ 2 • 1 := by
  obtain ⟨j, rfl⟩ := (stab_Ksub_iff hW).1 h
  have hj : ω3 ^ j = ω3 ^ (j % 3) := by
    conv_lhs => rw [← Nat.div_add_mod j 3, pow_add, pow_mul, ω3_cube, one_pow, one_mul]
  rw [hj]
  have : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases (j % 3) <;> simp

/-- **No continuous, and no non-abelian, symmetry of `Ksub`** (`n = 4`): any two unitaries
keeping `Ksub` commute, and each is a scalar on `ℂ⁵`, in particular on the `ℂ³` block. -/
theorem stab_Ksub_abelian {W' : Matrix (Fin 5) (Fin 5) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) (hW' : W' ∈ Matrix.unitaryGroup (Fin 5) ℂ)
    (h : ∀ x ∈ Ksub (Fin 4), act J4 e4 W x ∈ Ksub (Fin 4))
    (h' : ∀ x ∈ Ksub (Fin 4), act J4 e4 W' x ∈ Ksub (Fin 4)) : W * W' = W' * W := by
  obtain ⟨j, rfl⟩ := (stab_Ksub_iff hW).1 h
  obtain ⟨k, rfl⟩ := (stab_Ksub_iff hW').1 h'
  simp [smul_smul, mul_comm]

/-- With columns kept at one (`KF`), the stabiliser is that of K: `U(2) × ℤ₃`
(`OmegaLaw.stab_iff`); its `ℂ³` block is still only `ℤ₃`. -/
theorem stab_KF_iff (hW : W ∈ Matrix.unitaryGroup (Fin 5) ℂ) :
    act J4 e4 W '' KF (Fin 4) = KF (Fin 4) ↔ ToE.OmegaLaw.StabForm W := by
  rw [KF_eq_K]; exact ToE.OmegaLaw.stab_iff hW

end N4F


/-! ## 2. Without C: the registration is eventually never a map -/

section MinusC

open ToE.SixConditions ToE.ConditionNeighbourhood ToE.SpineInterface

/-- A registration that is the graph of a map is single-valued. -/
theorem C_of_registers {s : System} {t : ℕ} {κ : s.Ω → s.Λ} (h : Registers s t κ) : CAt s t :=
  fun x l m hl hm => ((h x l).1 hl).trans ((h x m).1 hm).symm

/-- **New −C models: from some replay on, the registration is never a map.** For a model of
the six without C that is not a model of the six, there is a replay `N` after which no
registration is the graph of any map `Ω → Λ`. So the settled relative permutation σ, the coupling
τσ and its complex structure J are undefined from `N` on; maps occur only at the finitely many
replays before `N` (a transient, as under the six: `six_reference_any`). -/
theorem minusC_eventually_no_map {s : System} (h : Sat minusC s) (h6 : ¬ Sat six s) :
    ∃ N, ∀ t, N ≤ t → ¬ ∃ κ : s.Ω → s.Λ, Registers s t κ := by
  obtain ⟨hO, hR, hA, -, hF, ⟨NS, hS⟩⟩ := h
  have hC : ¬ Eventually (CAt s) := fun hC => h6 ⟨hO, hR, hA, hC, hF, NS, hS⟩
  obtain ⟨t0, ht0, hc⟩ : ∃ t0, NS ≤ t0 ∧ ¬ CAt s t0 := by
    by_contra hno
    exact hC ⟨NS, fun t ht => by_contra fun hc => hno ⟨t, ht, hc⟩⟩
  refine ⟨t0, fun t ht ⟨κ, hκ⟩ => hc ?_⟩
  intro x l m hl hm
  exact C_of_registers hκ x l m (persist hS ht0 ht hl) (persist hS ht0 ht hm)

/-- **No relative permutation in the lasting regime of a new −C model**: no two replays from
`N` on carry map registrations, so `relPerm` has no arguments there. -/
theorem minusC_no_relPerm {s : System} (h : Sat minusC s) (h6 : ¬ Sat six s) :
    ∃ N, ∀ t₁ t₂, N ≤ t₁ → N ≤ t₂ → ∀ k₁ k₂ : s.Ω → s.Λ,
      ¬ (Registers s t₁ k₁ ∧ Registers s t₂ k₂) := by
  obtain ⟨N, hN⟩ := minusC_eventually_no_map h h6
  exact ⟨N, fun t₁ _ h₁ _ k₁ _ hk => hN t₁ h₁ ⟨k₁, hk.1⟩⟩

/-- A static model without C: `false` carries marks 0 and 2, `true` carries mark 1, at every
replay. -/
abbrev twoMarks : System := ⟨Bool, ℕ, fun x l _ => l ≤ 2 ∧ (l % 2 = 1 ↔ x = true)⟩

theorem twoMarks_minusC : Sat minusC twoMarks := by
  refine ⟨⟨false, true, by decide⟩,
    ⟨0, fun t _ x y l hx hy => Bool.eq_iff_iff.2 (hx.2.symm.trans hy.2)⟩,
    ⟨0, fun t _ => ⟨List.range 3, fun x l h => ?_⟩⟩, trivial,
    ⟨0, fun t _ x => ⟨if x then 1 else 0, ?_⟩⟩, ⟨0, fun t _ x l h => h⟩⟩
  · have := h.1
    simp only [List.mem_range]
    omega
  · cases x <;> simp

theorem twoMarks_not_six : ¬ Sat six twoMarks := by
  rintro ⟨-, -, -, ⟨N, hC⟩, -, -⟩
  have : (0 : ℕ) = 2 := hC N le_rfl false 0 2 ⟨by omega, by simp⟩ ⟨le_rfl, by simp⟩
  omega

theorem twoMarks_static : ToE.Development.EventuallyStatic twoMarks :=
  ⟨0, fun _ _ _ _ => Iff.rfl⟩

/-- **Lasting change without C is contingent**: `twoMarks` is a new −C model that is static,
`accum` a new −C model that never settles. In both, the late registration is not a map, and any
lasting change is monotone and never returns (`ConditionNeighbourhood.no_return`). -/
theorem minusC_lasting_contingent :
    (Sat minusC twoMarks ∧ ¬ Sat six twoMarks ∧ ToE.Development.EventuallyStatic twoMarks) ∧
      (Sat minusC accum ∧ ¬ Sat six accum ∧ ¬ ToE.Development.EventuallyStatic accum) :=
  ⟨⟨twoMarks_minusC, twoMarks_not_six, twoMarks_static⟩,
    ⟨accum_minusC, fun h => accum_not_C h.2.2.2.1, accum_not_static⟩⟩

/-! ### The "rows ≥ 1" cone -/

variable {n : Type} [Fintype n] [DecidableEq n]

variable (n) in
/-- Without C (a possibility may carry several marks), with R (each mark used at most once):
rows sum to at least one, columns to at most one. -/
def Kacc : Set (E n) := {x | (∀ p, 0 ≤ x p) ∧ (∀ i, 1 ≤ rowSum x i) ∧ ∀ j, colSum x j ≤ 1}

/-- **On square registrations the accumulating cone collapses to K**: with as many marks as
possibilities, no possibility can carry more than its one mark. -/
theorem Kacc_eq_K : Kacc n = K n := by
  ext x
  rw [K_eq]
  constructor
  · rintro ⟨h0, hr, hc⟩
    have hs : ∑ i, rowSum x i = ∑ j, colSum x j := by rw [sum_rowSum, sum_colSum]
    have hc1 : ∀ j, colSum x j = 1 := eq_one_of_le hc (by
      rw [← hs]; have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hr i; simpa using this)
    have hr1 : ∀ i, rowSum x i = 1 := eq_one_of_ge hr (by rw [hs]; simp [hc1])
    exact ⟨h0, hr1, hc1⟩
  · rintro ⟨h0, hr, hc⟩
    exact ⟨h0, fun i => (hr i).ge, fun j => (hc j).le⟩

/-- On `n` possibilities and `m` marks: a nonnegative registration with every row at least one
and every column at most one needs `n ≤ m`; if some possibility genuinely accumulates (row sum at
least two), it needs `n + 1 ≤ m`. -/
theorem acc_rect {m : Type} [Fintype m] (x : n → m → ℝ) (hr : ∀ i, 1 ≤ ∑ j, x i j)
    (hc : ∀ j, ∑ i, x i j ≤ 1) :
    Fintype.card n ≤ Fintype.card m ∧ ((∃ i, 2 ≤ ∑ j, x i j) → Fintype.card n + 1 ≤ Fintype.card m) := by
  have hcols : ∑ j, ∑ i, x i j ≤ Fintype.card m := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hc j; simpa using this
  have hswap : ∑ i, ∑ j, x i j = ∑ j, ∑ i, x i j := Finset.sum_comm
  refine ⟨?_, ?_⟩
  · have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hr i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this.trans (hswap ▸ hcols)
  · rintro ⟨i0, hi0⟩
    have hsplit : ∑ i, ∑ j, x i j = ∑ j, x i0 j + ∑ i ∈ Finset.univ.erase i0, ∑ j, x i j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
    have hrest := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ.erase i0) => hr i
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
      nsmul_eq_mul, mul_one] at hrest
    have hcard : 1 ≤ Fintype.card n := Fintype.card_pos_iff.2 ⟨i0⟩
    have : ((Fintype.card n - 1 : ℕ) : ℝ) = (Fintype.card n : ℝ) - 1 := by
      rw [Nat.cast_sub hcard]; simp
    rw [this] at hrest
    have : (Fintype.card n : ℝ) + 1 ≤ Fintype.card m := by linarith
    exact_mod_cast this

end MinusC

/-! ## 3. Without A: infinite possibilities -/

section MinusA

open ToE.SixConditions ToE.ConditionNeighbourhood ToE.SpineInterface

/-- **The new −A models are infinite** (`minusA_six_iff_finite`). -/
theorem minusA_new_infinite {s : System} (h : Sat minusA s) (h6 : ¬ Sat six s) :
    Infinite s.Ω :=
  not_finite_iff_infinite.1 fun hf => h6 ((minusA_six_iff_finite h).2 hf)

/-- **A pure-shift reference**: `zshift` is a new −A model whose reference permutation has no
finite cycle (`zshift_aperiodic`). -/
theorem zshift_new : Sat minusA zshift ∧ ¬ Sat six zshift ∧
    ∀ k : ℕ, 0 < k → ∀ x : ℤ,
      (relPerm id (fun x : ℤ => x + 1) Function.injective_id succ_injective zshift_range ^ k) x
        ≠ x := by
  refine ⟨zshift_minusA, fun h => ?_, zshift_aperiodic⟩
  have := (minusA_six_iff_finite zshift_minusA).1 h
  exact not_finite ℤ

/-! ### τ for a permutation of an infinite set, on real functions -/

variable {X : Type*}

/-- `τ_g f = f ∘ g⁻¹ - f ∘ g`: the coupling of a permutation `g` on real functions (on
`X = Ω × Ω` with `g = σ × σ` this is `SpineJoin.tau`). -/
def Tg (g : Equiv.Perm X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f p := f (g.symm p) - f (g p)
  map_add' f f' := by funext p; simp; ring
  map_smul' c f := by funext p; simp; ring

theorem Tg_apply (g : Equiv.Perm X) (f : X → ℝ) (p : X) : Tg g f p = f (g.symm p) - f (g p) :=
  rfl

/-- One step of the top-level argument: with a height `h` raised by one by `g`, τ_g moves the
top of a state up by one, keeping its value. -/
theorem Tg_top (g : Equiv.Perm X) (h : X → ℤ) (hg : ∀ x, h (g x) = h x + 1) (f : X → ℝ)
    (m : ℤ) (p0 : X) (hvan : ∀ x, m < h x → f x = 0) (hp0 : h p0 = m) :
    (∀ x, m + 1 < h x → Tg g f x = 0) ∧ Tg g f (g p0) = f p0 ∧ h (g p0) = m + 1 := by
  have hinv : ∀ x, h (g.symm x) = h x - 1 := fun x => by
    have := hg (g.symm x); rw [Equiv.apply_symm_apply] at this; linarith
  refine ⟨fun x hx => ?_, ?_, by rw [hg, hp0]⟩
  · rw [Tg_apply, hvan _ (by rw [hinv]; linarith), hvan _ (by rw [hg]; linarith), sub_zero]
  · rw [Tg_apply, Equiv.symm_apply_apply, hvan (g (g p0)) (by rw [hg, hg, hp0]; linarith),
      sub_zero]

theorem Tg_pow_top (g : Equiv.Perm X) (h : X → ℤ) (hg : ∀ x, h (g x) = h x + 1) (f : X → ℝ)
    (m : ℤ) (p0 : X) (hvan : ∀ x, m < h x → f x = 0) (hp0 : h p0 = m) (k : ℕ) :
    (∀ x, m + k < h x → (Tg g ^ k) f x = 0) ∧ (Tg g ^ k) f ((g ^ k) p0) = f p0 ∧
      h ((g ^ k) p0) = m + k := by
  induction k with
  | zero => simpa using ⟨hvan, hp0⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := Tg_top g h hg _ _ _ ih.1 ih.2.2
    rw [pow_succ', Module.End.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih.2.1]
    refine ⟨fun x hx => h1 x (by push_cast at hx; linarith), h2, by rw [h3]; push_cast; ring⟩

/-- A finite-dimensional space of finitely supported functions has a common finite support. -/
theorem common_support (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V]
    (hfin : ∀ f ∈ V, (Function.support f).Finite) :
    ∃ S : Set X, S.Finite ∧ ∀ f ∈ V, ∀ x, f x ≠ 0 → x ∈ S := by
  set b := Module.finBasis ℝ V
  refine ⟨⋃ i, Function.support (b i : X → ℝ), Set.finite_iUnion fun i => hfin _ (b i).2,
    fun f hf x hx => ?_⟩
  have hsum := congrArg (fun v : V => (v : X → ℝ) x) (b.sum_repr ⟨f, hf⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hsum
  rw [← hsum] at hx
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact Set.mem_iUnion.2 ⟨i, right_ne_zero_of_mul hi⟩

/-- **No finite-dimensional invariant subspace of finitely supported states.** If `g` raises a
height `h : X → ℤ` by one, every finite-dimensional τ_g-invariant space of finitely supported
real functions is zero. In particular τ_g has no finite-dimensional sector on which a nonzero
complex structure built from it could act. -/
theorem no_finite_invariant (g : Equiv.Perm X) (h : X → ℤ) (hg : ∀ x, h (g x) = h x + 1)
    (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V]
    (hfin : ∀ f ∈ V, (Function.support f).Finite) (hinv : ∀ f ∈ V, Tg g f ∈ V) : V = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hne
  obtain ⟨S, hS, hSV⟩ := common_support V hfin
  obtain ⟨H, hH⟩ : ∃ H : ℤ, ∀ x ∈ S, h x ≤ H := by
    obtain ⟨H, hH⟩ := (hS.image h).bddAbove
    exact ⟨H, fun x hx => hH ⟨x, hx, rfl⟩⟩
  have hsupp : (Function.support f).Nonempty := Function.support_nonempty_iff.2 hne
  obtain ⟨p0, hp0, hmax⟩ := (hfin f hf).toFinset.exists_max_image h
    (by simpa using hsupp)
  rw [Set.Finite.mem_toFinset] at hp0
  have hvan : ∀ x, h p0 < h x → f x = 0 := fun x hx => by
    by_contra hfx
    have := hmax x (by rw [Set.Finite.mem_toFinset]; exact hfx)
    linarith
  have hiter : ∀ k : ℕ, (Tg g ^ k) f ∈ V := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hinv _ ih
  set k : ℕ := (H - h p0 + 1).toNat
  obtain ⟨-, h2, h3⟩ := Tg_pow_top g h hg f (h p0) p0 hvan rfl k
  have hmem := hSV _ (hiter k) ((g ^ k) p0) (by rw [h2]; exact hp0)
  have := hH _ hmem
  rw [h3] at this
  have : ((H - h p0 + 1).toNat : ℤ) = H - h p0 + 1 := Int.toNat_of_nonneg (by
    have := hH _ (hSV f hf p0 hp0); linarith)
  omega

/-- The shift on ℤ. -/
abbrev zs : Equiv.Perm ℤ := Equiv.addRight 1

/-- **The pure shift on ℤ: no finite-dimensional τ-sector of finitely supported states**, on
possibilities (`ℤ`) and on spine states (`ℤ × ℤ`, σ × σ). -/
theorem shift_no_sector :
    (∀ (V : Submodule ℝ (ℤ → ℝ)) [FiniteDimensional ℝ V],
      (∀ f ∈ V, (Function.support f).Finite) → (∀ f ∈ V, Tg zs f ∈ V) → V = ⊥) ∧
    (∀ (V : Submodule ℝ (ℤ × ℤ → ℝ)) [FiniteDimensional ℝ V],
      (∀ f ∈ V, (Function.support f).Finite) → (∀ f ∈ V, Tg (zs.prodCongr zs) f ∈ V) →
        V = ⊥) :=
  ⟨fun V _ hfin hinv => no_finite_invariant zs id (fun _ => rfl) V hfin hinv,
    fun V _ hfin hinv => no_finite_invariant _ Prod.fst (fun _ => rfl) V hfin hinv⟩

/-- A 3-periodic pattern. -/
def pat (x : ℤ) : ℝ := if x % 3 = 0 then 1 else if x % 3 = 1 then -1 else 0

/-- The periodic spine state `v(x, y) = pat x`. -/
def vper : ℤ × ℤ → ℝ := fun p => pat p.1

theorem pat_sum (x : ℤ) : pat (x - 2) + pat (x + 2) - 2 * pat x = -3 * pat x := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h | h | h
  · have h1 : (x - 2) % 3 = 1 := by omega
    have h2 : (x + 2) % 3 = 2 := by omega
    simp [pat, h, h1, h2]; norm_num
  · have h1 : (x - 2) % 3 = 2 := by omega
    have h2 : (x + 2) % 3 = 0 := by omega
    simp [pat, h, h1, h2]; norm_num
  · have h1 : (x - 2) % 3 = 0 := by omega
    have h2 : (x + 2) % 3 = 1 := by omega
    simp [pat, h, h1, h2]

/-- **Outside finite support the pure shift does have a sector**: the 3-periodic spine state
`vper` is not zero and `τ² vper = -3 vper`, so on `span {vper, τ vper}` the map `J = τ/√3`
satisfies `J² = -1`. -/
theorem periodic_sector :
    vper ≠ 0 ∧ Tg (zs.prodCongr zs) (Tg (zs.prodCongr zs) vper) = (-3 : ℝ) • vper ∧
      ∀ w ∈ ({vper, Tg (zs.prodCongr zs) vper} : Set (ℤ × ℤ → ℝ)),
        ((Real.sqrt 3)⁻¹ • Tg (zs.prodCongr zs)) (((Real.sqrt 3)⁻¹ • Tg (zs.prodCongr zs)) w) =
          -w := by
  have hT : Tg (zs.prodCongr zs) (Tg (zs.prodCongr zs) vper) = (-3 : ℝ) • vper := by
    funext p
    simp only [Tg_apply, Pi.smul_apply, smul_eq_mul, vper, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Prod.map, zs,
      Equiv.coe_addRight, Equiv.addRight_symm, Equiv.coe_addRight]
    have := pat_sum p.1
    rw [show p.1 + -1 + -1 = p.1 - 2 by ring, show p.1 + 1 + 1 = p.1 + 2 by ring]
    have e1 : pat (p.1 + -1 + 1) = pat p.1 := by congr 1; ring
    have e2 : pat (p.1 + 1 + -1) = pat p.1 := by congr 1; ring
    rw [e1, e2]
    linarith
  have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (1 / 3 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  refine ⟨fun h => ?_, hT, fun w hw => ?_⟩
  · have := congrFun h (0, 0); simp [vper, pat] at this
  · simp only [LinearMap.smul_apply, map_smul, smul_smul, h3]
    rcases hw with rfl | rfl
    · rw [hT, smul_smul]; norm_num
    · rw [hT, map_smul, smul_smul]
      norm_num

/-! ### A −A model with a finite-cycle reference -/

/-- A permutation of ℤ with the three-cycle `0 → 1 → 2 → 0`, fixing every other integer. -/
def g3 : Equiv.Perm ℤ := Equiv.swap 0 1 * Equiv.swap 1 2

theorem g3_0 : g3 0 = 1 := by decide
theorem g3_1 : g3 1 = 2 := by decide
theorem g3_2 : g3 2 = 0 := by decide

/-- Registration `g3` at replay 0, the identity afterwards, on the integers. -/
abbrev zcyc : System := ⟨ℤ, ℤ, fun x l t => if t = 0 then l = g3 x else l = x⟩

theorem zcyc_reg (t : ℕ) (ht : 1 ≤ t) (x l : ℤ) : zcyc.reg x l t ↔ l = x := by
  show (if t = 0 then l = g3 x else l = x) ↔ l = x
  simp [show t ≠ 0 by omega]

theorem zcyc_minusA : Sat minusA zcyc := by
  refine ⟨⟨0, 1, by decide⟩, ⟨1, fun t ht x y l hx hy => ?_⟩, trivial,
    ⟨1, fun t ht x l m hl hm => ?_⟩, ⟨1, fun t ht x => ⟨x, (zcyc_reg t ht x x).2 rfl⟩⟩,
    ⟨1, fun t ht x l h => (zcyc_reg (t + 1) (by omega) x l).2 ((zcyc_reg t ht x l).1 h)⟩⟩
  · rw [zcyc_reg t ht] at hx hy
    exact hx.symm.trans hy
  · rw [zcyc_reg t ht] at hl hm
    exact hl.trans hm.symm

theorem zcyc_range : Set.range (id : ℤ → ℤ) = Set.range ⇑g3 := by
  rw [Set.range_id, g3.surjective.range_eq]

/-- The finite sector `{0, 1, 2}`. -/
def F3 : Finset ℤ := {0, 1, 2}

theorem g3_inv_F3 (x : ℤ) : x ∈ F3 ↔ g3⁻¹ x ∈ F3 := by
  constructor
  · intro hx
    simp only [F3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro hx
    by_contra hn
    have hfix : g3 x = x := by
      simp only [F3, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [g3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hn.1, hn.2.1, hn.2.2]
    have : g3⁻¹ x = x := by rw [Equiv.Perm.inv_eq_iff_eq, hfix]
    rw [this] at hx
    exact hn hx

/-- The reference restricted to the finite sector. -/
def σF : Equiv.Perm F3 := (g3⁻¹).subtypePerm fun x => (g3_inv_F3 x).symm

/-- **A −A model with a finite-cycle reference has the native complex structure on its finite
sector.** `zcyc` is a new −A model (infinitely many possibilities); its native reference (the
relative permutation from the replay-0 registration to the settled one) is `g3⁻¹`; restricted to
the invariant sector `{0, 1, 2}` it is a three-cycle, so the finite theory gives `J ≠ 0` there
(`NativeComplex.spine_J_ne_zero_iff`) and lasting motion (`LastingDynamics.spine_lasting_iff`). -/
theorem zcyc_sector :
    Sat minusA zcyc ∧ ¬ Sat six zcyc ∧
      relPerm id ⇑g3 Function.injective_id g3.injective zcyc_range = g3⁻¹ ∧
      ToE.NativeComplex.polarJ (ToE.NativeComplex.skew_Tσ σF) ≠ 0 := by
  refine ⟨zcyc_minusA, fun h => ?_, ?_, ?_⟩
  · have := (minusA_six_iff_finite zcyc_minusA).1 h
    exact not_finite ℤ
  · refine Equiv.ext fun x => g3.injective ?_
    rw [relPerm_spec id (⇑g3) Function.injective_id g3.injective zcyc_range]
    simp
  · rw [ToE.NativeComplex.spine_J_ne_zero_iff]
    refine ⟨⟨0, by simp [F3]⟩, fun h => ?_⟩
    have := congrArg Subtype.val h
    simp only [σF, Equiv.Perm.subtypePerm_apply] at this
    have h1 : g3⁻¹ (0 : ℤ) = 2 := by rw [Equiv.Perm.inv_eq_iff_eq, g3_2]
    have h2 : g3⁻¹ (2 : ℤ) = 1 := by rw [Equiv.Perm.inv_eq_iff_eq, g3_1]
    rw [h1, h2] at this
    exact absurd this (by decide)

end MinusA


/-! ## 4. Without R: the fibre symmetry -/

section MinusR

open ToE.SixConditions ToE.ConditionNeighbourhood ToE.SpineInterface

/-- The fibre group of a count κ: the permutations of the possibilities that preserve it, i.e.
`∏ Sym(fibres)`. -/
def fibreGroup {Ω Λ : Type*} (κ : Ω → Λ) : Subgroup (Equiv.Perm Ω) where
  carrier := {g | ∀ x, κ (g x) = κ x}
  mul_mem' {a b} ha hb x := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Equiv.Perm.mul_apply, ha, hb]
  one_mem' _ := rfl
  inv_mem' {a} ha x := by
    simp only [Set.mem_ofPred_eq] at *
    have := ha (a⁻¹ x)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
    exact this.symm

theorem mem_fibreGroup {Ω Λ : Type*} (κ : Ω → Λ) (g : Equiv.Perm Ω) :
    g ∈ fibreGroup κ ↔ ∀ x, κ (g x) = κ x := Iff.rfl

/-- **The registration determines σ iff it is injective**: the fibre group is trivial iff κ is
injective. -/
theorem fibreGroup_eq_bot_iff {Ω Λ : Type*} [DecidableEq Ω] (κ : Ω → Λ) :
    fibreGroup κ = ⊥ ↔ Function.Injective κ := by
  constructor
  · intro h a b hab
    by_contra hne
    have hmem : Equiv.swap a b ∈ fibreGroup κ := fun x => by
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hab]
      · rw [h2, hab]
      · rfl
    rw [h, Subgroup.mem_bot] at hmem
    have := congrArg (fun g : Equiv.Perm Ω => g a) hmem
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at this
    exact hne this.symm
  · intro hk
    rw [Subgroup.eq_bot_iff_forall]
    exact fun g hg => Equiv.ext fun x => hk (hg x)

/-- Every element of the fibre group preserves a registration by κ. -/
theorem fibre_preserves {s : System} {t : ℕ} {κ : s.Ω → s.Λ} (h : Registers s t κ)
    {g : Equiv.Perm s.Ω} (hg : g ∈ fibreGroup κ) (x : s.Ω) (l : s.Λ) :
    s.reg (g x) l t ↔ s.reg x l t := by
  rw [h, h, hg x]

/-- The centre of `Sym(3)` is trivial. -/
theorem center_three : ∀ g : Equiv.Perm (Fin 3), (∀ h : Equiv.Perm (Fin 3), h⁻¹ * g * h = g) →
    g = 1 := by decide

/-- A rule assigning a permutation to a count, covariantly under relabelling the possibilities
(the only data a native derivation from the registration has). -/
def Covariant {Λ : Type*} {n : ℕ} (Φ : (Fin n → Λ) → Equiv.Perm (Fin n)) : Prop :=
  ∀ (κ : Fin n → Λ) (h : Equiv.Perm (Fin n)), Φ (κ ∘ h) = h⁻¹ * Φ κ * h

/-- **A native (covariant) derivation of σ from a one-fibre count gives the identity** (`n = 3`):
so it gives no coupling and no complex structure. -/
theorem covariant_one {Λ : Type*} (Φ : (Fin 3 → Λ) → Equiv.Perm (Fin 3)) (hΦ : Covariant Φ)
    (l : Λ) : Φ (fun _ => l) = 1 :=
  center_three _ fun h => (hΦ (fun _ => l) h).symm

/-! ### The fibre coupling on `Fin 3 × Unit` (one fibre, one mark) -/

/-- Fibre spine states: possibilities `Fin 3`, the one mark. -/
abbrev EF := EuclideanSpace ℝ (Fin 3 × Unit)

/-- The fibre self-action `g × 1`. -/
def selfF (g : Equiv.Perm (Fin 3)) : EF ≃ₗᵢ[ℝ] EF :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (g.prodCongr (1 : Equiv.Perm Unit))

/-- The fibre coupling `τ = A − A⋆` with `A = (g × 1)⁎`. -/
def tauF (g : Equiv.Perm (Fin 3)) : EF →L[ℝ] EF :=
  (selfF g).toContinuousLinearEquiv.toContinuousLinearMap -
    (selfF g).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem tauF_skew (g : Equiv.Perm (Fin 3)) (x : EF) : ⟪tauF g x, x⟫_ℝ = 0 := by
  have h : ⟪selfF g x, x⟫_ℝ = ⟪(selfF g).symm x, x⟫_ℝ :=
    calc ⟪selfF g x, x⟫_ℝ = ⟪selfF g x, selfF g ((selfF g).symm x)⟫_ℝ := by
          rw [(selfF g).apply_symm_apply]
      _ = ⟪x, (selfF g).symm x⟫_ℝ := (selfF g).inner_map_map _ _
      _ = ⟪(selfF g).symm x, x⟫_ℝ := real_inner_comm _ _
  simp [tauF, inner_sub_left, h]

theorem tauF_apply (g : Equiv.Perm (Fin 3)) (y : EF) (a : Fin 3) (u : Unit) :
    tauF g y (a, u) = y (g.symm a, u) - y (g a, u) := by
  simp [tauF, selfF, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- The fibre coupling as a linear map. -/
def TF (g : Equiv.Perm (Fin 3)) : EF →ₗ[ℝ] EF := (tauF g).toLinearMap

theorem TF_apply (g : Equiv.Perm (Fin 3)) (y : EF) (a : Fin 3) (u : Unit) :
    TF g y (a, u) = y (g.symm a, u) - y (g a, u) := tauF_apply g y a u

theorem skew_TF (g : Equiv.Perm (Fin 3)) : ToE.NativeComplex.Skew (TF g) := tauF_skew g

/-- The non-involutive fibre permutation: the three-cycle. -/
abbrev c3 : Equiv.Perm (Fin 3) := finRotate 3

theorem c3_cube : c3 ^ 3 = 1 := by decide

theorem c3_not_inv : c3 (c3 0) ≠ 0 := by decide

/-- With the identity in the fibre the coupling vanishes. -/
theorem TF_one : TF 1 = 0 := by
  refine LinearMap.ext fun y => ?_
  ext ⟨a, u⟩
  rw [TF_apply]; simp only [Equiv.Perm.one_apply, LinearMap.zero_apply, PiLp.zero_apply]
  exact sub_self _

/-- **One frequency**: `τ³ = -3 τ` for the fibre three-cycle. -/
theorem TF_cube : TF c3 * TF c3 * TF c3 = -(3 : ℝ) • TF c3 := by
  refine LinearMap.ext fun y => ?_
  ext ⟨a, u⟩
  simp only [Module.End.mul_apply, LinearMap.smul_apply, PiLp.smul_apply, TF_apply,
    ToE.NativeComplex.symm_apply3 c3 c3_cube, ToE.NativeComplex.cube_apply c3 c3_cube,
    smul_eq_mul]
  ring

theorem spec_F {μ : ℝ} (hμ : μ ∈ ToE.NativeComplex.spec (skew_TF c3)) : μ = 0 ∨ μ = -3 := by
  obtain ⟨v, hv0, hv⟩ := ToE.NativeComplex.exists_eigvec (skew_TF c3) hμ
  have h := congrArg (fun F => F v) TF_cube
  simp only [Module.End.mul_apply, LinearMap.smul_apply] at h
  rw [Module.End.mul_apply] at hv
  rw [hv, map_smul] at h
  have h' : (μ + 3) • TF c3 v = 0 := by rw [add_smul, h]; simp
  rcases smul_eq_zero.1 h' with h1 | h1
  · right; linarith
  · left
    rw [h1, map_zero] at hv
    exact (smul_eq_zero.1 hv.symm).resolve_right hv0

/-- **The fibre complex structure is `J = τ/√3`** (polar part of τ, single frequency `√3`). -/
theorem polarJ_F : ToE.NativeComplex.polarJ (skew_TF c3) = (Real.sqrt 3)⁻¹ • TF c3 := by
  rw [ToE.NativeComplex.polarJ_single (skew_TF c3) (fun μ hμ => spec_F hμ),
    ToE.NativeComplex.gInv, neg_neg]

/-- `J² = -1` on the lasting sector `range τ`. -/
theorem JF_sq (x : EF) (hx : x ∈ LinearMap.range (TF c3)) :
    ToE.NativeComplex.polarJ (skew_TF c3) (ToE.NativeComplex.polarJ (skew_TF c3) x) = -x :=
  ToE.NativeComplex.cs_range _ (ToE.NativeComplex.isCS_gInv _) hx

/-- The constant fibre state. -/
def oneF : EF := WithLp.toLp 2 fun _ => 1

theorem oneF_ne : oneF ≠ 0 := fun h => by
  have := congrArg (fun y : EF => y (0, ())) h
  simp [oneF] at this

theorem TF_ne : TF c3 ≠ 0 := fun h => by
  have := congrArg (fun F : EF →ₗ[ℝ] EF => F (EuclideanSpace.single (2, ()) 1) (0, ())) h
  simp only [TF_apply, LinearMap.zero_apply, PiLp.zero_apply] at this
  have e1 : c3.symm 0 = 2 := by decide
  have e2 : c3 0 = 1 := by decide
  rw [e1, e2, PiLp.single_apply, PiLp.single_apply] at this
  simp at this

theorem JF_ne : ToE.NativeComplex.polarJ (skew_TF c3) ≠ 0 := by
  rw [Ne, ToE.NativeComplex.polarJ_eq_zero_iff]; exact TF_ne

theorem ker_TF (y : EF) : TF c3 y = 0 ↔ ∃ a : ℝ, a • oneF = y := by
  constructor
  · intro hy
    have h0 := congrArg (fun z : EF => z (0, ())) hy
    have h1 := congrArg (fun z : EF => z (1, ())) hy
    simp only [TF_apply, PiLp.zero_apply] at h0 h1
    have e0 : c3.symm 0 = 2 := by decide
    have e1 : c3 0 = 1 := by decide
    have e2 : c3.symm 1 = 0 := by decide
    have e3 : c3 1 = 2 := by decide
    rw [e0, e1] at h0
    rw [e2, e3] at h1
    refine ⟨y (0, ()), ?_⟩
    ext ⟨i, u⟩
    cases u
    simp only [PiLp.smul_apply, oneF, smul_eq_mul, mul_one]
    fin_cases i
    · rfl
    · show y (0, ()) = y (1, ()); linarith
    · show y (0, ()) = y (2, ()); linarith
  · rintro ⟨a, rfl⟩
    rw [map_smul]
    have : TF c3 oneF = 0 := by
      ext ⟨i, u⟩
      simp [TF_apply, oneF]
    rw [this, smul_zero]

/-- **Rank of the fibre coupling**: the lasting sector `range τ` has real dimension 2 (one
complex dimension), the kernel is the constant line. -/
theorem finrank_range_F : Module.finrank ℝ (LinearMap.range (TF c3)) = 2 := by
  have hker : LinearMap.ker (TF c3) = Submodule.span ℝ {oneF} := by
    ext y
    rw [LinearMap.mem_ker, ker_TF, Submodule.mem_span_singleton]
  have h := LinearMap.finrank_range_add_finrank_ker (TF c3)
  rw [hker, finrank_span_singleton oneF_ne] at h
  simp only [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit] at h
  omega

/-- The row constraint on fibre states (every possibility registered once, completely). -/
def RowF : Set EF := {y | ∀ i, ∑ u : Unit, y (i, u) = 1}

/-- **The row constraint fixes the state completely**: its only point is the constant state,
which lies in `ker τ`; its single column carries weight 3 (the column constraint of K fails),
and the τ replay leaves it fixed for every λ. -/
theorem rowF_fixed (lam : ℝ) :
    RowF = {oneF} ∧ TF c3 oneF = 0 ∧ ∑ i : Fin 3, oneF (i, ()) = 3 ∧
      ToE.ParityAndReversibility.replay (tauF c3) (tauF_skew c3) lam oneF = oneF := by
  have hT : TF c3 oneF = 0 := (ker_TF oneF).2 ⟨1, one_smul _ _⟩
  refine ⟨?_, hT, by simp [oneF], ?_⟩
  · ext y
    simp only [RowF, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fintype.univ_unit,
      Finset.sum_singleton]
    constructor
    · intro h; ext ⟨i, u⟩; cases u; simp [oneF, h i]
    · rintro rfl i; simp [oneF]
  · exact (ToE.ParityAndReversibility.replay_unique _ _ lam oneF oneF
      (by rw [show tauF c3 oneF = TF c3 oneF from rfl, hT, smul_zero, add_zero])).symm

/-- **−R: σ is not fixed by the record (irreducible).** In `fib 3` (one fibre of three
possibilities) the registration is preserved at every replay by the identity and by the
three-cycle alike; the identity gives the zero coupling (no J), the three-cycle a nonzero one
with `J² = -1` on a two-dimensional sector. A covariant rule from the record selects the
identity (`covariant_one`). -/
theorem minusR_irreducible :
    Sat minusR (fib 3) ∧
      (∀ x l t, (fib 3).reg ((1 : Equiv.Perm (Fin 3)) x) l t ↔ (fib 3).reg x l t) ∧
      (∀ x l t, (fib 3).reg (c3 x) l t ↔ (fib 3).reg x l t) ∧
      c3 ∈ fibreGroup (fun _ : Fin 3 => ()) ∧
      TF 1 = 0 ∧ ToE.NativeComplex.polarJ (skew_TF c3) ≠ 0 :=
  ⟨fib_minusR 3 (by norm_num), fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ => rfl, TF_one,
    JF_ne⟩

end MinusR

end ToE.NeighbourhoodCases

end
