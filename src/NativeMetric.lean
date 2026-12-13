import Mathlib
import CompatibilityLevels
import TraceNormalisation
import StatusStructure

/-!
# L14 under the native symmetry: the coupling metric is not selected

`TraceNormalisation` derives sin²θ = 3/8 from L14: one coupling metric invariant under SU(5),
hence under every permutation of the five modes, hence the equal-trace form on the Cartan
generators. `CompatibilityLevels` and `ParticleHole` show that natively R, C and F are told apart:
no native automorphism moves them (`NativeAut.fix_dynamical`) and the native compatibility algebra
is `u(2) ⊕ u(1)³`. This file asks what L14 says when "invariant" means invariant under the native
symmetry instead of SU(5).

Modes are in the order (E, R, A, C, F); support {E, A}, dynamical {R, C, F}. A native
automorphism with mode permutation `p` and particle–hole flags `c` acts on a diagonal one-body
generator `Σ xᵢ nᵢ` by `xᵢ ↦ ±x_{p i}`, with − where `c i` holds (`cartan`; particle–hole
conjugation sends nᵢ to 1 − nᵢ, and the constant is dropped). That is the modelling step.

## Results (all proved in Lean)

1. **The native action on the Cartan.** `cartan_cases`: on every standard frame each native
   automorphism acts either trivially or as `tauEA`, the E ↔ A exchange with particle–hole
   conjugation on both support modes. `tauAut`, `tauAut_cartan`: with finitely many marks
   `tauEA` is realised (A holds on every snapshot, so ¬A, like E, is constant). `fix_E_infinite`:
   with infinitely many marks no native automorphism moves E, so the action is trivial. The plain
   E ↔ A swap is never native; it is a symmetry of the algebra `u(2)` only (its Weyl group,
   `swapEA`).
2. **Native-invariant forms.** `nativeInvariant_iff`: native invariance of a bilinear form on the
   Cartan generators is exactly `tauEA` invariance. `tauInvariant_iff`: in coordinates,
   M₀₀ = M₂₂, M₀₂ = M₂₀, and the support–dynamical cross terms are odd under E ↔ A; the dynamical
   3 × 3 block is free (17 free entries of 25). Diagonal forms: `diag_native_iff`, native iff
   w_E = w_A, with w_R, w_C, w_F and w_s = w_E = w_A free. `trace_form_native`: L14's form is one
   point of this space. `native_not_trace`: a native form that is not a multiple of the trace form
   on traceless generators.
3. **The weak angle.** `hyper_eq`: in every world satisfying the laws the hypercharge is
   (1/2, −1/3, 1/2, −1/3, −1/3). `sin2_formula`, `sin2_world`: with c² = ⟨T₃, T₃⟩ / ⟨Y, Y⟩
   (the convention of `weak_angle_L14`), positive native diagonal weights give
   sin²θ = 9 w_s / (18 w_s + 2 (w_R + w_C + w_F)). `sin2_equal`: equal weights give 3/8.
   `sin2_split`, `sin2_split_two`: the split form gives 3κ/(6κ + 2), 3/7 at κ = 2.
   `sin2_range`, `sin2_surj`: the values over positive weights are exactly the rationals in
   (0, 1/2). `sin2_eq_38_iff`: 3/8 exactly when w_R + w_C + w_F = 3 w_s.
4. **Candidate native selectors.**
   * The signed status symmetry τ of `StatusStructure` (swap A and F, complement C), carried to
     the modes by reading coordinate O as E: `diag_tauS_iff`, a diagonal form is τ-invariant iff
     w_A = w_F; `tauS_not_selecting`: native and τ-invariant forms give 3/8 and 9/26.
   * The Weyl group of `u(2) ⊕ u(1)³`: `diag_weyl_iff`, the same family w_E = w_A.
   * Burden isotropy (α‖M‖² read on the five modes): `isotropic_forces_38`, invariance under all
     mode permutations forces equal weights and 3/8; but `swapRC_not_native`, the permutations it
     needs are not native. So burden weighting selects 3/8 only by re-importing the S₅ symmetry
     the native structure lacks.
   * Anomaly freedom: `anomaly_does_not_select`, it does not involve the metric.
5. **Anomalies of the native extra U(1)s.** `anomaly_linear`, `anomaly_trilinear`: on the 16
   (the even occupation sector) every traceless diagonal charge has zero gravitational trace, and
   every trilinear trace of traceless diagonal charges vanishes. `native_u1_anomaly_free`: for
   N_R − N_C and N_C − N_F, the gravitational, cubic, mixed with Y (both orderings), mixed with
   the support SU(2) through T₃², and mutual mixed traces all vanish. `nR_anomalous`: N_R alone
   (not traceless) has gravitational and cubic trace 8.
6. `L14_native_verdict` collects 2, 3 and 5.

## Verdict

Under the native symmetry the coupling metric is **not** selected. The native-invariant forms are
a 17-dimensional space (four free weights among diagonal ones); the equal-trace form is one point,
and sin²θ ranges over all of (0, 1/2), with 3/8 on the codimension-one locus
w_R + w_C + w_F = 3 w_s. No native condition tested selects that locus: the signed status
symmetry, the `u(2)` Weyl group and anomaly cancellation leave it free; burden isotropy selects it
only by assuming the permutations of R, C, F that native automorphisms exclude. The extra native
U(1)s are anomaly-free on the 16, so anomaly cancellation neither forbids gauging them nor explains
why only Y is gauged. L14 with sin²θ = 3/8 is therefore a pure postulate relative to the native
structure: it is the SU(5) (or larger) invariance assumption itself.

Scope: rational diagonal (Cartan) generators; forms as coefficient matrices on them; the
particle–hole action as a sign with the constant dropped (modelled); a standard frame (two
possibilities, two distinct marks). Cited, not formalised: sin²θ = c²/(1 + c²) from one kinetic
metric; Q = T₃ + Y; the T₃ placement on E and A; the identification of the status coordinate O
with the mode E when transporting τ; the reading of anomaly traces on the 16 as the gauge
anomalies (sums over states, so the SU(2) mixed anomaly appears through T₃²).
-/

namespace ToE.NativeMetric

open Finset ToE.SixConditions ToE.CompatibilityLevels ToE.M1FromCarrier ToE.DegenerateGenerator

/-! ## 1. How native automorphisms act on the Cartan generators -/

/-- The sign of a particle–hole flag. -/
def sgn (b : Bool) : ℚ := if b then -1 else 1

/-- The action of a native automorphism on a diagonal one-body generator `Σ xᵢ nᵢ`. -/
def cartan {Ω Λ : Type} (A : NativeAut Ω Λ) (x : Fin 5 → ℚ) : Fin 5 → ℚ :=
  fun i => sgn (A.c i) * x (A.p i)

/-- The E ↔ A exchange with particle–hole conjugation on both support modes. -/
def tauEA (x : Fin 5 → ℚ) : Fin 5 → ℚ := ![-x 2, x 1, -x 0, x 3, x 4]

section Native

variable {Ω Λ : Type}

theorem occE_zero (r : Ω → Λ → Prop) : occE Ω Λ 0 r ↔ Nonempty Ω := by simp [occE]
theorem occE_two (r : Ω → Λ → Prop) : occE Ω Λ 2 r ↔ ¬ snapA r := by simp [occE]

theorem snapA_emp : snapA (emp : Ω → Λ → Prop) := ⟨[], fun _ _ h => h.elim⟩

theorem p_cases (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m) (A : NativeAut Ω Λ) :
    A.p 1 = 1 ∧ A.p 3 = 3 ∧ A.p 4 = 4 ∧ A.c 1 = false ∧ A.c 3 = false ∧ A.c 4 = false ∧
    ((A.p 0 = 0 ∧ A.p 2 = 2) ∨ (A.p 0 = 2 ∧ A.p 2 = 0)) := by
  have F := A.fix_dynamical hO l m hlm
  obtain ⟨p1, c1⟩ := F 1 (by decide)
  obtain ⟨p3, c3⟩ := F 3 (by decide)
  obtain ⟨p4, c4⟩ := F 4 (by decide)
  refine ⟨p1, p3, p4, c1, c3, c4, ?_⟩
  have ne : ∀ a b : Fin 5, a ≠ b → A.p a ≠ A.p b := fun a b h e => h (A.p.injective e)
  have h01 := ne 0 1 (by decide); have h03 := ne 0 3 (by decide); have h04 := ne 0 4 (by decide)
  have h21 := ne 2 1 (by decide); have h23 := ne 2 3 (by decide); have h24 := ne 2 4 (by decide)
  have h02 := ne 0 2 (by decide)
  rw [p1] at h01 h21; rw [p3] at h03 h23; rw [p4] at h04 h24
  have key : ∀ a b : Fin 5, a ≠ 1 → a ≠ 3 → a ≠ 4 → b ≠ 1 → b ≠ 3 → b ≠ 4 → a ≠ b →
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by decide
  exact key _ _ h01 h03 h04 h21 h23 h24 h02

/-- **On a standard frame a native automorphism acts on the Cartan generators either trivially or
as `tauEA`.** -/
theorem cartan_cases (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m) (A : NativeAut Ω Λ) :
    cartan A = id ∨ cartan A = tauEA := by
  obtain ⟨p1, p3, p4, c1, c3, c4, hp⟩ := p_cases hO l m hlm A
  have hne : Nonempty Ω := by obtain ⟨a, -, -⟩ := hO; exact ⟨a⟩
  have hemp := A.map_emp hO
  have o0 := A.occ 0 emp
  have o2 := A.occ 2 emp
  rw [hemp] at o0 o2
  rcases hp with ⟨p0, p2⟩ | ⟨p0, p2⟩
  · rw [p0] at o0; rw [p2] at o2
    have c0 : A.c 0 = false := c_false o0
    have c2 : A.c 2 = false := c_false o2
    left; funext x i
    fin_cases i <;> simp [cartan, sgn, p0, p2, p1, p3, p4, c0, c2, c1, c3, c4]
  · rw [p0] at o0; rw [p2] at o2
    rw [occE_zero, occE_two] at o0
    rw [occE_zero, occE_two] at o2
    have c0 : A.c 0 = true := c_true' hne (fun h => h snapA_emp) o0
    have c2 : A.c 2 = true := c_true (fun h => h snapA_emp) hne o2
    right; funext x i
    fin_cases i <;> simp [cartan, tauEA, sgn, p0, p2, p1, p3, p4, c0, c2, c1, c3, c4]

/-- **With finitely many marks, `tauEA` is native**: the identity on snapshots, with E and A
exchanged and both particle–hole conjugated, is a native automorphism. -/
def tauAut [Fintype Λ] [Nonempty Ω] : NativeAut Ω Λ where
  Φ := Equiv.refl _
  p := Equiv.swap 0 2
  c := ![true, false, true, false, false]
  marks := fun _ _ => Iff.rfl
  occ := by
    have hA : ∀ r : Ω → Λ → Prop, snapA r :=
      fun r => ⟨Finset.univ.toList, fun _ l _ => Finset.mem_toList.2 (Finset.mem_univ l)⟩
    have hn : Nonempty Ω := inferInstance
    intro i r
    fin_cases i <;> simp [occE, hA, hn, Equiv.swap_apply_of_ne_of_ne]

theorem tauAut_cartan [Fintype Λ] [Nonempty Ω] : cartan (tauAut : NativeAut Ω Λ) = tauEA := by
  funext x i
  fin_cases i <;> simp [cartan, tauAut, tauEA, sgn, Equiv.swap_apply_of_ne_of_ne]

/-- **With infinitely many marks, E ↔ A is not native**: every native automorphism fixes E. -/
theorem fix_E_infinite [Infinite Λ] (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m)
    (A : NativeAut Ω Λ) : A.p 0 = 0 := by
  obtain ⟨-, -, -, -, -, -, hp⟩ := p_cases hO l m hlm A
  rcases hp with ⟨p0, -⟩ | ⟨p0, -⟩
  · exact p0
  · exfalso
    have hne : Nonempty Ω := by obtain ⟨a, -, -⟩ := hO; exact ⟨a⟩
    have full : ¬ snapA (fun (_ : Ω) (_ : Λ) => True) := by
      rintro ⟨L, hL⟩
      obtain ⟨x⟩ := hne
      apply Set.infinite_univ (α := Λ)
      exact (L.finite_toSet).subset fun l _ => hL x l trivial
    have o1 := A.occ 0 emp
    have o2 := A.occ 0 (fun _ _ => True)
    rw [p0, occE_zero, occE_two] at o1 o2
    have := c_true' hne (fun h => h snapA_emp) o1
    rw [this] at o2
    simp at o2
    exact full (o2.1 hne)

end Native

/-! ## 2. Native-invariant bilinear forms on the Cartan generators -/

/-- The bilinear form with coefficient matrix `M`. -/
def form (M : Fin 5 → Fin 5 → ℚ) (x y : Fin 5 → ℚ) : ℚ := ∑ i, ∑ j, x i * M i j * y j

/-- `M` is invariant under every native automorphism of every standard frame. -/
def NativeInvariant (M : Fin 5 → Fin 5 → ℚ) : Prop :=
  ∀ (Ω Λ : Type), snapO Ω → ∀ l m : Λ, l ≠ m → ∀ A : NativeAut Ω Λ,
    ∀ x y, form M (cartan A x) (cartan A y) = form M x y

/-- `M` is invariant under `tauEA`. -/
def TauInvariant (M : Fin 5 → Fin 5 → ℚ) : Prop :=
  ∀ x y, form M (tauEA x) (tauEA y) = form M x y

/-- **Native invariance is exactly `tauEA` invariance.** -/
theorem nativeInvariant_iff (M : Fin 5 → Fin 5 → ℚ) : NativeInvariant M ↔ TauInvariant M := by
  constructor
  · intro H x y
    have := H Bool Bool ⟨false, true, by decide⟩ false true (by decide) tauAut x y
    rwa [tauAut_cartan] at this
  · intro H Ω Λ hO l m hlm A x y
    rcases cartan_cases hO l m hlm A with h | h <;> rw [h]
    · rfl
    · exact H x y

theorem form_expand (M : Fin 5 → Fin 5 → ℚ) (x y : Fin 5 → ℚ) :
    form M x y = ∑ i, ∑ j, x i * M i j * y j := rfl

/-- **The native-invariant forms in coordinates.** The space has dimension 17 of 25:
`M₀₀ = M₂₂`, `M₀₂ = M₂₀`, and the support–dynamical cross terms are odd under E ↔ A; the
dynamical 3 × 3 block (9 entries), `M₀₀`, `M₀₂` and three cross pairs are free. -/
theorem tauInvariant_iff (M : Fin 5 → Fin 5 → ℚ) :
    TauInvariant M ↔ M 0 0 = M 2 2 ∧ M 0 2 = M 2 0 ∧
      (M 0 1 = - M 2 1 ∧ M 0 3 = - M 2 3 ∧ M 0 4 = - M 2 4) ∧
      (M 1 0 = - M 1 2 ∧ M 3 0 = - M 3 2 ∧ M 4 0 = - M 4 2) := by
  constructor
  · intro H
    have e : ∀ i j : Fin 5, form M (Pi.single i 1) (Pi.single j 1) = M i j := by
      intro i j; simp [form, Pi.single_apply]
    have t : ∀ i j : Fin 5, form M (tauEA (Pi.single i 1)) (tauEA (Pi.single j 1)) =
        form M (Pi.single i 1) (Pi.single j 1) := fun i j => H _ _
    have v : ∀ i j : Fin 5, form M (tauEA (Pi.single i 1)) (tauEA (Pi.single j 1)) =
        ∑ a, ∑ b, tauEA (Pi.single i 1) a * M a b * tauEA (Pi.single j 1) b := fun _ _ => rfl
    simp only [e] at t
    have g : ∀ i j, M i j = _ := fun i j => (t i j).symm.trans (v i j)
    refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · have := g 0 0; simp [Fin.sum_univ_five, tauEA] at this; linarith
    · have := g 0 2; simp [Fin.sum_univ_five, tauEA] at this; linarith
    · have := g 0 1; simp [Fin.sum_univ_five, tauEA] at this; linarith
    · have := g 0 3; simp [Fin.sum_univ_five, tauEA] at this; linarith
    · have := g 0 4; simp [Fin.sum_univ_five, tauEA] at this; linarith
    · have := g 1 0; simp [Fin.sum_univ_five, tauEA] at this; linarith
    · have := g 3 0; simp [Fin.sum_univ_five, tauEA] at this; linarith
    · have := g 4 0; simp [Fin.sum_univ_five, tauEA] at this; linarith
  · rintro ⟨h00, h02, ⟨h01, h03, h04⟩, ⟨h10, h30, h40⟩⟩ x y
    simp only [form, Fin.sum_univ_five, tauEA]
    simp
    rw [h00, h02, h01, h03, h04, h10, h30, h40]
    ring

/-! ### Diagonal forms -/

/-- The diagonal form with weights `w` (one weight per mode, order E, R, A, C, F). -/
def diagM (w : Fin 5 → ℚ) : Fin 5 → Fin 5 → ℚ := fun i j => if i = j then w i else 0

theorem form_diag (w x y : Fin 5 → ℚ) : form (diagM w) x y = ∑ i, w i * x i * y i := by
  simp only [form, diagM, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **A diagonal form is native-invariant iff its two support weights agree.** The weights
`w_R, w_C, w_F` and the common support weight `w_s` are free. -/
theorem diag_native_iff (w : Fin 5 → ℚ) : NativeInvariant (diagM w) ↔ w 0 = w 2 := by
  rw [nativeInvariant_iff, tauInvariant_iff]
  simp [diagM]

/-- The trace form (all weights equal) is native-invariant: L14's form is one point of the space. -/
theorem trace_form_native (κ : ℚ) : NativeInvariant (diagM fun _ => κ) :=
  (diag_native_iff _).2 rfl

/-- **Nothing native selects the trace form**: the native-invariant form with weight 2 on R is not
a multiple of `Σ xᵢ yᵢ` on traceless diagonal generators. -/
theorem native_not_trace :
    NativeInvariant (diagM ![1, 2, 1, 1, 1]) ∧
      ¬ ∃ κ : ℚ, ∀ x y : Fin 5 → ℚ, ∑ i, x i = 0 →
        form (diagM ![1, 2, 1, 1, 1]) x y = κ * ∑ i, x i * y i := by
  refine ⟨(diag_native_iff _).2 rfl, ?_⟩
  rintro ⟨κ, hκ⟩
  have h1 := hκ ![1, 0, -1, 0, 0] ![1, 0, -1, 0, 0] (by simp [Fin.sum_univ_five])
  have h2 := hκ ![0, 1, 0, -1, 0] ![0, 1, 0, -1, 0] (by simp [Fin.sum_univ_five])
  simp [form_diag, Fin.sum_univ_five] at h1 h2
  norm_num at h1 h2
  linarith

/-! ## 3. The weak angle as a function of the native weights -/

open ToE.TraceNormalisation in
/-- sin²θ = c²/(1 + c²), c² = ⟨T₃, T₃⟩ / ⟨Y, Y⟩ (the convention of `weak_angle_L14`). -/
def sin2 (M : Fin 5 → Fin 5 → ℚ) (y : Fin 5 → ℚ) : ℚ :=
  let c2 := form M t3 t3 / form M y y
  c2 / (1 + c2)

/-- The hypercharge on (E, R, A, C, F). -/
def ty : Fin 5 → ℚ := ![1/2, -1/3, 1/2, -1/3, -1/3]

open ToE.TraceNormalisation ToE.NewLaws in
/-- In every world satisfying the laws the physical hypercharge is `ty`. -/
theorem hyper_eq (W : World) (hL : Laws W) : hyper W = ty := by
  obtain ⟨hab, -⟩ := laws_imply W hL
  funext i
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> fin_cases i <;>
    simp [hyper, modeCharge, ha, hb, ty] <;> norm_num

/-- **The closed formula.** For positive weights with equal support weights `w_s = w_E = w_A`,
sin²θ = 9 w_s / (18 w_s + 2 (w_R + w_C + w_F)). -/
theorem sin2_formula (w : Fin 5 → ℚ) (hw : ∀ i, 0 < w i) (hs : w 0 = w 2) :
    sin2 (diagM w) ty = 9 * w 0 / (18 * w 0 + 2 * (w 1 + w 3 + w 4)) := by
  have h0 := hw 0; have h1 := hw 1; have h3 := hw 3; have h4 := hw 4
  simp only [sin2, form_diag, Fin.sum_univ_five, ToE.TraceNormalisation.t3, ty]
  simp
  rw [← hs]
  have d1 : w 0 * 2⁻¹ * 2⁻¹ + w 0 * 2⁻¹ * 2⁻¹ + (w 1 * 3⁻¹ * 3⁻¹ + w 3 * 3⁻¹ * 3⁻¹ +
      w 4 * 3⁻¹ * 3⁻¹) ≠ 0 := by positivity
  have d2 : 18 * w 0 + 2 * (w 1 + w 3 + w 4) ≠ 0 := by positivity
  field_simp
  ring

open ToE.TraceNormalisation ToE.NewLaws in
theorem sin2_world (W : World) (hL : Laws W) (w : Fin 5 → ℚ) (hw : ∀ i, 0 < w i)
    (hs : w 0 = w 2) :
    sin2 (diagM w) (hyper W) = 9 * w 0 / (18 * w 0 + 2 * (w 1 + w 3 + w 4)) := by
  rw [hyper_eq W hL]; exact sin2_formula w hw hs

/-- Equal weights give 3/8 (L14). -/
theorem sin2_equal (κ : ℚ) (hκ : 0 < κ) : sin2 (diagM fun _ => κ) ty = 3 / 8 := by
  rw [sin2_formula _ (fun _ => hκ) rfl]
  field_simp; ring

/-- The repository's split form (weight κ on support, 1 on dynamical) gives 3κ/(6κ + 2); κ = 2
gives 3/7. -/
theorem sin2_split (κ : ℚ) (hκ : 0 < κ) :
    sin2 (diagM ![κ, 1, κ, 1, 1]) ty = 3 * κ / (6 * κ + 2) := by
  rw [sin2_formula _ (fun i => by fin_cases i <;> simp [hκ]) rfl]
  simp
  have : 6 * κ + 2 ≠ 0 := by positivity
  have : 18 * κ + 2 * (1 + 1 + 1) ≠ 0 := by positivity
  field_simp; ring

theorem sin2_split_two : sin2 (diagM ![2, 1, 2, 1, 1]) ty = 3 / 7 := by
  rw [sin2_split 2 (by norm_num)]; norm_num

/-- **The range.** Over positive native weights sin²θ lies strictly between 0 and 1/2. -/
theorem sin2_range (w : Fin 5 → ℚ) (hw : ∀ i, 0 < w i) (hs : w 0 = w 2) :
    0 < sin2 (diagM w) ty ∧ sin2 (diagM w) ty < 1 / 2 := by
  rw [sin2_formula w hw hs]
  have h0 := hw 0; have h1 := hw 1; have h3 := hw 3; have h4 := hw 4
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]; linarith

/-- **Every value in (0, 1/2) occurs**, for a native-invariant form with positive weights. -/
theorem sin2_surj (s : ℚ) (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    ∃ w : Fin 5 → ℚ, (∀ i, 0 < w i) ∧ NativeInvariant (diagM w) ∧ sin2 (diagM w) ty = s := by
  set d : ℚ := 3 * (1 - 2 * s) / (2 * s)
  have hd : 0 < d := by
    have : 0 < 1 - 2 * s := by linarith
    positivity
  refine ⟨![1, d, 1, d, d], fun i => by fin_cases i <;> simp [hd], (diag_native_iff _).2 rfl, ?_⟩
  rw [sin2_formula _ (fun i => by fin_cases i <;> simp [hd]) rfl]
  simp [d]
  field_simp
  ring

/-- sin²θ = 3/8 exactly when `w_R + w_C + w_F = 3 w_s`; 3/8 is a codimension-one locus. -/
theorem sin2_eq_38_iff (w : Fin 5 → ℚ) (hw : ∀ i, 0 < w i) (hs : w 0 = w 2) :
    sin2 (diagM w) ty = 3 / 8 ↔ w 1 + w 3 + w 4 = 3 * w 0 := by
  rw [sin2_formula w hw hs]
  have h0 := hw 0; have h1 := hw 1; have h3 := hw 3; have h4 := hw 4
  rw [div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-! ## 4. Candidate native selectors of 3/8 -/

/-- The signed status symmetry `τ` of `StatusStructure` (swap A and F, complement C), carried to
the modes by identifying coordinate 0 (O there, E here). -/
def tauS (x : Fin 5 → ℚ) : Fin 5 → ℚ := ![x 0, x 1, x 4, -x 3, x 2]

theorem tauS_mask : ToE.StatusStructure.tauMask = ![false, false, false, true, false] := rfl

/-- A diagonal form is `τ`-invariant iff `w_A = w_F`. -/
theorem diag_tauS_iff (w : Fin 5 → ℚ) :
    (∀ x y, form (diagM w) (tauS x) (tauS y) = form (diagM w) x y) ↔ w 2 = w 4 := by
  constructor
  · intro H
    have := H ![0, 0, 1, 0, 0] ![0, 0, 1, 0, 0]
    simp [form_diag, Fin.sum_univ_five, tauS] at this
    linarith
  · intro h x y
    simp only [form_diag, Fin.sum_univ_five, tauS]
    simp
    rw [h]; ring

/-- **τ does not select 3/8.** Native and τ-invariant positive diagonal forms give
sin²θ = 9 w_s / (20 w_s + 2 (w_R + w_C)), which is 3/8 for equal weights, while
`w_R = 2` gives 9/26. -/
theorem tauS_not_selecting :
    let w : Fin 5 → ℚ := ![1, 1, 1, 1, 1]
    let w' : Fin 5 → ℚ := ![1, 2, 1, 1, 1]
    NativeInvariant (diagM w) ∧ (∀ x y, form (diagM w) (tauS x) (tauS y) = form (diagM w) x y) ∧
    NativeInvariant (diagM w') ∧
      (∀ x y, form (diagM w') (tauS x) (tauS y) = form (diagM w') x y) ∧
    sin2 (diagM w) ty = 3 / 8 ∧ sin2 (diagM w') ty = 9 / 26 := by
  intro w w'
  refine ⟨(diag_native_iff _).2 rfl, (diag_tauS_iff _).2 rfl, (diag_native_iff _).2 rfl,
    (diag_tauS_iff _).2 rfl, ?_, ?_⟩
  · rw [sin2_formula _ (fun i => by fin_cases i <;> simp [w]) rfl]; simp [w]; norm_num
  · rw [sin2_formula _ (fun i => by fin_cases i <;> simp [w']) rfl]; simp [w']; norm_num

/-- The Weyl group of the native compatibility algebra `u(2) ⊕ u(1)³` acts on the Cartan only by
the plain E ↔ A exchange. A diagonal form is invariant under it iff `w_E = w_A`: the same family
as native invariance. -/
def swapEA (x : Fin 5 → ℚ) : Fin 5 → ℚ := ![x 2, x 1, x 0, x 3, x 4]

theorem diag_weyl_iff (w : Fin 5 → ℚ) :
    (∀ x y, form (diagM w) (swapEA x) (swapEA y) = form (diagM w) x y) ↔ w 0 = w 2 := by
  constructor
  · intro H
    have := H ![1, 0, 0, 0, 0] ![1, 0, 0, 0, 0]
    simp [form_diag, Fin.sum_univ_five, swapEA] at this
    linarith
  · intro h x y
    simp only [form_diag, Fin.sum_univ_five, swapEA]
    simp
    rw [h]; ring

/-- **Isotropy (the burden's α‖M‖² read on the five modes) would force 3/8**: a diagonal form
invariant under every permutation of the modes has equal weights, hence sin²θ = 3/8. -/
theorem isotropic_forces_38 (w : Fin 5 → ℚ) (hw : 0 < w 0)
    (H : ∀ σ : Equiv.Perm (Fin 5), ∀ x y,
      form (diagM w) (fun i => x (σ i)) (fun i => y (σ i)) = form (diagM w) x y) :
    sin2 (diagM w) ty = 3 / 8 := by
  have hw' : ∀ i, w i = w 0 := by
    intro i
    have := H (Equiv.swap 0 i) ![1, 0, 0, 0, 0] ![1, 0, 0, 0, 0]
    fin_cases i <;> simp [form_diag, Fin.sum_univ_five, Equiv.swap_apply_def] at this ⊢ <;>
      linarith
  have e : w = fun _ => w 0 := funext hw'
  rw [e]; exact sin2_equal _ hw

/-- ... but the permutations it needs are not native: no native automorphism of a standard frame
acts on the Cartan as the R ↔ C exchange (nor as any permutation moving a dynamical mode). -/
theorem swapRC_not_native {Ω Λ : Type} (hO : snapO Ω) (l m : Λ) (hlm : l ≠ m)
    (A : NativeAut Ω Λ) : cartan A ≠ fun x => ![x 0, x 3, x 2, x 1, x 4] := by
  intro h
  have e := congrFun (congrFun h ![0, 1, 0, 0, 0]) 1
  rcases cartan_cases hO l m hlm A with h' | h' <;> rw [h'] at e <;> simp [tauEA] at e

/-! ## 5. Anomalies of the native extra U(1)s on the 16 -/

/-- The charge of an occupation state under a diagonal generator. -/
def chg (q : Fin 5 → ℚ) (S : Finset (Fin 5)) : ℚ := ∑ i ∈ S, q i

theorem sum_even (f : Finset (Fin 5) → ℚ) :
    ∑ S ∈ ToE.FockMatter.evenSubsets, f S =
      f ∅ + f {0,1} + f {0,2} + f {0,3} + f {0,4} + f {1,2} + f {1,3} + f {1,4} + f {2,3} +
      f {2,4} + f {3,4} + f {1,2,3,4} + f {0,2,3,4} + f {0,1,3,4} + f {0,1,2,4} +
      f {0,1,2,3} := by
  rw [ToE.FockMatter.even_explicit]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

theorem chg_explicit (q : Fin 5 → ℚ) :
    chg q ∅ = 0 ∧ chg q {0,1} = q 0 + q 1 ∧ chg q {0,2} = q 0 + q 2 ∧ chg q {0,3} = q 0 + q 3 ∧
    chg q {0,4} = q 0 + q 4 ∧ chg q {1,2} = q 1 + q 2 ∧ chg q {1,3} = q 1 + q 3 ∧
    chg q {1,4} = q 1 + q 4 ∧ chg q {2,3} = q 2 + q 3 ∧ chg q {2,4} = q 2 + q 4 ∧
    chg q {3,4} = q 3 + q 4 ∧ chg q {1,2,3,4} = q 1 + q 2 + q 3 + q 4 ∧
    chg q {0,2,3,4} = q 0 + q 2 + q 3 + q 4 ∧ chg q {0,1,3,4} = q 0 + q 1 + q 3 + q 4 ∧
    chg q {0,1,2,4} = q 0 + q 1 + q 2 + q 4 ∧ chg q {0,1,2,3} = q 0 + q 1 + q 2 + q 3 := by
  simp only [chg]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (repeat rw [Finset.sum_insert (by decide)]) <;> rw [Finset.sum_singleton] <;> ring

/-- **Mixed gravitational anomaly**: every traceless diagonal charge has zero trace on the 16. -/
theorem anomaly_linear (q : Fin 5 → ℚ) (hq : ∑ i, q i = 0) :
    ∑ S ∈ ToE.FockMatter.evenSubsets, chg q S = 0 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := chg_explicit q
  rw [sum_even, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
  simp only [Fin.sum_univ_five] at hq
  linear_combination 8 * hq

/-- **Every trilinear anomaly vanishes**: for traceless diagonal charges q, q′, q″ (any of Y, T₃,
N_R − N_C, N_C − N_F, ...), Σ over the 16 of q q′ q″ is zero. This covers the cubic anomalies,
the mixed anomalies with Y, and the mixed anomalies with the support SU(2) (through T₃²). -/
theorem anomaly_trilinear (q q' q'' : Fin 5 → ℚ) (h : ∑ i, q i = 0) (h' : ∑ i, q' i = 0)
    (h'' : ∑ i, q'' i = 0) :
    ∑ S ∈ ToE.FockMatter.evenSubsets, chg q S * chg q' S * chg q'' S = 0 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := chg_explicit q
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ := chg_explicit q'
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ :=
    chg_explicit q''
  rw [sum_even]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
  rw [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]
  simp only [Fin.sum_univ_five] at h h' h''
  have k : q 4 = -(q 0 + q 1 + q 2 + q 3) := by linarith
  have k' : q' 4 = -(q' 0 + q' 1 + q' 2 + q' 3) := by linarith
  have k'' : q'' 4 = -(q'' 0 + q'' 1 + q'' 2 + q'' 3) := by linarith
  rw [k, k', k'']
  ring

/-- N_R − N_C. -/
def nRC : Fin 5 → ℚ := ![0, 1, 0, -1, 0]
/-- N_C − N_F. -/
def nCF : Fin 5 → ℚ := ![0, 0, 0, 1, -1]

theorem traceless_nRC : ∑ i, nRC i = 0 := by simp [Fin.sum_univ_five, nRC]
theorem traceless_nCF : ∑ i, nCF i = 0 := by simp [Fin.sum_univ_five, nCF]
theorem traceless_ty : ∑ i, ty i = 0 := by simp [Fin.sum_univ_five, ty]; norm_num
theorem traceless_t3 : ∑ i, ToE.TraceNormalisation.t3 i = 0 := by
  simp [Fin.sum_univ_five, ToE.TraceNormalisation.t3]; norm_num

/-- **The native extra U(1)s are anomaly-free on the 16.** For N_R − N_C and N_C − N_F: the
gravitational, cubic, mixed-with-Y (both orderings), mixed-with-SU(2) (via T₃²) and mutual mixed
anomaly traces all vanish. -/
theorem native_u1_anomaly_free :
    ∀ q ∈ ({nRC, nCF} : Set (Fin 5 → ℚ)),
      ∑ S ∈ ToE.FockMatter.evenSubsets, chg q S = 0 ∧
      ∑ S ∈ ToE.FockMatter.evenSubsets, chg q S * chg q S * chg q S = 0 ∧
      ∑ S ∈ ToE.FockMatter.evenSubsets, chg q S * chg ty S * chg ty S = 0 ∧
      ∑ S ∈ ToE.FockMatter.evenSubsets, chg q S * chg q S * chg ty S = 0 ∧
      ∑ S ∈ ToE.FockMatter.evenSubsets,
        chg q S * chg ToE.TraceNormalisation.t3 S * chg ToE.TraceNormalisation.t3 S = 0 ∧
      ∑ S ∈ ToE.FockMatter.evenSubsets, chg q S * chg nRC S * chg nCF S = 0 := by
  intro q hq
  have hq0 : ∑ i, q i = 0 := by
    rcases hq with rfl | rfl
    · exact traceless_nRC
    · exact traceless_nCF
  exact ⟨anomaly_linear q hq0, anomaly_trilinear _ _ _ hq0 hq0 hq0,
    anomaly_trilinear _ _ _ hq0 traceless_ty traceless_ty,
    anomaly_trilinear _ _ _ hq0 hq0 traceless_ty,
    anomaly_trilinear _ _ _ hq0 traceless_t3 traceless_t3,
    anomaly_trilinear _ _ _ hq0 traceless_nRC traceless_nCF⟩

/-- The individual numbers are not traceless and are anomalous: N_R has gravitational trace 8 and
cubic trace 8 on the 16. Only the traceless combinations are anomaly-free. -/
theorem nR_anomalous :
    ∑ S ∈ ToE.FockMatter.evenSubsets, chg ![0, 1, 0, 0, 0] S = 8 ∧
    ∑ S ∈ ToE.FockMatter.evenSubsets, chg ![0, 1, 0, 0, 0] S ^ 3 = 8 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ :=
    chg_explicit ![0, 1, 0, 0, 0]
  rw [sum_even, sum_even (fun S => chg _ S ^ 3)]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
  norm_num

/-- Anomaly freedom does not involve the metric, so it cannot select the weights: every
traceless charge is anomaly-free whatever the weights, while the native weights still move sin²θ
(3/8 and 3/7 both occur). -/
theorem anomaly_does_not_select :
    (∀ q q' q'' : Fin 5 → ℚ, ∑ i, q i = 0 → ∑ i, q' i = 0 → ∑ i, q'' i = 0 →
      ∑ S ∈ ToE.FockMatter.evenSubsets, chg q S * chg q' S * chg q'' S = 0) ∧
    NativeInvariant (diagM fun _ => 1) ∧ sin2 (diagM fun _ => 1) ty = 3 / 8 ∧
    NativeInvariant (diagM ![2, 1, 2, 1, 1]) ∧ sin2 (diagM ![2, 1, 2, 1, 1]) ty = 3 / 7 :=
  ⟨anomaly_trilinear, trace_form_native 1, sin2_equal 1 one_pos, (diag_native_iff _).2 rfl,
    sin2_split_two⟩

/-! ## 6. Verdict -/

open ToE.TraceNormalisation ToE.NewLaws in
/-- **L14 under the native symmetry.** (i) Native invariance of a Cartan form is exactly
invariance under the single signed E ↔ A exchange; the trace form is one native form among a
17-dimensional space. (ii) In every world satisfying the laws, with positive native diagonal
weights, sin²θ = 9 w_s / (18 w_s + 2 (w_R + w_C + w_F)); it equals 3/8 exactly when
w_R + w_C + w_F = 3 w_s, and every value in (0, 1/2) occurs. (iii) All traceless charges,
including the native extra U(1)s, are anomaly-free on the 16. -/
theorem L14_native_verdict :
    (∀ M, NativeInvariant M ↔ TauInvariant M) ∧
    (∀ κ, NativeInvariant (diagM fun _ => κ)) ∧
    (∀ W, Laws W → ∀ w : Fin 5 → ℚ, (∀ i, 0 < w i) → w 0 = w 2 →
      sin2 (diagM w) (hyper W) = 9 * w 0 / (18 * w 0 + 2 * (w 1 + w 3 + w 4))) ∧
    (∀ w : Fin 5 → ℚ, (∀ i, 0 < w i) → w 0 = w 2 →
      (sin2 (diagM w) ty = 3 / 8 ↔ w 1 + w 3 + w 4 = 3 * w 0)) ∧
    (∀ s : ℚ, 0 < s → s < 1 / 2 →
      ∃ w : Fin 5 → ℚ, (∀ i, 0 < w i) ∧ NativeInvariant (diagM w) ∧ sin2 (diagM w) ty = s) ∧
    (∀ q q' q'' : Fin 5 → ℚ, ∑ i, q i = 0 → ∑ i, q' i = 0 → ∑ i, q'' i = 0 →
      ∑ S ∈ ToE.FockMatter.evenSubsets, chg q S * chg q' S * chg q'' S = 0) :=
  ⟨nativeInvariant_iff, trace_form_native, sin2_world, sin2_eq_38_iff, sin2_surj,
    anomaly_trilinear⟩


end ToE.NativeMetric
