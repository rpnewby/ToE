import RoleTyping
import FockMatter
import FermiMode
import DeterminantOne
import CanonLinkage
import FamilyCount
import FamilyCharges
import UpsilonNorm
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# The new laws: one model, consequences, consistency, novelty

A0 does not yield several premises (see PREMISES.md). The laws below are postulates. They are
stated as predicates on a single record `World` (block charges, scalar charge, family count,
burden weights, exchange sign), with the carrier modes indexed by the five snapshot roles.
What is proved:
* **Consequences** (`laws_imply`): the hypercharge direction ±(−2, 3), the scalar charge equal
  to the support-block charge, three families, the burden equation, sign −1. Also
  `even_anomaly_forces_direction` and `yukawa_iff`: anomaly freedom of the even sector, and
  separately neutrality of the three Yukawa couplings, each force 3a + 2b = 0; the Yukawas also
  put the scalar at the support-block charge.
* **Joint consistency** (`laws_consistent`): one `World` satisfies `Laws`, which contains L0
  (anomaly freedom), L4 (charges), L6, L8, L9 and L2's sign. L1 and L4's typing enter by
  definition (the five modes are indexed O, R, A, C, F with charges (b, a, b, a, a)); L3 enters
  as the summation domain of `evenAnomaly`; L5 and L7 are free-standing results, not fields.
  Separately, a nontrivial Clifford algebra (`clifford_nontrivial`) carries ten anticommuting
  Majorana involutions (`majorana_sq`, `majorana_anti`) paired into five CAR modes
  (`five_car_modes`); the anticommuting sign is built into that algebra, not checked against the
  record's `c`.
* **Novelty**, where shown: L1 (`carrier_size_not_forced`, for the size of Ω; that the modes are
  the snapshot roles is L1 itself), L4 (the typing depends on the arena: `F_arena_symmetric`),
  L9 (`norm_not_unique`). L2, L3, L5 to L8 are stated in terms (exchange sign, parity sector,
  composite systems, families, spacetime dimension, scalar couplings) that A0 does not mention,
  so they do not follow from A0; no stronger no-go is shown for them.
Physical truth is not proved.

The laws (each falsifiable):
* **L0 gauge consistency.** The matter content is free of the U(1)³ anomaly (cited from quantum
  field theory, not derived). Mixed and gravitational anomalies are not checked here.
* **L1 register.** One carrier mode per snapshot role (O, R, A, C, F); S, the only cross-replay
  condition, is not a mode. Falsified by a fermion family not fitting five modes.
* **L2 statistics.** Each mode is built from two Majorana involutions; distinct involutions
  anticommute (sign −1). Falsified by a commuting matter mode.
* **L3 chirality.** Chiral matter is the even-parity occupation sector, once. Vector-like matter
  is not governed by L3 (amended with L15, `NewLaws3`). Falsified by a light chiral state outside
  the even sector.
* **L4 typing.** Support roles are those fixed by the marks-in-use arena (O, A); dynamical roles
  are R, C, F. The gauge U(1) is block-scalar on this typing (it commutes with the block
  symmetries; Schur, cited; here imposed by the definition of `modeCharge`) with primitive integer
  charges (a dynamical, b support). Falsified by an unbroken generator mixing the blocks.
* **L5 tomography.** Composite states are fixed by local statistics. Consequence: complex
  amplitudes (`local_tomography_selects_complex`). Falsified by an irreducibly global parameter.
* **L6 minimality.** The number of families is the least admitting a quark-sector
  Kobayashi–Maskawa CP phase. Falsified by a fourth sequential family.
* **L7 couplings.** Gauge couplings are dimensionless, with the field-theory dimension count
  [g] = (4 − D)/2 (cited). Consequence: D = 4 (`coupling_dimensionless`). Falsified by power-law
  running of a gauge coupling.
* **L8 Yukawa.** Chiral charged-fermion masses come from renormalisable couplings Q ū h, Q d̄ h̄,
  L ē h̄ of one scalar (vector-like fermions have bare Dirac masses; amended with L15); formalised as U(1) charge neutrality only (no SU(2) or SU(3) structure is
  represented), with the family charges derived from the mode charges (`family_charges`).
  Charges are in units of 1/6 of hypercharge. Falsified by chiral
  charged-fermion masses not tracking a single scalar's couplings.
* **L9 burden symmetry.** Υ is linear in (ΔM, ΔX, ΔE), symmetric under exchanging them, and
  unit-normalised. Falsified by a burden law weighting the components unequally.
Still without a law: spacetime signature, native running (P8), balance (no definition of W), the
physical coarse-graining, P17 Step 8.
-/

namespace ToE.NewLaws

open ToE.SixConditions CliffordAlgebra

/-! ## The snapshot roles and the typing -/

/-- Conditions indexed O, R, A, C, F, S; the snapshot roles are all but S. -/
def snapshotRoles : Finset (Fin 6) := Finset.univ.filter (· ≠ 5)
def supportRoles : Finset (Fin 6) := {0, 2}
def dynamicalRoles : Finset (Fin 6) := {1, 3, 4}

theorem L1_dimension : snapshotRoles.card = 5 := by decide

/-- The partition of the snapshot roles, with the arena facts that fix it: O does not mention the
registration; A is fixed by the marks in use; R, C, F are not. -/
theorem typing_by_marks_arena :
    supportRoles.card = 2 ∧ dynamicalRoles.card = 3 ∧
    supportRoles ∪ dynamicalRoles = snapshotRoles ∧ Disjoint supportRoles dynamicalRoles ∧
    (∀ {Ω Λ : Type} (r r' : Ω → Λ → Prop), sameMarks r r' → (snapA r ↔ snapA r')) ∧
    (∃ r' : Bool → Bool → Prop, sameMarks idSnap r' ∧ snapR idSnap ∧ ¬ snapR r') ∧
    (∃ r' : Bool → Bool → Prop, sameMarks idSnap r' ∧ snapC idSnap ∧ ¬ snapC r') ∧
    (∃ r' : Bool → Bool → Prop, sameMarks idSnap r' ∧ snapF idSnap ∧ ¬ snapF r') :=
  ⟨by decide, by decide, by decide, by decide, fun r r' h => A_arena r r' h,
    R_not_arena, C_not_arena, F_not_arena⟩

/-! ## The world record -/

structure World where
  a : ℤ
  b : ℤ
  h : ℤ
  N : ℕ
  w : Fin 3 → ℚ
  c : ℤ

/-- Charge of each mode, by L1 and L4: modes are the snapshot roles in the order O, R, A, C, F;
support modes carry b, dynamical modes carry a. -/
def modeCharge (W : World) : Fin 5 → ℚ := ![W.b, W.a, W.b, W.a, W.a]

/-- Cubic anomaly of the even occupation sector (L3) under the mode charges. -/
def evenAnomaly (W : World) : ℚ :=
  ∑ S ∈ ToE.FockMatter.evenSubsets, (∑ i ∈ S, modeCharge W i) ^ 3

def Laws (W : World) : Prop :=
  ¬ (W.a = 0 ∧ W.b = 0) ∧ (∀ d : ℤ, d ∣ W.a → d ∣ W.b → d = 1 ∨ d = -1) ∧
  evenAnomaly W = 0 ∧
  ((W.a + W.b) + 2 * W.a + W.h = 0 ∧ (W.a + W.b) - W.a - W.h = 0 ∧ -W.b + 2 * W.b - W.h = 0) ∧
  (1 ≤ ToE.FamilyCount.cpPhases W.N ∧ ∀ M, 1 ≤ ToE.FamilyCount.cpPhases M → W.N ≤ M) ∧
  (W.w 0 = W.w 1 ∧ W.w 1 = W.w 2 ∧ W.w 0 = 1) ∧
  W.c = -1

/-! ## Consequences -/

/-- The even-sector cubic anomaly: (6 Σ y² + 2 (Σ y)²) Σ y. -/
theorem even_sector_cubic (y : Fin 5 → ℚ) :
    ∑ S ∈ ToE.FockMatter.evenSubsets, (∑ i ∈ S, y i) ^ 3 =
      (6 * (y 0^2 + y 1^2 + y 2^2 + y 3^2 + y 4^2) + 2 * (y 0 + y 1 + y 2 + y 3 + y 4)^2) *
        (y 0 + y 1 + y 2 + y 3 + y 4) := by
  rw [ToE.FockMatter.even_explicit]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Finset.sum_empty]
  simp only [Finset.sum_singleton]
  have e : (∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 5)), y i) = y 0 + y 1 + y 2 + y 3 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  rw [e]; ring

theorem modeCharge_vals (W : World) :
    modeCharge W 0 = W.b ∧ modeCharge W 1 = W.a ∧ modeCharge W 2 = W.b ∧
    modeCharge W 3 = W.a ∧ modeCharge W 4 = W.a := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The family charges used by L8, derived from the mode charges: pairs of modes (Λ²) and, for
traceless charges, four-mode subsets (Λ⁴, charge minus the missing mode). -/
theorem family_charges (W : World) (htr : 3 * (W.a : ℚ) + 2 * W.b = 0) :
    modeCharge W 1 + modeCharge W 3 = 2 * W.a ∧          -- ū: two dynamical modes
    modeCharge W 0 + modeCharge W 1 = W.a + W.b ∧        -- Q: one support, one dynamical
    modeCharge W 0 + modeCharge W 2 = 2 * W.b ∧          -- ē: two support modes
    modeCharge W 0 + modeCharge W 1 + modeCharge W 2 + modeCharge W 3 = -W.a ∧  -- d̄: missing a
    modeCharge W 1 + modeCharge W 2 + modeCharge W 3 + modeCharge W 4 = -W.b := by  -- L: missing b
  obtain ⟨h0, h1, h2, h3, h4⟩ := modeCharge_vals W
  rw [h0, h1, h2, h3, h4]
  refine ⟨by ring, by ring, by ring, by linarith, by linarith⟩

/-- The three Yukawa couplings are neutral exactly when the scalar carries the support-block
charge and the charges are traceless. -/
theorem yukawa_iff (a b h : ℤ) :
    ((a + b) + 2 * a + h = 0 ∧ (a + b) - a - h = 0 ∧ -b + 2 * b - h = 0) ↔
      (h = b ∧ 3 * a + 2 * b = 0) := by
  constructor
  · rintro ⟨h1, h2, _⟩; constructor <;> linarith
  · rintro ⟨rfl, h2⟩; exact ⟨by linarith, by ring, by ring⟩

theorem laws_imply (W : World) (hL : Laws W) :
    ((W.a = -2 ∧ W.b = 3) ∨ (W.a = 2 ∧ W.b = -3)) ∧ W.h = W.b ∧ W.N = 3 ∧
    (∀ x : Fin 3 → ℚ, ToE.Upsilon.upsilon W.w x = x 0 + x 1 + x 2) ∧ W.c = -1 := by
  obtain ⟨_, hp, _, hY, ⟨hN, hmin⟩, ⟨h01, h12, h0⟩, hc⟩ := hL
  obtain ⟨hh, htr⟩ := (yukawa_iff W.a W.b W.h).1 hY
  refine ⟨GM.CanonLinkage.det_compat_primitive W.a W.b htr hp, hh, ?_, ?_, hc⟩
  · have h3 := ToE.FamilyCount.minimal_cp_family.2.2.2 W.N hN
    have := hmin 3 (by decide); omega
  · intro x; unfold ToE.Upsilon.upsilon; rw [← h12, ← h01, h0]; ring

theorem evenAnomaly_eq (W : World) :
    evenAnomaly W = (6 * (3 * (W.a : ℚ)^2 + 2 * (W.b : ℚ)^2) + 2 * (3 * (W.a : ℚ) + 2 * W.b)^2) *
      (3 * (W.a : ℚ) + 2 * W.b) := by
  unfold evenAnomaly
  rw [even_sector_cubic]
  obtain ⟨h0, h1, h2, h3, h4⟩ := modeCharge_vals W
  rw [h0, h1, h2, h3, h4]; ring

/-- Anomaly freedom of the even sector forces the traceless direction, independently of L8. -/
theorem even_anomaly_forces_direction (W : World) (hne : ¬ (W.a = 0 ∧ W.b = 0))
    (hA : evenAnomaly W = 0) : 3 * W.a + 2 * W.b = 0 := by
  rw [evenAnomaly_eq] at hA
  have hpos : (0 : ℚ) < 6 * (3 * (W.a : ℚ)^2 + 2 * (W.b : ℚ)^2) +
      2 * (3 * (W.a : ℚ) + 2 * W.b)^2 := by
    rcases not_and_or.1 hne with ha | hb
    · have : (0 : ℚ) < (W.a : ℚ)^2 := by
        have : (W.a : ℚ) ≠ 0 := by exact_mod_cast ha
        positivity
      nlinarith [sq_nonneg (W.b : ℚ), sq_nonneg (3 * (W.a : ℚ) + 2 * W.b)]
    · have : (0 : ℚ) < (W.b : ℚ)^2 := by
        have : (W.b : ℚ) ≠ 0 := by exact_mod_cast hb
        positivity
      nlinarith [sq_nonneg (W.a : ℚ), sq_nonneg (3 * (W.a : ℚ) + 2 * W.b)]
  rcases mul_eq_zero.1 hA with h | h
  · linarith
  · have : ((3 * W.a + 2 * W.b : ℤ) : ℚ) = 0 := by push_cast; linarith
    exact_mod_cast this

/-! ## Consistency -/

/-- The Standard-Model world. -/
def smWorld : World := ⟨-2, 3, 3, 3, fun _ => 1, -1⟩

theorem laws_consistent : Laws smWorld := by
  refine ⟨by decide, ?_, ?_, by decide, ⟨by decide, ToE.FamilyCount.minimal_cp_family.2.2.2⟩,
    ⟨rfl, rfl, rfl⟩, rfl⟩
  · intro d h1 h2
    have e1 : d ∣ (-2 : ℤ) := h1
    have e2 : d ∣ (3 : ℤ) := h2
    have hd : d ∣ (1 : ℤ) := by have := dvd_add e1 e2; simpa using this
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hd) with h | h <;> simp [h]
  · rw [evenAnomaly_eq]; simp [smWorld]; norm_num

/-! ## L2 realised: ten anticommuting Majorana involutions -/

noncomputable def Qm : QuadraticForm ℂ (Fin 10 → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (fun _ : Fin 10 => (1 : ℂ))

noncomputable def e (i : Fin 10) : Fin 10 → ℂ := Pi.single i 1

theorem Q_e (i : Fin 10) : Qm (e i) = 1 := by
  simp [Qm, e, QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

theorem ortho (i j : Fin 10) (h : i ≠ j) : Qm.IsOrtho (e i) (e j) := by
  unfold QuadraticMap.IsOrtho
  simp only [Qm, e, QuadraticMap.weightedSumSquares_apply, Pi.add_apply, one_smul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all

theorem majorana_sq (i : Fin 10) : ι Qm (e i) * ι Qm (e i) = 1 := by
  rw [ι_sq_scalar, Q_e, map_one]

theorem majorana_anti (i j : Fin 10) (h : i ≠ j) :
    ι Qm (e i) * ι Qm (e j) = -(ι Qm (e j) * ι Qm (e i)) :=
  eq_neg_of_add_eq_zero_left (ι_mul_ι_add_swap_of_isOrtho (ortho i j h))

/-- The Clifford model is not the zero ring. -/
theorem clifford_nontrivial : (1 : CliffordAlgebra Qm) ≠ 0 := by
  haveI : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  exact one_ne_zero

/-- Pairing generators 2k and 2k + 1 gives five CAR modes. -/
noncomputable def mode (k : Fin 5) : CliffordAlgebra Qm :=
  (1/2 : ℂ) • ι Qm (e ⟨2 * k, by omega⟩) + (Complex.I / 2) • ι Qm (e ⟨2 * k + 1, by omega⟩)

theorem five_car_modes (k : Fin 5) :
    mode k * mode k = 0 ∧
    mode k * ((1/2 : ℂ) • ι Qm (e ⟨2 * k, by omega⟩) - (Complex.I / 2) • ι Qm (e ⟨2 * k + 1, by omega⟩))
      + ((1/2 : ℂ) • ι Qm (e ⟨2 * k, by omega⟩) - (Complex.I / 2) • ι Qm (e ⟨2 * k + 1, by omega⟩))
      * mode k = 1 := by
  have hne : (⟨2 * k, by omega⟩ : Fin 10) ≠ ⟨2 * k + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  exact ToE.FermiMode.car _ _ (majorana_sq _) (majorana_sq _) (majorana_anti _ _ hne)

end ToE.NewLaws
