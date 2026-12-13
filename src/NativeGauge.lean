import Mathlib
import SpineInterface
import JoinAndLimit

/-!
# Is there a native gauge structure on replays and joins?

Test: local freedom counts as a gauge structure only if (a) independent transformations at the
sites act on the native transports by `U ↦ g_target * U * g_source⁻¹`, (b) closed-path holonomy is
invariant up to conjugation, and (c) curvature (holonomy ≠ 1 in every gauge) is possible.

## The native data (nothing chosen)

A system has one set of possibilities Ω and one set of marks Λ for all replays, and at replay t a
registration. After completion the registration is a bijection `k t : Ω ≃ Λ` (`ReentryDerived`,
trimming unused marks). So the native *sites* of a history are Ω at replay t and Λ at replay t,
and the native *links* are
* the registration `k t` : Ω_t → Λ_t,
* persistence of possibilities Ω_t → Ω_u and of marks Λ_t → Λ_u (the same elements: identity).

Each record `slice s t` is only defined up to independent relabelling of possibilities and of
marks (`BurdenIsStatus.recordLevel_iff`), and nothing ties the numbering at one replay to the
numbering at another. A *frame* (`Frame`) is a choice of numberings `a t : Ω ≃ n`, `b t : Λ ≃ n`
at every replay; the links read in a frame are permutations of n (`regC`, `possC`, `markC`).
`regauge F g h` changes the numbering at replay t by `g t` on possibilities and `h t` on marks,
independently at each replay; every change of frame is of this form (`regauge_reach`).

## Results

1. Local redundancy. `slice_local_invariant`: every record-level quantity of every slice is
   unchanged by independent relabellings at each replay. `naive_comparison_fails`: the
   coordinates of the registrations alone cannot compare replays (in `cycleSys` some frame shows
   the same coordinate registration at replays 0 and 1 although the registration changed): the
   persistence links are needed.
2. Gauge law (a). `regC_regauge`, `possC_regauge`, `markC_regauge`: every link transforms by
   `U ↦ g_target * U * g_source⁻¹`, with `g` on possibility sites and `h` on mark sites.
3. Holonomy (b). The ladder plaquette Ω_i → Λ_i → Λ_j → Ω_j → Ω_i has holonomy
   `hol k F i j`; `hol_eq`: it is the coordinate form of the relative permutation
   `rel (k i) (k j)` (SpineInterface), `hol_regauge`: it changes by conjugation by `g i`,
   `hol_cycleType`: its cycle type is gauge invariant.
4. Curvature (c). `hol_eq_one_iff`: the plaquette is flat iff the registration did not change;
   `curvature_not_removable`: otherwise no frame makes it 1.
   * `cycleSys_curved`: in `SpineInterface.cycleSys` (six conditions hold) the plaquette between
     replays 0 and 1 has holonomy ≠ 1 in every frame (a three-cycle; its square is not 1).
   * `P_flat_eventually`: in every system satisfying the six, all plaquettes after the settling
     replay are flat; `settled_flat`: a settled system is flat everywhere.
   * Loops without registration links are always flat: `possC_cocycle`, `possC_gauge_fix`
     (persistence links can be set to 1 everywhere: pure redundancy); along time alone
     (`timeHol_eq`, `timeHol_periodic`) the transports `rel (k t) (k (t+1))` telescope, so every
     replay cycle (period of a recurring registration) has trivial holonomy.
   * The bigon. A second identification `P t : Ω ≃ Λ` (ReentryDerived) adds a link
     Ω_t → Λ_t; the bigon holonomy (`bigon_eq`) is exactly the spine permutation σ that τσ uses
     (`bigon_eq_spinePerm`), gauge covariant by conjugation (`bigon_regauge`), and trivial iff
     the second identification is the registration (`bigon_eq_one_iff`; the canonical
     re-entry ρ = κ⁻¹ gives it).
5. The J-linear level (three-cycle). `gJ` = (2/3)·1 + (2/3)·S − (1/3)·S⁻¹, S the shift by σ×σ,
   commutes with τσ (`gJ_comm_tau`), preserves the burden Σ x² (`gJ_burden`), but is not a change
   of numbering (`gJ_not_relabelling`) and changes the record-level quantity Σ x⁴
   (`quart_isoInvariant`, `gJ_changes_record`). So the continuous τσ-commutant is not a native
   redundancy: the native gauge group acts on the spine space through permutations only, and
   no U(d)-valued connection is native.
6. Joins. `sj_no_cross`: a join has no registration between its parts; `sj_relabel`:
   independent relabellings of the parts act on the join part by part. No native link joins
   the parts, so there are no transports and no loops through join sites.

## Verdicts (with assumptions)

* Discrete permutation level, replay ladder (sites Ω_t, Λ_t; links registration and
  persistence): gauge law and conjugation-invariant holonomy are proved for every history with
  bijective registrations. Curvature = relative permutation between registrations at two replays.
  It is non-trivial exactly when the registration changes (instance data: a pre-settling
  transient, as in `cycleSys`) and is forced to vanish after settling (`P_flat_eventually`)
  and everywhere for settled systems. So: a gauge field exists only on the transient;
  in the lasting regime "local redundancy without a gauge field".
* Persistence-only chains and replay cycles: flat, "local redundancy without a gauge field".
* Bigon with a second identification: holonomy = σ; contingent on the extra identification.
* J-linear spine level (three-cycle): the continuous commutant of τσ is not a redundancy of
  the record: at most a global symmetry of the linear τσ dynamics and burden, not of the record;
  no local U(d) gauge structure.
* Joins: "local redundancy without a gauge field" (product of the parts' relabellings).
* Goal classification: local gauge symmetry is *contingent* (models both ways: `cycleSys_curved`,
  `settled_flat`), and confined to the transient: for the six it is eventually flat.
-/

namespace ToE.NativeGauge

open ToE.SixConditions ToE.SpineInterface ToE.GeneratorExtensions
open ToE.BurdenIsStatus (coordPerm coords slice RecordLevel)
open ToE.TauHistory (tauC relabel tauC_apply)

/-! ## 1. Frames and the links read in a frame -/

section Ladder

variable {ι n Ω Λ : Type}

/-- A frame: numberings of possibilities and of marks, independently at every replay. -/
structure Frame (ι n Ω Λ : Type) where
  a : ι → Ω ≃ n
  b : ι → Λ ≃ n

/-- The registration link Ω_i → Λ_i read in a frame. -/
def regC (k : ι → Ω ≃ Λ) (F : Frame ι n Ω Λ) (i : ι) : Equiv.Perm n :=
  (F.a i).symm.trans ((k i).trans (F.b i))

/-- The persistence link Ω_i → Ω_j (the same possibilities) read in a frame. -/
def possC (F : Frame ι n Ω Λ) (i j : ι) : Equiv.Perm n := (F.a i).symm.trans (F.a j)

/-- The persistence link Λ_i → Λ_j (the same marks) read in a frame. -/
def markC (F : Frame ι n Ω Λ) (i j : ι) : Equiv.Perm n := (F.b i).symm.trans (F.b j)

/-- Independent change of numbering at every replay. -/
def regauge (F : Frame ι n Ω Λ) (g h : ι → Equiv.Perm n) : Frame ι n Ω Λ :=
  ⟨fun i => (F.a i).trans (g i), fun i => (F.b i).trans (h i)⟩

/-- Every change of frame is a regauging. -/
theorem regauge_reach (F F' : Frame ι n Ω Λ) :
    ∃ g h : ι → Equiv.Perm n, regauge F g h = F' := by
  refine ⟨fun i => (F.a i).symm.trans (F'.a i), fun i => (F.b i).symm.trans (F'.b i), ?_⟩
  cases F'
  simp only [regauge, Frame.mk.injEq]
  constructor <;> funext i <;> ext x <;> simp

/-- **Gauge law, registration links.** -/
theorem regC_regauge (k : ι → Ω ≃ Λ) (F : Frame ι n Ω Λ) (g h : ι → Equiv.Perm n) (i : ι) :
    regC k (regauge F g h) i = h i * regC k F i * (g i)⁻¹ := by
  ext x; rfl

/-- **Gauge law, persistence links of possibilities.** -/
theorem possC_regauge (F : Frame ι n Ω Λ) (g h : ι → Equiv.Perm n) (i j : ι) :
    possC (regauge F g h) i j = g j * possC F i j * (g i)⁻¹ := by
  ext x; rfl

/-- **Gauge law, persistence links of marks.** -/
theorem markC_regauge (F : Frame ι n Ω Λ) (g h : ι → Equiv.Perm n) (i j : ι) :
    markC (regauge F g h) i j = h j * markC F i j * (h i)⁻¹ := by
  ext x; rfl

/-! ## 2. Loops without registration links are flat -/

theorem possC_cocycle (F : Frame ι n Ω Λ) (i j l : ι) :
    possC F j l * possC F i j = possC F i l := by
  ext x; simp [possC]

theorem possC_self (F : Frame ι n Ω Λ) (i : ι) : possC F i i = 1 := by
  ext x; simp [possC]

/-- Persistence links are pure gauge: one regauging sets all of them to 1. -/
theorem possC_gauge_fix (F : Frame ι n Ω Λ) (i₀ : ι) (h : ι → Equiv.Perm n) :
    ∃ g : ι → Equiv.Perm n, ∀ i j, possC (regauge F g h) i j = 1 := by
  refine ⟨fun i => (F.a i).symm.trans (F.a i₀), fun i j => ?_⟩
  ext x; simp [possC, regauge]

/-! ## 3. The plaquette holonomy -/

/-- Holonomy of the plaquette Ω_i → Λ_i → Λ_j → Ω_j → Ω_i, based at Ω_i. -/
def hol (k : ι → Ω ≃ Λ) (F : Frame ι n Ω Λ) (i j : ι) : Equiv.Perm n :=
  (possC F i j)⁻¹ * (regC k F j)⁻¹ * markC F i j * regC k F i

/-- The plaquette holonomy is the relative permutation between the two registrations. -/
theorem hol_eq (k : ι → Ω ≃ Λ) (F : Frame ι n Ω Λ) (i j : ι) :
    hol k F i j = coordPerm (F.a i) (rel (k i) (k j)) := by
  ext x; simp [hol, regC, possC, markC, coordPerm, rel]

/-- **Holonomy changes by conjugation at the base point.** -/
theorem hol_regauge (k : ι → Ω ≃ Λ) (F : Frame ι n Ω Λ) (g h : ι → Equiv.Perm n) (i j : ι) :
    hol k (regauge F g h) i j = g i * hol k F i j * (g i)⁻¹ := by
  rw [hol_eq, hol_eq]
  exact coordPerm_change (F.a i) _ (g i)

theorem hol_cycleType [Fintype n] [DecidableEq n] (k : ι → Ω ≃ Λ) (F : Frame ι n Ω Λ)
    (g h : ι → Equiv.Perm n) (i j : ι) :
    (hol k (regauge F g h) i j).cycleType = (hol k F i j).cycleType := by
  rw [hol_regauge, Equiv.Perm.cycleType_conj]

/-- **Flat iff the registration did not change.** -/
theorem hol_eq_one_iff (k : ι → Ω ≃ Λ) (F : Frame ι n Ω Λ) (i j : ι) :
    hol k F i j = 1 ↔ k i = k j := by
  rw [hol_eq]
  constructor
  · intro h
    ext x
    have := Equiv.ext_iff.1 h (F.a i x)
    simp only [coordPerm, rel, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.Perm.coe_one, id_eq] at this
    have h2 := (F.a i).injective this
    rw [Equiv.symm_apply_eq] at h2
    exact h2.symm ▸ rfl
  · intro h
    ext x
    simp [coordPerm, rel, h]

/-- **Curvature cannot be gauged away.** -/
theorem curvature_not_removable (k : ι → Ω ≃ Λ) (i j : ι) (hk : k i ≠ k j) :
    ∀ F : Frame ι n Ω Λ, hol k F i j ≠ 1 :=
  fun F h => hk ((hol_eq_one_iff k F i j).1 h)

/-! ## 4. Time-only transports telescope -/

/-- The time transport over `m` steps from replay `i`: the product of the relative
permutations between successive registrations. -/
def timeHol (k : ℕ → Ω ≃ Λ) (i : ℕ) : ℕ → Equiv.Perm Ω
  | 0 => 1
  | m + 1 => rel (k (i + m)) (k (i + m + 1)) * timeHol k i m

theorem timeHol_eq (k : ℕ → Ω ≃ Λ) (i m : ℕ) : timeHol k i m = rel (k i) (k (i + m)) := by
  induction m with
  | zero => ext x; simp [timeHol, rel]
  | succ m ih =>
    rw [timeHol, ih]
    ext x; simp [rel, Nat.add_assoc]

/-- **Every replay cycle is flat**: if the registration recurs after `m` replays, the transport
around the cycle is the identity. -/
theorem timeHol_periodic (k : ℕ → Ω ≃ Λ) (i m : ℕ) (hp : k (i + m) = k i) :
    timeHol k i m = 1 := by
  rw [timeHol_eq, hp]; ext x; simp [rel]

/-! ## 5. The bigon: a second identification -/

/-- A second identification `P i : Ω ≃ Λ` read in a frame. -/
def pairC (P : ι → Ω ≃ Λ) (F : Frame ι n Ω Λ) (i : ι) : Equiv.Perm n :=
  (F.a i).symm.trans ((P i).trans (F.b i))

/-- Holonomy of the bigon Ω_i → Λ_i (registration) → Ω_i (back through P). -/
def bigon (k P : ι → Ω ≃ Λ) (F : Frame ι n Ω Λ) (i : ι) : Equiv.Perm n :=
  (pairC P F i)⁻¹ * regC k F i

theorem bigon_eq (k P : ι → Ω ≃ Λ) (F : Frame ι n Ω Λ) (i : ι) :
    bigon k P F i = coordPerm (F.a i) (rel (k i) (P i)) := by
  ext x; simp [bigon, pairC, regC, coordPerm, rel]

/-- The bigon holonomy is the spine permutation σ with marks paired through P. -/
theorem bigon_eq_spinePerm (k P : ι → Ω ≃ Λ) (F : Frame ι n Ω Λ) (i : ι) :
    bigon k P F i = spinePerm (k i) (F.a i) (selfNumbering (P i) (F.a i)) := by
  rw [bigon_eq, spinePerm_selfNumbering]

theorem bigon_regauge (k P : ι → Ω ≃ Λ) (F : Frame ι n Ω Λ) (g h : ι → Equiv.Perm n) (i : ι) :
    bigon k P (regauge F g h) i = g i * bigon k P F i * (g i)⁻¹ := by
  rw [bigon_eq, bigon_eq]
  exact coordPerm_change (F.a i) _ (g i)

theorem bigon_eq_one_iff (k P : ι → Ω ≃ Λ) (F : Frame ι n Ω Λ) (i : ι) :
    bigon k P F i = 1 ↔ k i = P i := by
  constructor
  · intro h
    ext x
    have := Equiv.ext_iff.1 h (F.a i x)
    simp only [bigon_eq, coordPerm, rel, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.Perm.coe_one, id_eq] at this
    have h2 := (F.a i).injective this
    rw [Equiv.symm_apply_eq] at h2
    exact h2.symm ▸ rfl
  · intro h
    ext x
    simp [bigon_eq, coordPerm, rel, h]

end Ladder

/-! ## 6. Native systems: curvature on the transient, flat after settling -/

section Systems

variable {n : Type}

/-- Every record-level quantity of every slice is unchanged by independent relabellings at each
replay: the local freedom is a redundancy of the records. -/
theorem slice_local_invariant [Fintype n] [DecidableEq n] (s : System)
    (Q : (n × n → ℝ) → ℝ) (hQ : RecordLevel Q) (F : Frame ℕ n s.Ω s.Λ)
    (g h : ℕ → Equiv.Perm n) (t : ℕ) :
    Q (coords (slice s t) ((regauge F g h).a t) ((regauge F g h).b t)) =
      Q (coords (slice s t) (F.a t) (F.b t)) :=
  hQ _ _ _ _ _

/-- **Flat after settling.** In a system satisfying the six, every plaquette between replays
after the settling replay is flat, in every frame. -/
theorem P_flat_eventually (s : System) (hP : P s) :
    ∃ N, ∀ (k : ℕ → s.Ω ≃ s.Λ), (∀ t, N ≤ t → Registers s t (k t)) →
      ∀ (F : Frame ℕ n s.Ω s.Λ) (i j : ℕ), N ≤ i → N ≤ j → hol k F i j = 1 := by
  obtain ⟨N, κ, hg, -⟩ := P_imp_Q s hP
  refine ⟨N, fun k hk F i j hi hj => (hol_eq_one_iff k F i j).2 ?_⟩
  have e : ∀ t, N ≤ t → ∀ x, k t x = κ x := fun t ht x =>
    ((hg t ht x (k t x)).1 ((hk t ht x (k t x)).2 rfl))
  ext x; rw [e i hi, e j hj]

/-- **A settled system is flat everywhere.** -/
theorem settled_flat (s : System) (hs : Settled s) (k : ℕ → s.Ω ≃ s.Λ)
    (hk : ∀ t, Registers s t (k t)) (F : Frame ℕ n s.Ω s.Λ) (i j : ℕ) : hol k F i j = 1 := by
  refine (hol_eq_one_iff k F i j).2 ?_
  have e : ∀ t x, k t x = kappa s hs x := fun t x =>
    (kappa_spec s hs x (k t x) t).1 ((hk t x (k t x)).2 rfl)
  ext x; rw [e i, e j]

/-- The registrations of `cycleSys`: a three-cycle at replay 0, the identity afterwards. -/
def kC : ℕ → Fin 3 ≃ Fin 3
  | 0 => finRotate 3
  | _ + 1 => Equiv.refl _

theorem kC_registers : ∀ t, Registers cycleSys t (kC t)
  | 0 => fun x l => by
      show (if (0 : ℕ) = 0 then l = finRotate 3 x else l = x) ↔ _
      simp [kC]
  | t + 1 => fun x l => by
      show (if t + 1 = 0 then l = finRotate 3 x else l = x) ↔ _
      simp [kC]

/-- **Curvature exists natively** (on the transient): in `cycleSys`, which satisfies the six, the
plaquette between replays 0 and 1 has holonomy ≠ 1 and not an involution, in every frame. -/
theorem cycleSys_curved :
    P cycleSys ∧ (∀ t, Registers cycleSys t (kC t)) ∧
      ∀ F : Frame ℕ (Fin 3) (Fin 3) (Fin 3),
        hol kC F 0 1 ≠ 1 ∧ hol kC F 0 1 * hol kC F 0 1 ≠ 1 := by
  refine ⟨P_cycleSys, kC_registers, fun F => ⟨curvature_not_removable kC 0 1 (by decide) F, ?_⟩⟩
  rw [hol_eq]
  intro h
  have h2 := (coordPerm_involution_iff (F.a 0) (rel (kC 0) (kC 1))).1 h
  revert h2
  decide

/-- After replay 1 `cycleSys` is flat. -/
theorem cycleSys_flat_after (F : Frame ℕ (Fin 3) (Fin 3) (Fin 3)) (i j : ℕ) :
    hol kC F (i + 1) (j + 1) = 1 :=
  (hol_eq_one_iff kC F _ _).2 rfl

/-- **Slice coordinates alone cannot compare replays**: some frame shows `cycleSys` with the same
coordinate registration at replays 0 and 1, although the plaquette is curved. -/
theorem naive_comparison_fails :
    ∃ F : Frame ℕ (Fin 3) (Fin 3) (Fin 3), regC kC F 0 = regC kC F 1 ∧ hol kC F 0 1 ≠ 1 := by
  refine ⟨⟨fun _ => Equiv.refl _, fun t => match t with
    | 0 => (finRotate 3).symm
    | _ + 1 => Equiv.refl _⟩, ?_, curvature_not_removable kC 0 1 (by decide) _⟩
  ext x; simp [regC, kC]

end Systems

/-! ## 7. The J-linear level: the τσ-commutant is not a redundancy -/

section Linear

/-- The three-cycle. -/
abbrev σ3 : Equiv.Perm (Fin 3) := finRotate 3

/-- A burden-preserving map in the commutant of τσ: (2/3)·1 + (2/3)·S − (1/3)·S⁻¹. -/
noncomputable def gJ (x : Fin 3 × Fin 3 → ℝ) : Fin 3 × Fin 3 → ℝ := fun p =>
  (2 / 3) * x p + (2 / 3) * x ((relabel σ3).symm p) - (1 / 3) * x (relabel σ3 p)

theorem gJ_comm_tau (x : Fin 3 × Fin 3 → ℝ) : gJ (tauC σ3 x) = tauC σ3 (gJ x) := by
  funext p
  simp only [gJ, tauC_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  ring

theorem gJ_burden (x : Fin 3 × Fin 3 → ℝ) : ∑ p, gJ x p ^ 2 = ∑ p, x p ^ 2 := by
  simp only [gJ, Fintype.sum_prod_type, Fin.sum_univ_three]
  have e : ∀ a b : Fin 3, (relabel σ3).symm (a, b) = ((finRotate 3).symm a, (finRotate 3).symm b) :=
    fun _ _ => rfl
  have f : ∀ a b : Fin 3, (relabel σ3) (a, b) = (finRotate 3 a, finRotate 3 b) := fun _ _ => rfl
  simp only [e, f]
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have s0 : (finRotate 3).symm 0 = 2 := by decide
  have s1 : (finRotate 3).symm 1 = 0 := by decide
  have s2 : (finRotate 3).symm 2 = 1 := by decide
  simp only [r0, r1, r2, s0, s1, s2]
  ring

/-- The point record: weight 1 on the pair (0, 0). -/
def delta : Fin 3 × Fin 3 → ℝ := fun p => if p = (0, 0) then 1 else 0

theorem gJ_delta_00 : gJ delta (0, 0) = 2 / 3 := by
  simp only [gJ, delta]
  have h1 : (relabel σ3).symm (0, 0) ≠ ((0 : Fin 3), (0 : Fin 3)) := by decide
  have h2 : (relabel σ3) (0, 0) ≠ ((0 : Fin 3), (0 : Fin 3)) := by decide
  simp [h1, h2]

/-- `gJ` is not a change of numbering. -/
theorem gJ_not_relabelling :
    ¬ ∃ π ρ : Equiv.Perm (Fin 3), ∀ x, gJ x = x ∘ π.prodCongr ρ := by
  rintro ⟨π, ρ, h⟩
  have := congrFun (h delta) (0, 0)
  rw [gJ_delta_00] at this
  simp only [Function.comp_apply, delta] at this
  split_ifs at this <;> norm_num at this

/-- The quartic quantity Σ x⁴. -/
def quart (x : Fin 3 × Fin 3 → ℝ) : ℝ := ∑ p, x p ^ 4

/-- Σ x⁴ is a quantity of the record (invariant under independent relabelling). -/
theorem quart_isoInvariant : ToE.BurdenCoverage.IsoInvariant quart := fun σ ρ x =>
  Equiv.sum_comp (σ.prodCongr ρ) (fun p => x p ^ 4)

/-- **`gJ` changes a record-level quantity**: it is not a native redundancy, although it commutes
with τσ and preserves the burden. -/
theorem gJ_changes_record : quart (gJ delta) ≠ quart delta := by
  simp only [quart, gJ, delta, Fintype.sum_prod_type, Fin.sum_univ_three]
  have e : ∀ a b : Fin 3, (relabel σ3).symm (a, b) = ((finRotate 3).symm a, (finRotate 3).symm b) :=
    fun _ _ => rfl
  have f : ∀ a b : Fin 3, (relabel σ3) (a, b) = (finRotate 3 a, finRotate 3 b) := fun _ _ => rfl
  simp only [e, f]
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have s0 : (finRotate 3).symm 0 = 2 := by decide
  have s1 : (finRotate 3).symm 1 = 0 := by decide
  have s2 : (finRotate 3).symm 2 = 1 := by decide
  simp only [r0, r1, r2, s0, s1, s2, Prod.mk.injEq]
  norm_num

end Linear

/-! ## 8. Joins: no link between the parts -/

section Join

open ToE.JoinAndLimit (sj)

variable {Ω Λ Ω' Λ' Ω₁ Λ₁ Ω₁' Λ₁' : Type}

/-- A join registers nothing across its parts. -/
theorem sj_no_cross (r : Ω → Λ → Prop) (r' : Ω' → Λ' → Prop) (x : Ω) (y : Ω') (l : Λ) (k : Λ') :
    ¬ sj r r' (.inl x) (.inr k) ∧ ¬ sj r r' (.inr y) (.inl l) :=
  ⟨id, id⟩

/-- Independent relabellings of the parts act on the join part by part. -/
theorem sj_relabel (r : Ω → Λ → Prop) (r' : Ω' → Λ' → Prop) (a : Ω₁ ≃ Ω) (b : Λ₁ ≃ Λ)
    (a' : Ω₁' ≃ Ω') (b' : Λ₁' ≃ Λ') (x : Ω₁ ⊕ Ω₁') (l : Λ₁ ⊕ Λ₁') :
    sj (fun x l => r (a x) (b l)) (fun y k => r' (a' y) (b' k)) x l ↔
      sj r r' (Sum.map a a' x) (Sum.map b b' l) := by
  cases x <;> cases l <;> exact Iff.rfl

end Join

end ToE.NativeGauge
