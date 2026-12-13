import Mathlib
import BurdenCoverage
import GeneratorExtensions
import NullAndO
import SpineJoin

/-!
# Burden is a quantity of the record, not of its coordinates

`BurdenCoverage.iso_burden_on_K` derives the block-blind burden α ‖M‖² + const on K from three
premises; the one left open was that the burden is invariant under independent relabellings
σ × ρ of possibilities and marks, although the coupling τ is only σ × σ-covariant. This file
reduces that premise to the principle already used for the conditions in 𝒢 (`IsoInvariant`):
a quantity of a system may not depend on how its possibilities and marks happen to be numbered.

## The model

A *weighted record* (`WRec`) is a set of possibilities Ω, a set of marks Λ and a real weight
w x l on each possibility–mark pair. This is the faithful model of a spine state: the state
space `SpineJoin.E n` is exactly real weights on possibility–mark pairs once possibilities and
marks are numbered by the same index set n, and K is the doubly stochastic part. A plain
registration system (`SixConditions.System`) at replay t is the 0/1 record `slice s t`
(weight 1 where `reg x l t` holds). Records are isomorphic (`WIso`) when a relabelling of
possibilities and an independent relabelling of marks carry one weight onto the other; for
slices this is exactly `NullAndO.Iso` (`sliceIso`).

The coordinates of a record (`coords r eΩ eΛ`) are its weights read through chosen numberings
eΩ : Ω ≃ n, eΛ : Λ ≃ n.

## Results

1. `coords_change`: changing the numberings changes the coordinates by exactly an independent
   relabelling σ × ρ; `coords_reach`: every σ × ρ arises from a change of numbering.
   `coords_iso`: isomorphic records have the same coordinates (in transported numberings).
2. The reduction. `recordLevel_iff`: a function F on coordinates is well defined on records
   (independent of the numbering) iff F is invariant under all σ × ρ
   (`BurdenCoverage.IsoInvariant`). `recordLevel_iff_descends`: equivalently F is the reading
   of a function Φ of records that is invariant under record isomorphism. The same holds on any
   class of coordinates (`recordLevelOn_iff`), in particular on K (`recordLevelOn_K_iff`), and
   for plain systems with 0/1 coordinates (`systemLevel_iff`, `systemLevel_iff_descends`, where
   the descended Φ respects `NullAndO.Iso`); its level sets are conditions in 𝒢
   (`descended_levels_isoInvariant`, `GeneratorExtensions.IsoInvariant`).
3. τ is not a record-level object. `tau_diag_covariant`: under a diagonal change of numbering
   π × π, τσ is carried to τ(π⁻¹σπ). `tau_indep_transport`: under an independent change π × ρ it
   is carried to the coupling of (π⁻¹σπ) × (ρ⁻¹σρ), which is a κ-relabelling exactly when
   π⁻¹σπ = ρ⁻¹σρ (`prodCongr_eq_relabel_iff`). `tau_not_recordLevel`: for the 3-cycle on three
   possibilities and the swap of two marks, no coupling τσ' whatever reproduces the transported
   τσ. The extra structure τ uses is a pairing of possibilities with marks: `pairing_change`
   shows a change of numbering keeps the induced pairing Ω ≃ Λ iff it is diagonal (σ = ρ), and
   `tau_paired_formula`, `tau_paired_welldefined` show τ is well defined on records *with* a
   pairing: read back through any numbering compatible with the pairing it is the same function
   of the record, its κ-permutation and the pairing.
   So the asymmetry is principled: burden is a function of the record; τ is a function of the
   record together with its pairing.
4. `status_burden_on_K` (main): a burden that is (i) a quantity of the record, (ii) additive
   with differentiable profiles, (iii) conserved along one non-zero coupling τσ, is
   α ‖M‖² + const on K. Premise (i) is the same principle as `IsoInvariant` conditions in 𝒢.
5. `diag_not_recordLevel`: Σ_i x_ii² (the diagonal burden, invariant under σ × σ) is not a
   quantity of the record: some record and two numberings give it different values.
-/

namespace ToE.BurdenIsStatus

open ToE.SixConditions ToE.TauHistory ToE.BurdenCoverage

/-! ## Weighted records and their coordinates -/

/-- A weighted record: possibilities, marks and a real weight on every pair. -/
structure WRec where
  Ω : Type
  Λ : Type
  w : Ω → Λ → ℝ

/-- Isomorphism of weighted records: independent relabellings of possibilities and marks
carrying one weight onto the other. -/
structure WIso (r r' : WRec) where
  eΩ : r.Ω ≃ r'.Ω
  eΛ : r.Λ ≃ r'.Λ
  w_eq : ∀ x l, r'.w (eΩ x) (eΛ l) = r.w x l

/-- The 0/1 record of a registration system at replay t. -/
noncomputable def slice (s : System) (t : ℕ) : WRec where
  Ω := s.Ω
  Λ := s.Λ
  w x l := by classical exact if s.reg x l t then 1 else 0

/-- `NullAndO.Iso` gives an isomorphism of the slices at every replay. -/
noncomputable def sliceIso {s s' : System} (e : ToE.NullAndO.Iso s s') (t : ℕ) :
    WIso (slice s t) (slice s' t) where
  eΩ := e.eΩ
  eΛ := e.eΛ
  w_eq x l := by
    classical
    simp only [slice]
    exact if_congr (e.reg_iff x l t).symm rfl rfl

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The coordinates of a record read through numberings of possibilities and marks. -/
def coords (r : WRec) (eΩ : r.Ω ≃ n) (eΛ : r.Λ ≃ n) : n × n → ℝ :=
  fun p => r.w (eΩ.symm p.1) (eΛ.symm p.2)

omit [Fintype n] [DecidableEq n] in
/-- Changing the numberings changes the coordinates by an independent relabelling σ × ρ. -/
theorem coords_change (r : WRec) (eΩ eΩ' : r.Ω ≃ n) (eΛ eΛ' : r.Λ ≃ n) :
    coords r eΩ' eΛ' =
      coords r eΩ eΛ ∘ (Equiv.prodCongr (eΩ'.symm.trans eΩ) (eΛ'.symm.trans eΛ) : n × n → n × n) := by
  funext p; simp [coords]

omit [Fintype n] [DecidableEq n] in
/-- Every independent relabelling σ × ρ arises from a change of numbering. -/
theorem coords_reach (r : WRec) (eΩ : r.Ω ≃ n) (eΛ : r.Λ ≃ n) (σ ρ : Equiv.Perm n) :
    coords r (eΩ.trans σ.symm) (eΛ.trans ρ.symm) = coords r eΩ eΛ ∘ σ.prodCongr ρ := by
  funext p; simp [coords]

omit [Fintype n] [DecidableEq n] in
/-- Isomorphic records have the same coordinates, in transported numberings. -/
theorem coords_iso {r r' : WRec} (I : WIso r r') (eΩ : r.Ω ≃ n) (eΛ : r.Λ ≃ n) :
    coords r' (I.eΩ.symm.trans eΩ) (I.eΛ.symm.trans eΛ) = coords r eΩ eΛ := by
  funext p; simp [coords, I.w_eq]

omit [Fintype n] [DecidableEq n] in
/-- Every coordinate vector is the coordinates of a record (itself, numbered by the identity). -/
theorem coords_self (x : n × n → ℝ) :
    coords ⟨n, n, fun i j => x (i, j)⟩ (Equiv.refl n) (Equiv.refl n) = x := rfl

/-! ## The reduction: record-level quantities are exactly the σ × ρ-invariant ones -/

/-- F is a quantity of the record: its value does not depend on the chosen numberings. -/
def RecordLevel (F : (n × n → ℝ) → ℝ) : Prop :=
  ∀ (r : WRec) (eΩ eΩ' : r.Ω ≃ n) (eΛ eΛ' : r.Λ ≃ n),
    F (coords r eΩ eΛ) = F (coords r eΩ' eΛ')

omit [Fintype n] [DecidableEq n] in
/-- **Reduction.** A function of coordinates is well defined on records iff it is invariant under
independent relabelling of possibilities and marks. -/
theorem recordLevel_iff (F : (n × n → ℝ) → ℝ) : RecordLevel F ↔ IsoInvariant F := by
  constructor
  · intro h σ ρ x
    have := h ⟨n, n, fun i j => x (i, j)⟩ (Equiv.refl n) ((Equiv.refl n).trans σ.symm)
      (Equiv.refl n) ((Equiv.refl n).trans ρ.symm)
    rw [coords_reach, coords_self] at this
    exact this.symm
  · intro h r eΩ eΩ' eΛ eΛ'
    rw [coords_change r eΩ eΩ' eΛ eΛ']
    exact (h _ _ _).symm

omit [Fintype n] [DecidableEq n] in
/-- **Reduction, descended form.** F is well defined on records iff it is the coordinate reading
of a function of records invariant under record isomorphism. -/
theorem recordLevel_iff_descends (F : (n × n → ℝ) → ℝ) :
    RecordLevel F ↔ ∃ Φ : WRec → ℝ, (∀ r r', Nonempty (WIso r r') → Φ r = Φ r') ∧
      ∀ r (eΩ : r.Ω ≃ n) (eΛ : r.Λ ≃ n), F (coords r eΩ eΛ) = Φ r := by
  classical
  constructor
  · intro h
    let Φ : WRec → ℝ := fun r =>
      Classical.epsilon (fun c => ∃ (eΩ : r.Ω ≃ n) (eΛ : r.Λ ≃ n), F (coords r eΩ eΛ) = c)
    have hΦ : ∀ r (eΩ : r.Ω ≃ n) (eΛ : r.Λ ≃ n), F (coords r eΩ eΛ) = Φ r := by
      intro r eΩ eΛ
      obtain ⟨a, b, hab⟩ := Classical.epsilon_spec (p := fun c => ∃ (eΩ : r.Ω ≃ n)
        (eΛ : r.Λ ≃ n), F (coords r eΩ eΛ) = c) ⟨_, eΩ, eΛ, rfl⟩
      exact (h r eΩ a eΛ b).trans hab
    refine ⟨Φ, fun r r' ⟨I⟩ => ?_, hΦ⟩
    by_cases hr : Nonempty (r.Ω ≃ n) ∧ Nonempty (r.Λ ≃ n)
    · obtain ⟨⟨eΩ⟩, ⟨eΛ⟩⟩ := hr
      rw [← hΦ r eΩ eΛ, ← hΦ r' (I.eΩ.symm.trans eΩ) (I.eΛ.symm.trans eΛ), coords_iso]
    · have hr' : ¬ (Nonempty (r'.Ω ≃ n) ∧ Nonempty (r'.Λ ≃ n)) := by
        rintro ⟨⟨a⟩, ⟨b⟩⟩; exact hr ⟨⟨I.eΩ.trans a⟩, ⟨I.eΛ.trans b⟩⟩
      show Classical.epsilon _ = Classical.epsilon _
      congr 1
      funext c
      exact propext ⟨fun ⟨a, b, _⟩ => absurd ⟨⟨a⟩, ⟨b⟩⟩ hr,
        fun ⟨a, b, _⟩ => absurd ⟨⟨a⟩, ⟨b⟩⟩ hr'⟩
  · rintro ⟨Φ, -, hΦ⟩ r eΩ eΩ' eΛ eΛ'
    rw [hΦ, hΦ]

/-- F is a quantity of the record on a class S of coordinates. -/
def RecordLevelOn (S : Set (n × n → ℝ)) (F : (n × n → ℝ) → ℝ) : Prop :=
  ∀ (r : WRec) (eΩ eΩ' : r.Ω ≃ n) (eΛ eΛ' : r.Λ ≃ n),
    coords r eΩ eΛ ∈ S → F (coords r eΩ eΛ) = F (coords r eΩ' eΛ')

/-- σ × ρ-invariance on a class S of coordinates. -/
def IsoInvariantOn (S : Set (n × n → ℝ)) (F : (n × n → ℝ) → ℝ) : Prop :=
  ∀ σ ρ : Equiv.Perm n, ∀ x ∈ S, F (x ∘ σ.prodCongr ρ) = F x

omit [Fintype n] [DecidableEq n] in
/-- The reduction on any class of coordinates. -/
theorem recordLevelOn_iff (S : Set (n × n → ℝ)) (F : (n × n → ℝ) → ℝ) :
    RecordLevelOn S F ↔ IsoInvariantOn S F := by
  constructor
  · intro h σ ρ x hx
    have := h ⟨n, n, fun i j => x (i, j)⟩ (Equiv.refl n) ((Equiv.refl n).trans σ.symm)
      (Equiv.refl n) ((Equiv.refl n).trans ρ.symm) (by rw [coords_self]; exact hx)
    rw [coords_reach, coords_self] at this
    exact this.symm
  · intro h r eΩ eΩ' eΛ eΛ' hS
    rw [coords_change r eΩ eΩ' eΛ eΛ']
    exact (h _ _ _ hS).symm

/-- The closure set K in coordinates: doubly stochastic weights. -/
def Kc (n : Type) [Fintype n] [DecidableEq n] : Set (n × n → ℝ) :=
  {x | Matrix.of (fun i j => x (i, j)) ∈ doublyStochastic ℝ n}

/-- On the arena: a function is well defined on doubly stochastic records iff it is σ × ρ-invariant
on K. -/
theorem recordLevelOn_K_iff (F : (n × n → ℝ) → ℝ) :
    RecordLevelOn (Kc n) F ↔ IsoInvariantOn (Kc n) F :=
  recordLevelOn_iff _ F

/-! ### Plain registration systems (0/1 coordinates, `NullAndO.Iso`) -/

/-- 0/1 coordinates. -/
def Bin (n : Type) : Set (n × n → ℝ) := {x | ∀ p, x p = 0 ∨ x p = 1}

/-- F is a quantity of the system: at every replay, its value on the 0/1 registration matrix does
not depend on the numberings. -/
def SystemLevel (F : (n × n → ℝ) → ℝ) : Prop :=
  ∀ (s : System) (t : ℕ) (eΩ eΩ' : s.Ω ≃ n) (eΛ eΛ' : s.Λ ≃ n),
    F (coords (slice s t) eΩ eΛ) = F (coords (slice s t) eΩ' eΛ')

omit [Fintype n] [DecidableEq n] in
theorem coords_slice_bin (s : System) (t : ℕ) (eΩ : s.Ω ≃ n) (eΛ : s.Λ ≃ n) :
    coords (slice s t) eΩ eΛ ∈ Bin n := by
  classical
  intro p
  simp only [coords, slice]
  split_ifs <;> simp

omit [Fintype n] [DecidableEq n] in
/-- Every 0/1 matrix is the registration matrix of a system. -/
theorem bin_is_slice (x : n × n → ℝ) (hx : x ∈ Bin n) :
    coords (slice ⟨n, n, fun i j _ => x (i, j) = 1⟩ 0) (Equiv.refl n) (Equiv.refl n) = x := by
  classical
  funext p
  rcases hx p with h | h <;> simp [coords, slice, h] <;>
    first
    | (change ¬ x p = 1; rw [h]; norm_num)
    | (change x p = 1; exact h)

omit [Fintype n] [DecidableEq n] in
/-- **Reduction for systems.** A function of 0/1 registration matrices is a quantity of the
system iff it is invariant under independent relabelling on 0/1 matrices. -/
theorem systemLevel_iff (F : (n × n → ℝ) → ℝ) : SystemLevel F ↔ IsoInvariantOn (Bin n) F := by
  constructor
  · intro h σ ρ x hx
    have e0 := bin_is_slice x hx
    have e1 := coords_reach (slice ⟨n, n, fun i j _ => x (i, j) = 1⟩ 0) (Equiv.refl n)
      (Equiv.refl n) σ ρ
    have key : F (coords (slice ⟨n, n, fun i j _ => x (i, j) = 1⟩ 0) (Equiv.refl n)
        (Equiv.refl n) ∘ σ.prodCongr ρ) =
        F (coords (slice ⟨n, n, fun i j _ => x (i, j) = 1⟩ 0) (Equiv.refl n) (Equiv.refl n)) := by
      rw [← e1]; exact (h _ 0 _ _ _ _).symm
    rwa [e0] at key
  · intro h s t eΩ eΩ' eΛ eΛ'
    rw [coords_change (slice s t) eΩ eΩ' eΛ eΛ']
    exact (h _ _ _ (coords_slice_bin s t eΩ eΛ)).symm

omit [Fintype n] [DecidableEq n] in
/-- **Reduction for systems, descended form.** F is a quantity of the system iff it is the
reading of a function of systems and replays that respects `NullAndO.Iso`. -/
theorem systemLevel_iff_descends (F : (n × n → ℝ) → ℝ) :
    SystemLevel F ↔ ∃ Φ : System → ℕ → ℝ,
      (∀ s s', Nonempty (ToE.NullAndO.Iso s s') → ∀ t, Φ s t = Φ s' t) ∧
      ∀ s t (eΩ : s.Ω ≃ n) (eΛ : s.Λ ≃ n), F (coords (slice s t) eΩ eΛ) = Φ s t := by
  classical
  constructor
  · intro h
    let Φ : System → ℕ → ℝ := fun s t =>
      Classical.epsilon (fun c => ∃ (eΩ : s.Ω ≃ n) (eΛ : s.Λ ≃ n),
        F (coords (slice s t) eΩ eΛ) = c)
    have hΦ : ∀ s t (eΩ : s.Ω ≃ n) (eΛ : s.Λ ≃ n), F (coords (slice s t) eΩ eΛ) = Φ s t := by
      intro s t eΩ eΛ
      obtain ⟨a, b, hab⟩ := Classical.epsilon_spec (p := fun c => ∃ (eΩ : s.Ω ≃ n)
        (eΛ : s.Λ ≃ n), F (coords (slice s t) eΩ eΛ) = c) ⟨_, eΩ, eΛ, rfl⟩
      exact (h s t eΩ a eΛ b).trans hab
    refine ⟨Φ, fun s s' ⟨e⟩ t => ?_, hΦ⟩
    by_cases hs : Nonempty (s.Ω ≃ n) ∧ Nonempty (s.Λ ≃ n)
    · obtain ⟨⟨eΩ⟩, ⟨eΛ⟩⟩ := hs
      rw [← hΦ s t eΩ eΛ, ← hΦ s' t (e.eΩ.symm.trans eΩ) (e.eΛ.symm.trans eΛ)]
      exact congrArg F (coords_iso (sliceIso e t) eΩ eΛ).symm
    · have hs' : ¬ (Nonempty (s'.Ω ≃ n) ∧ Nonempty (s'.Λ ≃ n)) := by
        rintro ⟨⟨a⟩, ⟨b⟩⟩; exact hs ⟨⟨e.eΩ.trans a⟩, ⟨e.eΛ.trans b⟩⟩
      show Classical.epsilon _ = Classical.epsilon _
      congr 1
      funext c
      exact propext ⟨fun ⟨a, b, _⟩ => absurd ⟨⟨a⟩, ⟨b⟩⟩ hs,
        fun ⟨a, b, _⟩ => absurd ⟨⟨a⟩, ⟨b⟩⟩ hs'⟩
  · rintro ⟨Φ, -, hΦ⟩ s t eΩ eΩ' eΛ eΛ'
    rw [hΦ, hΦ]

/-- The descended quantity's level sets are conditions in 𝒢: the same iso-invariance as the six
conditions (`GeneratorExtensions.IsoInvariant`). -/
theorem descended_levels_isoInvariant (Φ : System → ℕ → ℝ)
    (hΦ : ∀ s s', Nonempty (ToE.NullAndO.Iso s s') → ∀ t, Φ s t = Φ s' t) (t : ℕ) (c : ℝ) :
    ToE.GeneratorExtensions.IsoInvariant (fun s => Φ s t = c) :=
  fun s s' he h => (hΦ s s' he t).symm.trans h

/-! ## τ is not a record-level object: it needs a pairing of possibilities with marks -/

/-- The coupling of a pair permutation E: `(τ_E x)_p = x(E⁻¹ p) − x(E p)`; τσ is `τ_{σ × σ}`. -/
def tauP {ι : Type} (E : Equiv.Perm ι) (x : ι → ℝ) : ι → ℝ := fun p => x (E.symm p) - x (E p)

omit [DecidableEq n] in
theorem tauC_eq_tauP (σ : Equiv.Perm n) (x : n × n → ℝ) : tauC σ x = tauP (relabel σ) x := rfl

/-- Transport of a coupling by any relabelling e of pairs. -/
theorem tauP_transport {ι : Type} (E e : Equiv.Perm ι) (x : ι → ℝ) :
    tauP E x ∘ e = tauP (e.trans (E.trans e.symm)) (x ∘ e) := by
  funext p; simp [tauP]

omit [Fintype n] [DecidableEq n] in
/-- Conjugating a κ-relabelling by a diagonal relabelling gives a κ-relabelling. -/
theorem relabel_conj (σ π : Equiv.Perm n) :
    (relabel π).trans ((relabel σ).trans (relabel π).symm) = relabel (π.trans (σ.trans π.symm)) := by
  ext p <;> simp [relabel]

omit [DecidableEq n] in
/-- **τ is σ × σ-covariant**: a diagonal change of numbering π × π carries τσ to τ(π⁻¹σπ). -/
theorem tau_diag_covariant (σ π : Equiv.Perm n) (x : n × n → ℝ) :
    tauC σ x ∘ relabel π = tauC (π.trans (σ.trans π.symm)) (x ∘ relabel π) := by
  rw [tauC_eq_tauP, tauP_transport, relabel_conj]; rfl

omit [DecidableEq n] in
/-- Under an independent change of numbering π × ρ, τσ is carried to the coupling of
(π⁻¹σπ) × (ρ⁻¹σρ). -/
theorem tau_indep_transport (σ π ρ : Equiv.Perm n) (x : n × n → ℝ) :
    tauC σ x ∘ π.prodCongr ρ =
      tauP ((π.trans (σ.trans π.symm)).prodCongr (ρ.trans (σ.trans ρ.symm)))
        (x ∘ π.prodCongr ρ) := by
  rw [tauC_eq_tauP, tauP_transport]
  congr 1

omit [Fintype n] [DecidableEq n] in
/-- A pair permutation a × b is a κ-relabelling c × c iff a = b = c. -/
theorem prodCongr_eq_relabel_iff [Nonempty n] (a b c : Equiv.Perm n) :
    a.prodCongr b = relabel c ↔ a = c ∧ b = c := by
  constructor
  · intro h
    obtain ⟨i0⟩ := ‹Nonempty n›
    refine ⟨Equiv.ext fun i => ?_, Equiv.ext fun j => ?_⟩
    · have := congrArg Prod.fst (Equiv.ext_iff.1 h (i, i0)); simpa [relabel] using this
    · have := congrArg Prod.snd (Equiv.ext_iff.1 h (i0, j)); simpa [relabel] using this
  · rintro ⟨rfl, rfl⟩; rfl

omit [Fintype n] [DecidableEq n] in
/-- So τσ transported by π × ρ is again the coupling of a κ-relabelling iff π⁻¹σπ = ρ⁻¹σρ. -/
theorem transported_is_kappa_iff [Nonempty n] (σ π ρ : Equiv.Perm n) :
    (∃ c, (π.trans (σ.trans π.symm)).prodCongr (ρ.trans (σ.trans ρ.symm)) = relabel c) ↔
      π.trans (σ.trans π.symm) = ρ.trans (σ.trans ρ.symm) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨h1, h2⟩ := (prodCongr_eq_relabel_iff _ _ _).1 hc
    rw [h1, h2]
  · intro h; exact ⟨_, (prodCongr_eq_relabel_iff _ _ _).2 ⟨rfl, h.symm⟩⟩

/-- A coupling determines its pair permutation at every point not of period two. -/
theorem tauP_determines {ι : Type} (E E' : Equiv.Perm ι) (h : ∀ x, tauP E' x = tauP E x)
    (q : ι) (hq : E (E q) ≠ q) : E' q = E q := by
  classical
  have := congrFun (h (fun r => if r = q then 1 else 0)) (E q)
  by_contra hne
  have h1 : E'.symm (E q) ≠ q := fun h' => hne (by simpa using (congrArg E' h').symm)
  simp only [tauP, Equiv.symm_apply_apply, hq, h1, ↓reduceIte] at this
  split_ifs at this <;> norm_num at this

/-- **τ is not a quantity of the record.** For the 3-cycle σ on three possibilities (a non-zero
coupling) and the swap ρ of two marks, no coupling τσ' whatever reproduces τσ transported by the
independent change of numbering 1 × ρ. -/
theorem tau_not_recordLevel :
    tauC (finRotate 3) ≠ 0 ∧
    ∀ σ' : Equiv.Perm (Fin 3), ¬ ∀ x : Fin 3 × Fin 3 → ℝ,
      tauC σ' (x ∘ (1 : Equiv.Perm (Fin 3)).prodCongr (Equiv.swap 0 1)) =
        tauC (finRotate 3) x ∘ (1 : Equiv.Perm (Fin 3)).prodCongr (Equiv.swap 0 1) := by
  constructor
  · intro h0
    have hq := tauP_determines (relabel (finRotate 3)) (Equiv.refl _) (fun x => by
        rw [← tauC_eq_tauP, h0]; funext p; simp [tauP]) (0, 0) (by decide)
    revert hq; decide
  · intro σ' h
    set π : Equiv.Perm (Fin 3) := 1
    set ρ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    set E : Equiv.Perm (Fin 3 × Fin 3) := (π.trans ((finRotate 3).trans π.symm)).prodCongr
          (ρ.trans ((finRotate 3).trans ρ.symm)) with hEdef
    have hE : ∀ x, tauP (relabel σ') (x ∘ π.prodCongr ρ) = tauP E (x ∘ π.prodCongr ρ) :=
      fun x => by rw [hEdef, ← tau_indep_transport, ← tauC_eq_tauP]; exact h x
    have hE' : ∀ y, tauP (relabel σ') y = tauP E y := fun y => by
      have hx : (y ∘ (π.prodCongr ρ).symm) ∘ (π.prodCongr ρ) = y := by
        funext p; simp only [Function.comp_apply, Equiv.symm_apply_apply]
      have := hE (y ∘ (π.prodCongr ρ).symm)
      rwa [hx] at this
    have hval : E (0, 0) = (1, 2) := by rw [hEdef]; decide
    have hper : E (E (0, 0)) ≠ (0, 0) := by rw [hEdef]; decide
    have h00 := tauP_determines _ _ hE' (0, 0) hper
    rw [hval] at h00
    simp only [relabel, Equiv.prodCongr_apply, Prod.map, Prod.mk.injEq] at h00
    obtain ⟨h1, h2⟩ := h00
    rw [h1] at h2
    exact absurd h2 (by decide)

/-- The pairing of possibilities with marks induced by two numberings by the same index set. -/
def pairing {Ω Λ : Type} (eΩ : Ω ≃ n) (eΛ : Λ ≃ n) : Ω ≃ Λ := eΩ.trans eΛ.symm

omit [Fintype n] [DecidableEq n] in
/-- A change of numbering keeps the induced pairing iff it is diagonal: σ = ρ. -/
theorem pairing_change {Ω Λ : Type} (eΩ : Ω ≃ n) (eΛ : Λ ≃ n) (σ ρ : Equiv.Perm n) :
    pairing (eΩ.trans σ.symm) (eΛ.trans ρ.symm) = pairing eΩ eΛ ↔ σ = ρ := by
  constructor
  · intro h
    refine Equiv.ext fun i => ?_
    have := Equiv.ext_iff.1 h (eΩ.symm (σ i))
    simp only [pairing, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq] at this
    exact ((congrArg ρ (σ.symm_apply_apply i).symm).trans this).symm
  · rintro rfl; ext x; simp [pairing]

/-- Read coordinates back as weights on the record's own pairs. -/
def readBack {Ω Λ : Type} (eΩ : Ω ≃ n) (eΛ : Λ ≃ n) (y : n × n → ℝ) : Ω → Λ → ℝ :=
  fun x l => y (eΩ x, eΛ l)

/-- The coordinate registration permutation of a κ-permutation g of possibilities. -/
def coordPerm {Ω : Type} (eΩ : Ω ≃ n) (g : Equiv.Perm Ω) : Equiv.Perm n :=
  eΩ.symm.trans (g.trans eΩ)

omit [DecidableEq n] in
/-- **τ on a paired record.** Read through any numbering compatible with a pairing P (marks
numbered by eΛ = P⁻¹ ∘ eΩ), τ of the record's coordinates is the explicit function of the record,
its κ-permutation g and the pairing: w(g⁻¹x, P g⁻¹ P⁻¹ l) − w(g x, P g P⁻¹ l). -/
theorem tau_paired_formula (r : WRec) (P : r.Ω ≃ r.Λ) (g : Equiv.Perm r.Ω) (eΩ : r.Ω ≃ n)
    (x : r.Ω) (l : r.Λ) :
    readBack eΩ (P.symm.trans eΩ)
        (tauC (coordPerm eΩ g) (coords r eΩ (P.symm.trans eΩ))) x l =
      r.w (g.symm x) (P (g.symm (P.symm l))) - r.w (g x) (P (g (P.symm l))) := by
  simp [readBack, tauC_apply, relabel, coordPerm, coords]

omit [DecidableEq n] in
/-- So τ is well defined on records with a pairing: any two compatible numberings agree. -/
theorem tau_paired_welldefined (r : WRec) (P : r.Ω ≃ r.Λ) (g : Equiv.Perm r.Ω)
    (eΩ eΩ' : r.Ω ≃ n) :
    readBack eΩ (P.symm.trans eΩ) (tauC (coordPerm eΩ g) (coords r eΩ (P.symm.trans eΩ))) =
      readBack eΩ' (P.symm.trans eΩ')
        (tauC (coordPerm eΩ' g) (coords r eΩ' (P.symm.trans eΩ'))) := by
  funext x l; rw [tau_paired_formula, tau_paired_formula]

/-! ## The combined theorem -/

/-- **Main.** A burden that is (i) a quantity of the record, (ii) additive with differentiable
per-pair profiles, (iii) conserved along one non-zero realised coupling τσ, is α ‖M‖² + const on
the closure set K. Premise (i) is the iso-invariance of 𝒢 conditions, applied to a quantity. -/
theorem status_burden_on_K (g : n × n → ℝ → ℝ) (hg : ∀ q, Differentiable ℝ (g q))
    (hrec : RecordLevel (addB g)) (σ : Equiv.Perm n) (hσ : tauC σ ≠ 0)
    (hcons : FlowConserved (addB g) (tauC σ)) :
    ∃ α d : ℝ, ∀ M ∈ doublyStochastic ℝ n,
      addB g (fun p => M p.1 p.2) = α * ∑ p : n × n, (M p.1 p.2) ^ 2 + d :=
  iso_burden_on_K g hg ((recordLevel_iff _).1 hrec) σ hσ hcons

/-- The same with the premise in descended form: the burden is the coordinate reading of a
function of records invariant under record isomorphism. -/
theorem status_burden_on_K' (g : n × n → ℝ → ℝ) (hg : ∀ q, Differentiable ℝ (g q))
    (Φ : WRec → ℝ) (hΦ : ∀ r (eΩ : r.Ω ≃ n) (eΛ : r.Λ ≃ n), addB g (coords r eΩ eΛ) = Φ r)
    (σ : Equiv.Perm n) (hσ : tauC σ ≠ 0) (hcons : FlowConserved (addB g) (tauC σ)) :
    ∃ α d : ℝ, ∀ M ∈ doublyStochastic ℝ n,
      addB g (fun p => M p.1 p.2) = α * ∑ p : n × n, (M p.1 p.2) ^ 2 + d :=
  status_burden_on_K g hg (fun r eΩ eΩ' eΛ eΛ' => by rw [hΦ, hΦ]) σ hσ hcons

/-! ## Countermodel: the coordinate-dependent diagonal burden -/

/-- Σ_i x_ii² (invariant under σ × σ, conserved by every τσ) is not a quantity of the record. -/
theorem diag_not_recordLevel [Nontrivial n] :
    ¬ RecordLevel (wBurden (diagW (n := n)) (fun _ => 0)) := fun h =>
  diag_not_iso ((recordLevel_iff _).1 h)

/-- Explicitly: some record and two numberings give the diagonal burden different values. -/
theorem diag_two_numberings [Nontrivial n] :
    ∃ (r : WRec) (eΩ eΩ' : r.Ω ≃ n) (eΛ eΛ' : r.Λ ≃ n),
      wBurden (diagW (n := n)) (fun _ => 0) (coords r eΩ eΛ) ≠
        wBurden (diagW (n := n)) (fun _ => 0) (coords r eΩ' eΛ') := by
  by_contra h
  apply diag_not_recordLevel (n := n)
  intro r a b c d
  by_contra hne
  exact h ⟨r, a, b, c, d, hne⟩

end ToE.BurdenIsStatus
