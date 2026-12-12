import Mathlib
import ScaleSpaces

/-!
# The scale bridge from re-entry: G + O ⇒ B (structural clauses)

`ScaleSpaces` states the scale form of the bridge law: at each replay (a step of resolution) a
registration satisfies O, A, C and F; S holds as refinement; R holds in the limit. There it is a
postulate. This file derives its structural clauses from generation and re-entry.

## The model

A *re-entry tower* `Tower X M` is a state space `X`, a generation step `f : X → X` that takes
registered output back as input, and a one-step readout `ρ : X → M` with finitely many values
(A at a single replay). The depth-t record of a state is the list of what it registers over t
re-entries, `readout t x = [ρ x, ρ (f x), …, ρ (f^[t] x)]`.

## What is proved

B2 (scale from generation and re-entry).
* `readout_finite`: each depth has finitely many records (A at every scale).
* `readout_refine`: the depth-t record is the depth-(t+1) record with its last entry dropped
  (S as refinement: each scale is determined by the next).
* `readout_eq_depth`, `readout_eq_iff`: two states agree at depth t iff their first t+1 readouts
  agree; they agree at every depth iff they are future-indistinguishable (`FutEq`).
* `scaleData`: the tower gives a `ScaleSpaces.ScaleData` on the future quotient `Fut`, and
  `scaleDataOfSeparating` gives one on `X` itself when futures separate states.
* `reentry_bridge`: on the quotient, A, C and F hold at every scale, every scale refines into
  the next, and R holds in the limit (`HistorySeparates`). `mk_eq_iff`: the limit separation is
  exactly future-indistinguishability. `history_iff_futures`: on `X` itself R in the limit holds
  iff futures separate states.
* `OAt_iff`, `OAt_mono`, `condO_iff`: O at scale t (two states with different depth-t records)
  holds iff some two states differ in one of their first t+1 readouts; once it holds it holds at
  every finer scale; and the quotient is non-trivial iff O holds at some scale.

B1 (relative measurement from retained distinctions).
* `count D t k c`: the number of scale-(t+k) cells inside the scale-t cell `c`. `ratio`: the
  comparison of two cells by these counts.
* `count_relabel`, `ratio_relabel`: counts and ratios are invariant under any relabelling of the
  marks that is injective on each scale (a change of units or representation).
* `count_of_same_kernels`: counts depend only on which states each scale identifies.
* `count_comap_equiv`: counts are invariant under transporting the registration along a
  bijection of the carrier (for ℝ, a change of origin or unit is such a bijection).
* `shift`, `shift_ne`, `count_shift`: the simplest case where the absolute value is not fixed:
  shifting every mark by one gives a different scale registration with identical counts.

B3 (uniqueness and maximality).
* `relabel_of_same_kernels`: a scale registration is determined by its partitions up to a
  relabelling commuting with refinement. So the tower fixes the bridge up to representation.
* `not_R_at_scale`: on an infinite carrier R fails at every finite scale (continuum barrier).
* `not_S_of_strict`: literal S fails at any scale where refinement is strict, and
  `strict_infinitely_often`: on an infinite carrier refinement is strict at infinitely many
  scales. So S holds only as refinement.
* `drop_sep_countermodel`: refinement without limit separation does not reconstruct points.
  `drop_refine_countermodel`: separation without refinement leaves the coarse scale undetermined
  by the fine one (the scales are not successive resolutions).
* Verdict: on an infinite carrier with finitely many marks per scale, A, C, F per scale are
  forced by the tower; R at a finite scale and literal S are impossible; refinement and limit
  separation are each needed and each is supplied by re-entry (separation only on the future
  quotient). The scale form is the strongest consistent form of the six conditions.

## What stays open (B4)

These results make the structural clauses of the scale bridge theorems about re-entry towers.
They do not derive:
* the identification *observable = registration*: that each physical observable is a re-entry
  tower of this kind (a finite-valued readout iterated along the generation step). This is the
  remaining bridge premise, now stated as an identification rather than a list of conditions;
* the absolute, dimensionful scale: the tower fixes only counts and their ratios (dimensionless
  relations); the label or unit assigned to a cell is a free choice (`shift`, `count_comap_equiv`);
* which tower is realised: which state space, which step `f` and which readout `ρ`. Different
  towers give different partitions; the choice is empirical, as is the least-burden clause of the
  bridge law, which this file does not address;
* that physical states are separated by their futures (otherwise the bridge applies to the
  future quotient, not to the states themselves).
-/

namespace ToE.BridgeFromReentry

open ToE.SixConditions ToE.ContinuumBarrier ToE.ScaleSpaces

/-- A re-entry tower: a generation step re-entering its output, and a finite-valued readout. -/
structure Tower (X M : Type) where
  f : X → X
  ρ : X → M
  fin : (Set.range ρ).Finite

variable {X M : Type}

namespace Tower

variable (T : Tower X M)

/-- The depth-t record: the readouts over t re-entries. -/
def readout : ℕ → X → List M
  | 0, x => [T.ρ x]
  | t + 1, x => readout t x ++ [T.ρ (T.f^[t + 1] x)]

theorem readout_succ (t : ℕ) (x : X) :
    T.readout (t + 1) x = T.readout t x ++ [T.ρ (T.f^[t + 1] x)] := rfl

/-- A at every scale: finitely many depth-t records. -/
theorem readout_finite (t : ℕ) : (Set.range (T.readout t)).Finite := by
  induction t with
  | zero =>
    apply (T.fin.image (fun a => [a])).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨T.ρ x, ⟨x, rfl⟩, rfl⟩
  | succ t ih =>
    apply (ih.image2 (fun l a => l ++ [a]) T.fin).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨T.readout t x, ⟨x, rfl⟩, T.ρ (T.f^[t + 1] x), ⟨_, rfl⟩, rfl⟩

/-- S as refinement: the depth-t record is the truncation of the depth-(t+1) record. -/
theorem readout_refine (t : ℕ) (x : X) : T.readout t x = (T.readout (t + 1) x).dropLast := by
  rw [readout_succ, List.dropLast_concat]

/-- Agreement at depth t is agreement of the first t+1 readouts. -/
theorem readout_eq_depth (t : ℕ) (x y : X) :
    T.readout t x = T.readout t y ↔ ∀ i ≤ t, T.ρ (T.f^[i] x) = T.ρ (T.f^[i] y) := by
  induction t with
  | zero =>
    simp only [readout, List.cons.injEq, and_true, nonpos_iff_eq_zero, forall_eq,
      Function.iterate_zero, id_eq]
  | succ t ih =>
    rw [readout_succ, readout_succ]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · exact (ih.1 h1) i (Nat.lt_succ_iff.1 hlt)
      · simpa using h2
    · intro h
      rw [ih.2 (fun i hi => h i (Nat.le_succ_of_le hi)), h (t + 1) le_rfl]

/-- Future indistinguishability: equal readouts after every number of re-entries. -/
def FutEq (x y : X) : Prop := ∀ n, T.ρ (T.f^[n] x) = T.ρ (T.f^[n] y)

/-- Agreement at every depth is exactly future indistinguishability. -/
theorem readout_eq_iff (x y : X) : (∀ t, T.readout t x = T.readout t y) ↔ T.FutEq x y :=
  ⟨fun h n => (T.readout_eq_depth n x y).1 (h n) n le_rfl,
   fun h t => (T.readout_eq_depth t x y).2 (fun i _ => h i)⟩

def futureSetoid : Setoid X where
  r := T.FutEq
  iseqv := ⟨fun _ _ => rfl, fun h n => (h n).symm, fun h k n => (h n).trans (k n)⟩

/-- The future quotient: states up to future indistinguishability. -/
abbrev Fut := Quotient T.futureSetoid

/-- The tower as scale data on the future quotient. -/
def scaleData : ScaleData T.Fut (List M) where
  m t := Quotient.lift (T.readout t) (fun x y h => (T.readout_eq_iff x y).2 h t)
  fin t := (T.readout_finite t).subset (by
    rintro _ ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨x, rfl⟩)
  r _ l := l.dropLast
  refine t q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact T.readout_refine t x
  sep q q' h := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q'
    exact Quotient.sound ((T.readout_eq_iff x y).1 h)

/-- The tower as scale data on X itself, when futures separate states. -/
def scaleDataOfSeparating (h : ∀ x y, T.FutEq x y → x = y) : ScaleData X (List M) where
  m := T.readout
  fin := T.readout_finite
  r _ l := l.dropLast
  refine := T.readout_refine
  sep x y hxy := h x y ((T.readout_eq_iff x y).1 hxy)

/-- The structural clauses of the scale bridge, derived: A, C, F at every scale, each scale
refined by the next, and R in the limit. -/
theorem reentry_bridge :
    (∀ t, AAt T.scaleData.toSystem t) ∧ (∀ t, CAt T.scaleData.toSystem t) ∧
    (∀ t, FAt T.scaleData.toSystem t) ∧
    (∀ t q, T.scaleData.m t q = (T.scaleData.m (t + 1) q).dropLast) ∧
    HistorySeparates T.scaleData.toSystem :=
  ⟨toSystem_A _, toSystem_C _, toSystem_F _, T.scaleData.refine, toSystem_history _⟩

/-- The limit separation identifies exactly the future-indistinguishable states. -/
theorem mk_eq_iff (x y : X) :
    (⟦x⟧ : T.Fut) = ⟦y⟧ ↔ ∀ t, T.readout t x = T.readout t y := by
  rw [T.readout_eq_iff]
  exact Quotient.eq (r := T.futureSetoid)

/-- The raw registration of X by its depth records. -/
abbrev rawSystem : System where
  Ω := X
  Λ := List M
  reg x l t := l = T.readout t x

/-- On X itself, R in the limit holds iff futures separate states. -/
theorem history_iff_futures :
    HistorySeparates T.rawSystem ↔ ∀ x y, T.FutEq x y → x = y := by
  constructor
  · intro h x y hf
    apply h
    intro t l
    have := (T.readout_eq_iff x y).2 hf t
    show l = T.readout t x ↔ l = T.readout t y
    rw [this]
  · intro h x y hr
    apply h
    rw [← T.readout_eq_iff]
    intro t
    exact ((hr t (T.readout t x)).1 rfl).symm ▸ rfl

/-- O at scale t: some two states have different depth-t records. -/
def OAt (t : ℕ) : Prop := ∃ x y : X, T.readout t x ≠ T.readout t y

theorem OAt_iff (t : ℕ) :
    T.OAt t ↔ ∃ x y : X, ∃ i ≤ t, T.ρ (T.f^[i] x) ≠ T.ρ (T.f^[i] y) := by
  unfold OAt
  simp only [ne_eq, T.readout_eq_depth, not_forall, exists_prop]

theorem OAt_mono {t u : ℕ} (htu : t ≤ u) (h : T.OAt t) : T.OAt u := by
  obtain ⟨x, y, i, hi, hne⟩ := (T.OAt_iff t).1 h
  exact (T.OAt_iff u).2 ⟨x, y, i, hi.trans htu, hne⟩

/-- The quotient registers a distinction iff O holds at some scale. -/
theorem condO_iff : CondO T.scaleData.toSystem ↔ ∃ t, T.OAt t := by
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    by_contra hno
    push Not at hno
    apply hab
    rw [T.mk_eq_iff]
    intro t
    by_contra hne
    exact hno t ⟨x, y, hne⟩
  · rintro ⟨t, x, y, hne⟩
    refine ⟨⟦x⟧, ⟦y⟧, fun h => hne ?_⟩
    exact (T.mk_eq_iff x y).1 h t

end Tower

/-! ## B1: relative measurement -/

variable {Λ Λ' : Type}

/-- The number of scale-(t+k) cells inside the scale-t cell `c`. -/
noncomputable def count (D : ScaleData X Λ) (t k : ℕ) (c : Λ) : ℕ :=
  ((D.m (t + k)) '' {x | D.m t x = c}).ncard

/-- The comparison of two scale-t cells by their counts of finer cells. -/
noncomputable def ratio (D : ScaleData X Λ) (t k : ℕ) (c c' : Λ) : ℚ :=
  (count D t k c : ℚ) / count D t k c'

/-- Counts are invariant under a relabelling of marks injective at each scale. -/
theorem count_relabel (D : ScaleData X Λ) (D' : ScaleData X Λ') (φ : ℕ → Λ → Λ')
    (hφ : ∀ t, Set.InjOn (φ t) (Set.range (D.m t))) (hD : ∀ t x, D'.m t x = φ t (D.m t x))
    (t k : ℕ) (x0 : X) : count D' t k (D'.m t x0) = count D t k (D.m t x0) := by
  unfold count
  have hS : {x | D'.m t x = D'.m t x0} = {x | D.m t x = D.m t x0} := by
    ext x
    simp only [Set.mem_ofPred_eq, hD]
    exact ⟨fun h => hφ t ⟨x, rfl⟩ ⟨x0, rfl⟩ h, fun h => by rw [h]⟩
  rw [hS]
  have hI : D'.m (t + k) '' {x | D.m t x = D.m t x0} =
      φ (t + k) '' (D.m (t + k) '' {x | D.m t x = D.m t x0}) := by
    rw [Set.image_image]
    exact Set.image_congr (fun x _ => hD (t + k) x)
  rw [hI]
  exact Set.InjOn.ncard_image ((hφ (t + k)).mono (Set.image_subset_range _ _))

theorem ratio_relabel (D : ScaleData X Λ) (D' : ScaleData X Λ') (φ : ℕ → Λ → Λ')
    (hφ : ∀ t, Set.InjOn (φ t) (Set.range (D.m t))) (hD : ∀ t x, D'.m t x = φ t (D.m t x))
    (t k : ℕ) (x0 x1 : X) :
    ratio D' t k (D'.m t x0) (D'.m t x1) = ratio D t k (D.m t x0) (D.m t x1) := by
  unfold ratio
  rw [count_relabel D D' φ hφ hD, count_relabel D D' φ hφ hD]

/-- B3: a scale registration is fixed by its partitions up to a relabelling that is injective on
each scale and commutes with refinement. -/
theorem relabel_of_same_kernels [Nonempty Λ'] (D : ScaleData X Λ) (D' : ScaleData X Λ')
    (h : ∀ t x y, D.m t x = D.m t y ↔ D'.m t x = D'.m t y) :
    ∃ φ : ℕ → Λ → Λ', (∀ t x, D'.m t x = φ t (D.m t x)) ∧
      (∀ t, Set.InjOn (φ t) (Set.range (D.m t))) ∧
      (∀ t x, φ t (D.r t (D.m (t + 1) x)) = D'.r t (φ (t + 1) (D.m (t + 1) x))) := by
  classical
  let φ : ℕ → Λ → Λ' := fun t =>
    Function.extend (D.m t) (D'.m t) (fun _ => Classical.choice inferInstance)
  have hφ : ∀ t x, φ t (D.m t x) = D'.m t x := fun t x =>
    Function.FactorsThrough.extend_apply (fun a b hab => (h t a b).1 hab) _ x
  refine ⟨φ, fun t x => (hφ t x).symm, ?_, ?_⟩
  · rintro t _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rw [hφ, hφ] at hxy
    exact (h t x y).2 hxy
  · intro t x
    rw [← D.refine, hφ, hφ, D'.refine]

/-- Counts depend only on which states each scale identifies. -/
theorem count_of_same_kernels (D : ScaleData X Λ) (D' : ScaleData X Λ')
    (h : ∀ t x y, D.m t x = D.m t y ↔ D'.m t x = D'.m t y) (t k : ℕ) (x0 : X) :
    count D' t k (D'.m t x0) = count D t k (D.m t x0) := by
  have : Nonempty Λ' := ⟨D'.m 0 x0⟩
  obtain ⟨φ, hD, hφ, -⟩ := relabel_of_same_kernels D D' h
  exact count_relabel D D' φ hφ hD t k x0

/-- Counts are invariant under transport along a bijection of the carrier. -/
theorem count_comap_equiv {Y : Type} (e : Y ≃ X) (D : ScaleData X Λ) (t k : ℕ) (c : Λ) :
    count (comap e e.injective D) t k c = count D t k c := by
  unfold count
  show ((D.m (t + k) ∘ e) '' (e ⁻¹' {x | D.m t x = c})).ncard = _
  rw [Set.image_comp, Set.image_preimage_eq _ e.surjective]

/-- Shifting every mark by one: another scale registration of the same carrier. -/
def shift (D : ScaleData X ℕ) : ScaleData X ℕ where
  m t x := D.m t x + 1
  fin t := ((D.fin t).image (· + 1)).subset (by
    rintro _ ⟨x, rfl⟩
    exact ⟨D.m t x, ⟨x, rfl⟩, rfl⟩)
  r t n := D.r t (n - 1) + 1
  refine t x := by
    show D.m t x + 1 = D.r t (D.m (t + 1) x + 1 - 1) + 1
    rw [Nat.add_sub_cancel, ← D.refine]
  sep x y h := D.sep x y (fun t => Nat.succ_injective (h t))

/-- The absolute mark is not fixed: the shift differs from the original ... -/
theorem shift_ne [Nonempty X] (D : ScaleData X ℕ) : (shift D).m ≠ D.m := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have := congrFun (congrFun h 0) x
  exact Nat.succ_ne_self _ this

/-- ... yet every count of finer cells inside coarser ones is unchanged. -/
theorem count_shift (D : ScaleData X ℕ) (t k : ℕ) (x0 : X) :
    count (shift D) t k ((shift D).m t x0) = count D t k (D.m t x0) :=
  count_relabel D (shift D) (fun _ n => n + 1)
    (fun _ => Nat.succ_injective.injOn) (fun _ _ => rfl) t k x0

/-! ## B3: which clauses are forced -/

/-- (a) R fails at every finite scale on an infinite carrier. -/
theorem not_R_at_scale (D : ScaleData X Λ) [Infinite X] (t : ℕ) : ¬ RAt D.toSystem t :=
  toSystem_not_R D t

/-- (b) Literal S fails at any scale where refinement is strict. -/
theorem not_S_of_strict (D : ScaleData X Λ) (t : ℕ)
    (h : ∃ x y, D.m t x = D.m t y ∧ D.m (t + 1) x ≠ D.m (t + 1) y) : ¬ SAt D.toSystem t := by
  rintro hS
  obtain ⟨x, y, hxy, hne⟩ := h
  have hx : D.m t x = D.m (t + 1) x := hS x (D.m t x) rfl
  have hy : D.m t y = D.m (t + 1) y := hS y (D.m t y) rfl
  exact hne (by rw [← hx, ← hy, hxy])

theorem coarse_of_fine (D : ScaleData X Λ) (t k : ℕ) (x y : X)
    (h : D.m (t + k) x = D.m (t + k) y) : D.m t x = D.m t y := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih
    rw [D.refine (t + k) x, D.refine (t + k) y]
    exact congrArg _ h

/-- On an infinite carrier, refinement is strict at infinitely many scales. -/
theorem strict_infinitely_often (D : ScaleData X Λ) [Infinite X] (N : ℕ) :
    ∃ t, N ≤ t ∧ ∃ x y, D.m t x = D.m t y ∧ D.m (t + 1) x ≠ D.m (t + 1) y := by
  by_contra hno
  push Not at hno
  have up : ∀ k x y, D.m N x = D.m N y → D.m (N + k) x = D.m (N + k) y := by
    intro k x y h
    induction k with
    | zero => exact h
    | succ k ih => exact hno (N + k) (Nat.le_add_right N k) x y ih
  have inj : Function.Injective (D.m N) := by
    intro x y h
    apply D.sep
    intro t
    rcases le_total t N with htN | hNt
    · apply coarse_of_fine D t (N - t)
      rw [Nat.add_sub_cancel' htN]
      exact h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNt
      exact up k x y h
  have hfin : (Set.univ : Set X).Finite :=
    Set.Finite.of_finite_image (by rw [Set.image_univ]; exact D.fin N) inj.injOn
  exact Set.infinite_univ hfin

/-- (c) Without limit separation, refinement does not reconstruct points. -/
theorem drop_sep_countermodel :
    ∃ m : ℕ → ℝ → ℕ, (∀ t, (Set.range (m t)).Finite) ∧
      (∃ r : ℕ → ℕ → ℕ, ∀ t x, m t x = r t (m (t + 1) x)) ∧
      ∃ x y : ℝ, x ≠ y ∧ ∀ t, m t x = m t y :=
  ⟨fun _ _ => 0, fun _ => (Set.finite_singleton 0).subset (by rintro _ ⟨_, rfl⟩; rfl),
    ⟨fun _ _ => 0, fun _ _ => rfl⟩, 0, 1, zero_ne_one, fun _ => rfl⟩

/-- (c) Without refinement, finite marks can separate points while the coarse scale is not
determined by the fine one. -/
theorem drop_refine_countermodel :
    ∃ m : ℕ → ℕ → ℕ, (∀ t, (Set.range (m t)).Finite) ∧
      (∀ x y, (∀ t, m t x = m t y) → x = y) ∧
      ¬ ∃ r : ℕ → ℕ → ℕ, ∀ t x, m t x = r t (m (t + 1) x) := by
  refine ⟨fun t x => if x = t then 1 else 0, fun t => ?_, fun x y h => ?_, ?_⟩
  · apply (Set.finite_le_nat 1).subset
    rintro _ ⟨x, rfl⟩
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> omega
  · have := h x
    simp only [ite_true] at this
    by_contra hne
    simp only [Ne.symm hne, ite_false] at this
    exact one_ne_zero this
  · rintro ⟨r, hr⟩
    have h0 := hr 0 0
    have h2 := hr 0 2
    simp at h0 h2
    rw [← h2] at h0
    exact one_ne_zero h0

end ToE.BridgeFromReentry
