import Mathlib
import FutureQuotient
import BridgeFromReentry
import NullAndO
import NativeLaws

/-!
# Time as accumulated distinctions; existence versus structure

Two owner questions.

(A) Could time be the accumulation of irreversible distinctions rather than generation itself?
(B) Is the registered single point unstable under generation, or can it persist?

## Setting

A run is a re-entry tower `T` (`BridgeFromReentry.Tower`: a step `f`, a readout `ρ` with finitely
many values) and a start state `x₀`. `run T x₀ n` is the readout of the n-th state, and
`rec T x₀ t n` is the depth-t record of the n-th state (its first t+1 readouts). The first-run
recipient (`FutureQuotient.Recipient Nat.succ (run T x₀)`) is either ℕ or finite with `m + p`
classes (`FutureQuotient.recipient_classification`).

## (A) Distinctions, the arrow, equilibrium, internal time

Distinction count `D T x₀ t`: the number of different depth-t records among the states of the
orbit (the classes of "agree on the first t+1 readouts").
* `D_mono`: distinctions once made are never unmade: D is non-decreasing (the arrow).
* `D_pos`: D is at least 1.
* `D_eventuallyConst_iff`, `D_bounded_iff`: D is eventually constant iff it is bounded iff the
  run's readout is eventually periodic (finite recipient).
* `D_limit`: in that case the eventual value is the number `m + p` of recipient classes.
* `D_unbounded_iff`: D grows without bound iff the future profile separates times (recipient ℕ).

Internal time `itime ρ n`: the number of distinct future classes among the first n+1 states of a
run with readout sequence `ρ` (distinguishable states visited in n generative steps).
* `itime_le`, `itime_mono`, `itime_pos`: at most n+1, non-decreasing, at least 1.
* `itime_succ_of_old` (gauge steps): a step that lands in an already visited future class adds no
  internal time; `itime_succ_of_new`: a step into a new class adds exactly one.
* `itime_eq_succ_iff`: internal time equals the number of steps plus one at every n iff the
  recipient is ℕ (no state is ever revisited up to future equivalence).
* `itime_le_card`, `itime_eventually`: in the periodic case internal time is bounded by `m + p`
  and equals it once n + 1 ≥ m + p. `itime_bounded_iff`: internal time is bounded iff the
  readout is eventually periodic. So arbitrarily many generative steps can carry only finitely
  much distinguishable history: generation and time come apart exactly in the periodic case.
* `run_futureEquiv_iff`: the classes counted are the future classes of the states themselves.

Entropy (internal): `entropy T x₀ t = log₂ (D T x₀ t)`.
* `entropy_mono`; `entropy_eventuallyConst_iff`: equilibrium (eventual periodicity) iff the
  entropy is eventually constant.

Agreement with the persistence arrow (`NativeLaws.arrow_unique`).
* `distSys`: the registration system whose possibilities are pairs of orbit times, marked at
  depth t when their depth-t records differ. `distSys_S`: it satisfies persistence S at every
  depth.
* `gain_of_D_lt`: every increase of D is a gain of some pair's mark.
* `distinction_arrow`: on any window containing an increase of D, the forward depth order
  satisfies S and the reversed one does not: distinctions accumulate in the direction that
  persistence points.
* `arrow_infinitely_often`: in the ℕ (non-periodic) case D increases at arbitrarily late depths.

## (B) The point

* `point_step_id`: every generation step of the point model's state space is the identity.
* `recipient_subsingleton`, `point_one_class`: the point has exactly one future class under every
  step and every readout.
* `point_itime`, `point_D`: internal time is 1 for all n, and the distinction count is 1 at every
  depth: no history ever accumulates. The point is stable under every generation acting on its
  own state space.
* `two_classes_iff`: two future classes exist iff two states have readouts that differ at some
  time (O on the quotient). `two_classes_need`: this needs two different states and two
  different readout values.
* `two_classes_need_new_state`: if a system's states all come (up to future equivalence) from a
  one-state system through any map, it has one class. To get two classes some state must be
  added that is not future-equivalent to anything generated from the point: the counterpart of
  `NullAndO.seed`.
* `tower_condO_iff_fut`, `subsingleton_not_condO`: the tower quotient satisfies O iff it has two
  classes, and fails O on a one-state carrier; `point_hist`: the point has ¬O and one history
  class (`NullAndO.condO_iff_hist_nontrivial` at replay 0).
* `seeded_static`: a seeded system (Option Unit, identity step, readout "is registered") has two
  classes, yet each of its runs has internal time 1. Having structure is not developing it.

## Verdicts

(A) Internally, yes. Taking time to be the number of distinguishable states visited (or of
distinct records) gives an arrow (monotone), equilibrium = periodic recipient = eventually
constant count, and separates time from generation: a periodic run performs unboundedly many
generative steps with bounded internal time. The identification of `entropy` with thermodynamic
entropy, and of `itime` with relativistic proper time, is not claimed and stays open: they need
independent bridges (coarse-graining and a metric respectively).

(B) The point is stable: under every step on its own state space it has one class, internal
time 1 and distinction count 1 forever. Structure cannot develop from it by internal dynamics; it
needs a step that adds a distinguishable state (non-conservative, like `seed`), and even then a
second premise (a non-trivial step) is needed for history to accumulate. So "why something
exists" and "why it develops structure" are separate premises in this formalism; nothing here
derives the second from the first.
-/

namespace ToE.DistinctionTime

open Function ToE.FutureQuotient ToE.BridgeFromReentry ToE.SixConditions

/-! ## 1. Records along a run -/

section Run

variable {X M : Type} (T : Tower X M) (x₀ : X)

/-- The readout of the n-th state of the run. -/
def run (n : ℕ) : M := T.ρ (T.f^[n] x₀)

/-- The depth-t record of the n-th state. -/
def rec (t n : ℕ) : List M := T.readout t (T.f^[n] x₀)

theorem rec_eq_iff (t a b : ℕ) :
    rec T x₀ t a = rec T x₀ t b ↔ ∀ i ≤ t, run T x₀ (a + i) = run T x₀ (b + i) := by
  unfold rec run
  rw [T.readout_eq_depth]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm i a, Nat.add_comm i b]

theorem rec_finite (t : ℕ) : (Set.range (rec T x₀ t)).Finite :=
  (T.readout_finite t).subset (by rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩)

/-- Future equivalence of times along the run is agreement of records at every depth. -/
theorem futureEquiv_run_iff (a b : ℕ) :
    futureEquiv Nat.succ (run T x₀) a b ↔ ∀ t, rec T x₀ t a = rec T x₀ t b := by
  rw [futureEquiv_nat_iff]
  simp only [rec_eq_iff]
  exact ⟨fun h _ i _ => h i, fun h n => h n n le_rfl⟩

/-- The classes along the run are the future classes of the states themselves. -/
theorem run_futureEquiv_iff {Y O : Type*} (f : Y → Y) (r : Y → O) (y₀ : Y) (a b : ℕ) :
    futureEquiv Nat.succ (fun n => r (f^[n] y₀)) a b ↔
      futureEquiv f r (f^[a] y₀) (f^[b] y₀) := by
  rw [futureEquiv_nat_iff]
  refine forall_congr' fun n => ?_
  rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm n a, Nat.add_comm n b]

/-! ## 2. The distinction count -/

/-- The number of distinct depth-t records among the states of the orbit. -/
noncomputable def D (t : ℕ) : ℕ := (Set.range (rec T x₀ t)).ncard

theorem range_rec_eq_image (t : ℕ) :
    Set.range (rec T x₀ t) = List.dropLast '' Set.range (rec T x₀ (t + 1)) := by
  ext l
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨rec T x₀ (t + 1) n, ⟨n, rfl⟩, (T.readout_refine t _).symm⟩
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, T.readout_refine t _⟩

theorem D_le_succ (t : ℕ) : D T x₀ t ≤ D T x₀ (t + 1) := by
  unfold D
  rw [range_rec_eq_image]
  exact Set.ncard_image_le (rec_finite T x₀ (t + 1))

/-- **The arrow.** Distinctions once made are never unmade. -/
theorem D_mono : Monotone (D T x₀) := monotone_nat_of_le_succ (D_le_succ T x₀)

theorem D_pos (t : ℕ) : 0 < D T x₀ t :=
  (Set.ncard_pos (rec_finite T x₀ t)).2 ⟨_, 0, rfl⟩

/-- Pairwise future-inequivalent times are separated by their records from some depth on. -/
theorem eventually_injOn (s : Finset ℕ)
    (hs : ∀ a ∈ s, ∀ b ∈ s, futureEquiv Nat.succ (run T x₀) a b → a = b) :
    ∃ N, ∀ t, N ≤ t → Set.InjOn (rec T x₀ t) s := by
  classical
  have hj : ∀ q : ℕ × ℕ, ∃ j : ℕ, q.1 ∈ s → q.2 ∈ s → q.1 ≠ q.2 →
      run T x₀ (q.1 + j) ≠ run T x₀ (q.2 + j) := by
    rintro ⟨a, b⟩
    by_cases h : a ∈ s ∧ b ∈ s ∧ a ≠ b
    · obtain ⟨ha, hb, hab⟩ := h
      have hne : ¬ futureEquiv Nat.succ (run T x₀) a b := fun he => hab (hs a ha b hb he)
      rw [futureEquiv_nat_iff] at hne
      simp only [not_forall] at hne
      obtain ⟨j, hj⟩ := hne
      exact ⟨j, fun _ _ _ => hj⟩
    · exact ⟨0, fun ha hb hab => (h ⟨ha, hb, hab⟩).elim⟩
  choose j hj using hj
  refine ⟨(s ×ˢ s).sup j, fun t ht a ha b hb hab => ?_⟩
  by_contra hne
  have hmem : (a, b) ∈ s ×ˢ s := Finset.mem_product.2 ⟨ha, hb⟩
  have hle : j (a, b) ≤ t := le_trans (Finset.le_sup (f := j) hmem) ht
  exact hj (a, b) ha hb hne ((rec_eq_iff T x₀ t a b).1 hab _ hle)

theorem card_le_D (s : Finset ℕ) (t : ℕ) (h : Set.InjOn (rec T x₀ t) s) :
    s.card ≤ D T x₀ t := by
  unfold D
  rw [← Set.ncard_coe_finset, ← h.ncard_image]
  exact Set.ncard_le_ncard (by rintro _ ⟨n, -, rfl⟩; exact ⟨n, rfl⟩) (rec_finite T x₀ t)

/-- In the ℕ case, D exceeds every bound. -/
theorem D_unbounded (h : Separates (run T x₀)) (N : ℕ) : ∃ t, N ≤ D T x₀ t := by
  obtain ⟨t0, ht0⟩ := eventually_injOn T x₀ (Finset.range N) (fun a _ b _ hab => h a b hab)
  exact ⟨t0, by simpa using card_le_D T x₀ _ t0 (ht0 t0 le_rfl)⟩

section Tail

variable {m p : ℕ} (hp : 0 < p)
  (hiff : ∀ a b, futureEquiv Nat.succ (run T x₀) a b ↔ tailRel m p a b)
include hp hiff

theorem D_le_of_tail (t : ℕ) : D T x₀ t ≤ m + p := by
  unfold D
  have hsub : Set.range (rec T x₀ t) ⊆ rec T x₀ t '' (Finset.range (m + p) : Set ℕ) := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨k, hk, hnk⟩ := tailRel_rep (m := m) hp n
    exact ⟨k, by simpa using hk, (((futureEquiv_run_iff T x₀ n k).1 ((hiff n k).2 hnk)) t).symm⟩
  calc _ ≤ (rec T x₀ t '' (Finset.range (m + p) : Set ℕ)).ncard :=
        Set.ncard_le_ncard hsub ((Finset.finite_toSet _).image _)
    _ ≤ (Finset.range (m + p) : Set ℕ).ncard := Set.ncard_image_le (Finset.finite_toSet _)
    _ = m + p := by rw [Set.ncard_coe_finset, Finset.card_range]

theorem D_eventually_eq_of_tail : ∃ N, ∀ t, N ≤ t → D T x₀ t = m + p := by
  obtain ⟨N, hN⟩ := eventually_injOn T x₀ (Finset.range (m + p)) (fun a ha b hb hab =>
    tailRel_rep_unique (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) ((hiff a b).1 hab))
  exact ⟨N, fun t ht => le_antisymm (D_le_of_tail T x₀ hp hiff t)
    (by simpa using card_le_D T x₀ _ t (hN t ht))⟩

end Tail

/-- Eventually constant sequences. -/
def EventuallyConst (g : ℕ → ℕ) : Prop := ∃ N, ∀ t, N ≤ t → g t = g N

/-- D is bounded iff the readout of the run is eventually periodic. -/
theorem D_bounded_iff : (∃ B, ∀ t, D T x₀ t ≤ B) ↔ EventuallyPeriodic (run T x₀) := by
  constructor
  · rintro ⟨B, hB⟩
    by_contra hnp
    obtain ⟨t, ht⟩ := D_unbounded T x₀ ((separates_iff_not_eventuallyPeriodic _).2 hnp) (B + 1)
    have := hB t
    omega
  · intro hper
    rcases recipient_dichotomy (run T x₀) with h | ⟨m, p, hp, hiff⟩
    · exact ((separates_iff_not_eventuallyPeriodic _).1 h hper).elim
    · exact ⟨m + p, D_le_of_tail T x₀ hp hiff⟩

/-- **Equilibrium.** D is eventually constant iff the run is eventually periodic (finite
recipient). -/
theorem D_eventuallyConst_iff : EventuallyConst (D T x₀) ↔ EventuallyPeriodic (run T x₀) := by
  rw [← D_bounded_iff]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨D T x₀ N, fun t => ?_⟩
    rcases le_total N t with h | h
    · exact (hN t h).le
    · exact D_mono T x₀ h
  · intro hb
    rcases recipient_dichotomy (run T x₀) with h | ⟨m, p, hp, hiff⟩
    · exact ((separates_iff_not_eventuallyPeriodic _).1 h ((D_bounded_iff T x₀).1 hb)).elim
    · obtain ⟨N, hN⟩ := D_eventually_eq_of_tail T x₀ hp hiff
      exact ⟨N, fun t ht => (hN t ht).trans (hN N le_rfl).symm⟩

/-- **Unbounded history.** D grows without bound iff the recipient is ℕ. -/
theorem D_unbounded_iff : (∀ N, ∃ t, N ≤ D T x₀ t) ↔ Separates (run T x₀) := by
  constructor
  · intro h
    rw [separates_iff_not_eventuallyPeriodic, ← D_bounded_iff]
    rintro ⟨B, hB⟩
    obtain ⟨t, ht⟩ := h (B + 1)
    have := hB t
    omega
  · exact D_unbounded T x₀

/-- **The limit.** In the periodic case the recipient has `m + p` classes and D is eventually
`m + p`. -/
theorem D_limit (h : EventuallyPeriodic (run T x₀)) :
    ∃ m p, 0 < p ∧ Nonempty (Recipient Nat.succ (run T x₀) ≃ Fin (m + p)) ∧
      ∃ N, ∀ t, N ≤ t → D T x₀ t = m + p := by
  rcases recipient_dichotomy (run T x₀) with hs | ⟨m, p, hp, hiff⟩
  · exact ((separates_iff_not_eventuallyPeriodic _).1 hs h).elim
  · exact ⟨m, p, hp, ⟨(Quotient.congr (Equiv.refl ℕ) (fun a b => hiff a b)).trans
      (tailQuotientEquiv m p hp)⟩, D_eventually_eq_of_tail T x₀ hp hiff⟩

/-! ## 3. Entropy as retained distinctions (internal only) -/

/-- Internal entropy: log₂ of the number of retained distinctions. Its identification with
thermodynamic entropy is not claimed. -/
noncomputable def entropy (t : ℕ) : ℝ := Real.logb 2 (D T x₀ t)

theorem entropy_mono : Monotone (entropy T x₀) := fun a b h =>
  Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast D_pos T x₀ a)
    (by exact_mod_cast D_mono T x₀ h)

theorem entropy_eq_iff (a b : ℕ) : entropy T x₀ a = entropy T x₀ b ↔ D T x₀ a = D T x₀ b := by
  constructor
  · intro h
    have := Real.logb_injOn_pos (b := 2) (by norm_num)
      (Set.mem_Ioi.2 (by exact_mod_cast D_pos T x₀ a))
      (Set.mem_Ioi.2 (by exact_mod_cast D_pos T x₀ b)) h
    exact_mod_cast this
  · intro h
    unfold entropy
    rw [h]

/-- **Equilibrium is constant entropy.** -/
theorem entropy_eventuallyConst_iff :
    (∃ N, ∀ t, N ≤ t → entropy T x₀ t = entropy T x₀ N) ↔ EventuallyPeriodic (run T x₀) := by
  rw [← D_eventuallyConst_iff]
  simp only [EventuallyConst, entropy_eq_iff]

/-! ## 4. Agreement with the persistence arrow -/

/-- Pairs of orbit times, marked at depth t when their depth-t records differ. -/
def distSys : System where
  Ω := ℕ × ℕ
  Λ := Unit
  reg q _ t := rec T x₀ t q.1 ≠ rec T x₀ t q.2

/-- The distinction record satisfies persistence at every depth. -/
theorem distSys_S : Always (SAt (distSys T x₀)) := by
  intro t q _ h e
  apply h
  show T.readout t (T.f^[q.1] x₀) = T.readout t (T.f^[q.2] x₀)
  rw [T.readout_refine t, T.readout_refine t (T.f^[q.2] x₀)]
  exact congrArg List.dropLast e

/-- Every increase of D is the gain of a mark by some pair. -/
theorem gain_of_D_lt (t : ℕ) (h : D T x₀ t < D T x₀ (t + 1)) :
    ∃ q : ℕ × ℕ, ¬ (distSys T x₀).reg q () t ∧ (distSys T x₀).reg q () (t + 1) := by
  by_contra hn
  have hinj : Set.InjOn List.dropLast (Set.range (rec T x₀ (t + 1))) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    have e : rec T x₀ t a = rec T x₀ t b := by
      show T.readout t (T.f^[a] x₀) = T.readout t (T.f^[b] x₀)
      rw [T.readout_refine t (T.f^[a] x₀), T.readout_refine t (T.f^[b] x₀)]
      exact hab
    by_contra hne
    exact hn ⟨(a, b), fun h' => h' e, hne⟩
  have heq : D T x₀ t = D T x₀ (t + 1) := by
    unfold D
    rw [range_rec_eq_image, hinj.ncard_image]
  omega

/-- **The arrows agree.** On any window containing an increase of D, the forward depth order of
the distinction record satisfies persistence and the reversed order does not. -/
theorem distinction_arrow (t0 W : ℕ) (hW : t0 + 1 ≤ W) (h : D T x₀ t0 < D T x₀ (t0 + 1)) :
    (∀ t, t < W → SAt (distSys T x₀) t) ∧
      ¬ ∀ t, t < W → SAt (ToE.NativeLaws.rev (distSys T x₀) W) t := by
  obtain ⟨q, hq⟩ := gain_of_D_lt T x₀ t0 h
  exact ToE.NativeLaws.arrow_unique (distSys T x₀) (distSys_S T x₀) W t0 hW q () hq

/-- In the ℕ case the count increases at arbitrarily late depths: the arrow never stops. -/
theorem arrow_infinitely_often (h : Separates (run T x₀)) (N : ℕ) :
    ∃ t, N ≤ t ∧ D T x₀ t < D T x₀ (t + 1) := by
  by_contra hn
  simp only [not_exists, not_and, not_lt] at hn
  have hc : ∀ k, D T x₀ (N + k) = D T x₀ N := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 := hn (N + k) (by omega)
      have h2 := D_le_succ T x₀ (N + k)
      rw [← Nat.add_assoc]
      omega
  obtain ⟨t, ht⟩ := D_unbounded T x₀ h (D T x₀ N + 1)
  rcases le_total N t with hNt | htN
  · have := hc (t - N)
    rw [Nat.add_sub_cancel' hNt] at this
    omega
  · have := D_mono T x₀ htN
    omega

end Run

/-! ## 5. Internal time -/

section Internal

variable {O : Type*} (ρ : ℕ → O)

/-- Internal time of n generative steps: the number of distinct future classes among the first
n+1 states of the run. -/
noncomputable def itime (n : ℕ) : ℕ :=
  (Recipient.mk Nat.succ ρ '' (Finset.range (n + 1) : Set ℕ)).ncard

theorem itime_le (n : ℕ) : itime ρ n ≤ n + 1 := by
  unfold itime
  calc _ ≤ (Finset.range (n + 1) : Set ℕ).ncard := Set.ncard_image_le (Finset.finite_toSet _)
    _ = n + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]

theorem itime_pos (n : ℕ) : 0 < itime ρ n :=
  (Set.ncard_pos ((Finset.finite_toSet _).image _)).2
    ⟨_, 0, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), rfl⟩

theorem image_range_succ (n : ℕ) :
    Recipient.mk Nat.succ ρ '' (Finset.range (n + 1 + 1) : Set ℕ) =
      insert (Recipient.mk Nat.succ ρ (n + 1))
        (Recipient.mk Nat.succ ρ '' (Finset.range (n + 1) : Set ℕ)) := by
  rw [Finset.range_add_one (n := n + 1), Finset.coe_insert, Set.image_insert_eq]

/-- **Gauge steps add no time.** A step landing in an already visited future class leaves the
internal time unchanged. -/
theorem itime_succ_of_old (n : ℕ) (h : ∃ k ≤ n, futureEquiv Nat.succ ρ (n + 1) k) :
    itime ρ (n + 1) = itime ρ n := by
  obtain ⟨k, hk, he⟩ := h
  unfold itime
  rw [image_range_succ]
  exact Set.ncard_insert_of_mem ⟨k, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)),
    ((Recipient.mk_eq_iff _ _ _ _).2 he).symm⟩

/-- A step into a new future class adds exactly one unit of internal time. -/
theorem itime_succ_of_new (n : ℕ) (h : ∀ k ≤ n, ¬ futureEquiv Nat.succ ρ (n + 1) k) :
    itime ρ (n + 1) = itime ρ n + 1 := by
  unfold itime
  rw [image_range_succ]
  refine Set.ncard_insert_of_notMem ?_ ((Finset.finite_toSet _).image _)
  rintro ⟨k, hk, he⟩
  exact h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hk)))
    ((Recipient.mk_eq_iff _ _ _ _).1 he.symm)

theorem itime_mono : Monotone (itime ρ) := by
  refine monotone_nat_of_le_succ fun n => ?_
  by_cases h : ∃ k ≤ n, futureEquiv Nat.succ ρ (n + 1) k
  · rw [itime_succ_of_old ρ n h]
  · rw [itime_succ_of_new ρ n (fun k hk he => h ⟨k, hk, he⟩)]
    omega

/-- Internal time equals steps plus one at every n iff the recipient is ℕ (no state is ever
revisited up to future equivalence). -/
theorem itime_eq_succ_iff : (∀ n, itime ρ n = n + 1) ↔ Separates ρ := by
  constructor
  · intro h a b hab
    have hinj : Set.InjOn (Recipient.mk Nat.succ ρ) (Finset.range (a + b + 1) : Set ℕ) :=
      Set.injOn_of_ncard_image_eq (by rw [Set.ncard_coe_finset, Finset.card_range]; exact h (a + b))
        (Finset.finite_toSet _)
    exact hinj (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
      (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) ((Recipient.mk_eq_iff _ _ _ _).2 hab)
  · intro h n
    unfold itime
    rw [Set.ncard_image_of_injective _
      (fun a b hab => h a b ((Recipient.mk_eq_iff _ _ _ _).1 hab)),
      Set.ncard_coe_finset, Finset.card_range]

/-- In the periodic case internal time is bounded by the number of recipient classes. -/
theorem itime_le_card {m p : ℕ} (e : Recipient Nat.succ ρ ≃ Fin (m + p)) (n : ℕ) :
    itime ρ n ≤ m + p := by
  have : Finite (Recipient Nat.succ ρ) := Finite.of_equiv _ e.symm
  unfold itime
  calc _ ≤ (Set.univ : Set (Recipient Nat.succ ρ)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = m + p := by rw [Set.ncard_univ, Nat.card_congr e, Nat.card_fin]

/-- ... and reaches it once n + 1 ≥ m + p: from then on generation adds no internal time. -/
theorem itime_eventually {m p : ℕ} (hp : 0 < p)
    (hiff : ∀ a b, futureEquiv Nat.succ ρ a b ↔ tailRel m p a b) (n : ℕ) (hn : m + p ≤ n + 1) :
    itime ρ n = m + p := by
  have e : Recipient Nat.succ ρ ≃ Fin (m + p) :=
    (Quotient.congr (Equiv.refl ℕ) (fun a b => hiff a b)).trans (tailQuotientEquiv m p hp)
  have huniv : Recipient.mk Nat.succ ρ '' (Finset.range (n + 1) : Set ℕ) = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨a, rfl⟩ := Recipient.mk_surjective Nat.succ ρ q
    obtain ⟨k, hk, hak⟩ := tailRel_rep (m := m) hp a
    exact ⟨k, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)),
      ((Recipient.mk_eq_iff _ _ _ _).2 ((hiff a k).2 hak)).symm⟩
  unfold itime
  rw [huniv, Set.ncard_univ, Nat.card_congr e, Nat.card_fin]

/-- **Generation is not time.** Internal time is bounded (arbitrarily many generative steps,
finitely much distinguishable history) iff the readout is eventually periodic. -/
theorem itime_bounded_iff : (∃ B, ∀ n, itime ρ n ≤ B) ↔ EventuallyPeriodic ρ := by
  constructor
  · rintro ⟨B, hB⟩
    by_contra hnp
    have := (itime_eq_succ_iff ρ).2 ((separates_iff_not_eventuallyPeriodic ρ).2 hnp) B
    have := hB B
    omega
  · intro hper
    rcases recipient_dichotomy ρ with h | ⟨m, p, hp, hiff⟩
    · exact ((separates_iff_not_eventuallyPeriodic ρ).1 h hper).elim
    · exact ⟨m + p, itime_le_card ρ ((Quotient.congr (Equiv.refl ℕ) (fun a b => hiff a b)).trans
        (tailQuotientEquiv m p hp))⟩

theorem itime_of_subsingleton (h : Subsingleton (Recipient Nat.succ ρ)) (n : ℕ) :
    itime ρ n = 1 := by
  unfold itime
  rw [Set.ncard_eq_one]
  exact ⟨Recipient.mk Nat.succ ρ 0, Set.eq_singleton_iff_unique_mem.2
    ⟨⟨0, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), rfl⟩,
      fun _ _ => Subsingleton.elim _ _⟩⟩

end Internal

/-! ## 6. (B) The point -/

section Point

open ToE.NullAndO ToE.GeneratorDrops

/-- Every generation step on the point's state space is the identity. -/
theorem point_step_id (f : point.Ω → point.Ω) : f = id := funext fun _ => Subsingleton.elim _ _

theorem recipient_subsingleton {Y O : Type*} [Subsingleton Y] (f : Y → Y) (r : Y → O) :
    Subsingleton (Recipient f r) :=
  ⟨fun a b => by
    obtain ⟨x, rfl⟩ := Recipient.mk_surjective f r a
    obtain ⟨y, rfl⟩ := Recipient.mk_surjective f r b
    rw [Subsingleton.elim x y]⟩

/-- The point has exactly one future class under every step and every readout. -/
theorem point_one_class {O : Type*} (f : point.Ω → point.Ω) (r : point.Ω → O) :
    Nat.card (Recipient f r) = 1 := by
  have := recipient_subsingleton f r
  have : Nonempty (Recipient f r) := ⟨Recipient.mk f r ()⟩
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

/-- No internal time ever accumulates at the point. -/
theorem point_itime {O : Type*} (f : point.Ω → point.Ω) (r : point.Ω → O) (n : ℕ) :
    itime (fun k => r (f^[k] ())) n = 1 :=
  itime_of_subsingleton _ ⟨fun a b => by
    obtain ⟨x, rfl⟩ := Recipient.mk_surjective Nat.succ _ a
    obtain ⟨y, rfl⟩ := Recipient.mk_surjective Nat.succ _ b
    exact (Recipient.mk_eq_iff _ _ _ _).2 fun k => congrArg r (Subsingleton.elim _ _)⟩ n

theorem D_of_subsingleton {X M : Type} [Subsingleton X] (T : Tower X M) (x₀ : X) (t : ℕ) :
    D T x₀ t = 1 := by
  unfold D
  rw [Set.ncard_eq_one]
  refine ⟨rec T x₀ t 0, Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, rfl⟩, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  show T.readout t (T.f^[n] x₀) = T.readout t (T.f^[0] x₀)
  rw [Subsingleton.elim (T.f^[n] x₀) (T.f^[0] x₀)]

/-- No distinction is ever recorded at the point. -/
theorem point_D {M : Type} (T : Tower point.Ω M) (x₀ : point.Ω) (t : ℕ) : D T x₀ t = 1 :=
  D_of_subsingleton T x₀ t

/-- **The point is stable** under every generation on its own state space. -/
theorem point_stable {O : Type*} (f : point.Ω → point.Ω) (r : point.Ω → O) :
    f = id ∧ Nat.card (Recipient f r) = 1 ∧ ∀ n, itime (fun k => r (f^[k] ())) n = 1 :=
  ⟨point_step_id f, point_one_class f r, point_itime f r⟩

/-- Two future classes exist iff two states have readouts that differ at some time. -/
theorem two_classes_iff {Y O : Type*} (f : Y → Y) (r : Y → O) :
    (∃ a b : Recipient f r, a ≠ b) ↔ ∃ x y : Y, ∃ n, r (f^[n] x) ≠ r (f^[n] y) := by
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨x, rfl⟩ := Recipient.mk_surjective f r a
    obtain ⟨y, rfl⟩ := Recipient.mk_surjective f r b
    have : ¬ futureEquiv f r x y := fun h => hab ((Recipient.mk_eq_iff f r x y).2 h)
    simp only [futureEquiv, not_forall] at this
    obtain ⟨n, hn⟩ := this
    exact ⟨x, y, n, hn⟩
  · rintro ⟨x, y, n, hn⟩
    exact ⟨Recipient.mk f r x, Recipient.mk f r y,
      fun h => hn ((Recipient.mk_eq_iff f r x y).1 h n)⟩

/-- Two classes need two different states and two different readout values. -/
theorem two_classes_need {Y O : Type*} (f : Y → Y) (r : Y → O)
    (h : ∃ a b : Recipient f r, a ≠ b) : (∃ x y : Y, x ≠ y) ∧ ∃ x y : Y, r x ≠ r y := by
  obtain ⟨x, y, n, hn⟩ := (two_classes_iff f r).1 h
  exact ⟨⟨x, y, fun e => hn (by rw [e])⟩, ⟨_, _, hn⟩⟩

/-- **Leaving the point needs a new state.** If every state of a system is future-equivalent to
something generated (by any map `g`) from a one-state system, the system has one class. So two
classes require a state not future-equivalent to anything generated from the point. -/
theorem two_classes_need_new_state {Z Y O : Type*} [Subsingleton Z] (g : Z → Y) (f : Y → Y)
    (r : Y → O) (h : ∃ a b : Recipient f r, a ≠ b) : ∃ y, ∀ z, ¬ futureEquiv f r y (g z) := by
  by_contra hn
  simp only [not_exists, not_forall, not_not] at hn
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨x, rfl⟩ := Recipient.mk_surjective f r a
  obtain ⟨y, rfl⟩ := Recipient.mk_surjective f r b
  obtain ⟨zx, hx⟩ := hn x
  obtain ⟨zy, hy⟩ := hn y
  apply hab
  rw [Recipient.mk_eq_iff]
  have e := futureEquiv_equivalence f r
  rw [Subsingleton.elim zx zy] at hx
  exact e.trans hx (e.symm hy)

/-- The tower quotient satisfies O iff it has two classes. -/
theorem tower_condO_iff_fut {X M : Type} (T : Tower X M) :
    CondO T.scaleData.toSystem ↔ ∃ a b : T.Fut, a ≠ b := Iff.rfl

/-- On a one-state carrier the tower quotient never satisfies O, at any scale. -/
theorem subsingleton_not_condO {X M : Type} [Subsingleton X] (T : Tower X M) :
    ¬ CondO T.scaleData.toSystem ∧ ∀ t, ¬ T.OAt t := by
  have h : ¬ CondO T.scaleData.toSystem := by
    rintro ⟨a, b, hab⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    exact hab (by rw [Subsingleton.elim x y])
  exact ⟨h, fun t ht => h (T.condO_iff.2 ⟨t, ht⟩)⟩

/-- The point: ¬O, one history class, and (R and F holding) O is exactly two history classes. -/
theorem point_hist :
    ¬ CondO point ∧ Subsingleton (Hist point) ∧ (CondO point ↔ ∃ a b : Hist point, a ≠ b) :=
  ⟨drop_O.1, hist_subsingleton_of_notO point drop_O.1,
    condO_iff_hist_nontrivial point 0 (drop_O.2.1 0) (drop_O.2.2.2.2.1 0)⟩

/-- **Structure is not development.** A seeded system (a second, unregistered state added) has
two classes, yet under the identity step each of its runs has internal time 1. -/
theorem seeded_static :
    (∃ a b : Recipient (id : Option Unit → Option Unit) Option.isSome, a ≠ b) ∧
      ∀ (y₀ : Option Unit) n, itime (fun k => Option.isSome ((id : Option Unit → Option Unit)^[k] y₀)) n = 1 := by
  refine ⟨(two_classes_iff _ _).2 ⟨none, some (), 0, by simp⟩, fun y₀ n => ?_⟩
  refine itime_of_subsingleton _ ⟨fun a b => ?_⟩ n
  obtain ⟨x, rfl⟩ := Recipient.mk_surjective Nat.succ _ a
  obtain ⟨y, rfl⟩ := Recipient.mk_surjective Nat.succ _ b
  exact (Recipient.mk_eq_iff _ _ _ _).2 fun k => by simp [Function.iterate_id]

end Point


end ToE.DistinctionTime
