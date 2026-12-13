import Mathlib
import DistinctionTime
import GeneratorExtensions

/-!
# Development: what the six conditions entail about leaving the point

The current premise "development" says that existence alone gives only the stable registered
point (`DistinctionTime.point_stable`), and anything more needs (i) a step that adds a
distinguishable state and (ii) non-trivial dynamics. This file asks how much of that the six
conditions (S_GM, in the form `SixConditions.P`) already give.

## Where the count lives

A `System` has one fixed set of possibilities `Ω` for all replays, so `|Ω|` cannot change inside
one system. "Development" therefore has three honest readings, and each is treated:

* a history of systems whose carriers may differ from replay to replay (`hs : ℕ → System`);
* a history of worlds taken with NULL (`withNull (ws t)`, NULL alone when `ws t` is empty);
* one fixed system, where what changes is the registration: the number of classes of
  possibilities with the same record at replay `t` (`RegClasses`, `regCount`), and, for a
  re-entry tower, the distinction count `DistinctionTime.D`.

## (i) A development step is entailed by "start at the point, reach a world"

* `first_step`, `exists_increase`: a property false at the start and true later first becomes
  true at some step; a count that is at most 1 and later at least 2 strictly increases at some
  step. This is the whole mathematical content; the rest applies it.
* `carrier_development`, `carrier_development_of_P`: a history whose first carrier is a single
  possibility (for example the point) and which satisfies O, or the six, at some replay has a
  replay where it passes from one possibility to at least two; `carrier_card_development`: with
  finite carriers the count of possibilities strictly increases there.
* `null_development`: for worlds with NULL starting from NULL alone, O at some replay forces a
  replay where the world passes from empty to non-empty. `withNull_never_six`: a world with NULL
  never satisfies the six at any replay (NULL is never registered, so F fails), so there only O
  can be asked for.
* `regDistinction_of_six`: the six at one replay give two possibilities with different records
  there. `development_step`, `development_step_of_P`: a fixed system with no registered
  distinction at replay 0 that satisfies the six at a replay (or in form `P`) has a replay at
  which its first registered distinction appears; `development_count`,
  `development_count_of_P`: the number of record classes goes from at most 1 to at least 2 there.
  `allNull_start`: "every possibility is unregistered at replay 0" is such a start;
  `null_world_development`: the same for a world with NULL.
* `D_development`: for a re-entry tower, a distinction count at most 1 at one depth and at least
  2 at a later depth increases at some depth in between, and that increase is a gain of a
  persistence mark (`DistinctionTime.gain_of_D_lt`), so it points along the arrow.
  `point_tower_no_development`: a tower on the point's own carrier never increases its count
  (`DistinctionTime.point_D`): the increase cannot come from dynamics on the point.

## The initial condition is not entailed

* `settled_regDistinction`, `no_development_settled`: a settled system (the six from birth) has a
  registered distinction at every replay, so it never has a development step;
  `start_not_entailed`: there is a system satisfying the six that never develops.
* `bloom_P`, `bloom_start`, `bloom_development`: a system that starts with nothing registered,
  satisfies the six, and develops at replay 0. So "start at the point" is consistent with the six
  and independent of them.

## (ii) Non-trivial dynamics is not entailed, and is eventually forbidden in the registration

* `settled_static`, `six_not_force_dynamics`: a settled model satisfies the six from birth and
  its registration never changes: the six do not force non-trivial dynamics.
* `P_eventually_static`: every system satisfying the six has a registration that is constant
  from some replay on. So the six do more than fail to force dynamics: they forbid lasting
  change of the registration.
* `development_not_static`: a start with no registered distinction plus the six at a later
  replay forces the registration to change at least once (the development step itself).

## Verdict

(i) The development step is a theorem once the initial condition is given: starting at the
point (one possibility, NULL alone, or no registered distinction) and reaching a world that
satisfies O or the six forces a step at which the count of distinguishable states goes from at
most one to at least two. The initial condition itself is not entailed by the six
(`start_not_entailed`) but is consistent with them (`bloom_development`).

(ii) Non-trivial dynamics is not entailed (`six_not_force_dynamics`). Within the registration
the six allow only a finite transient of change and then force stasis (`P_eventually_static`);
the only change they force, given the initial condition, is the development step itself. Lasting
non-trivial dynamics, if wanted, has to live in a layer below the registration (the tower step,
`DistinctionTime`), and nothing in the six supplies it; `DistinctionTime.seeded_static` shows
even there that structure without a non-trivial step stays static.

Residual premises: the initial condition "the history starts at the point", and non-trivial
dynamics below the registration. The step (i) is no longer a premise.
-/

namespace ToE.Development

open ToE.SixConditions ToE.NullAndO ToE.NullSeparation ToE.GeneratorDrops
  ToE.GeneratorExtensions

/-! ## 1. Counting -/

/-- A property false at 0 and true at `N` first becomes true at some step before `N`. -/
theorem first_step (p : ℕ → Prop) (h0 : ¬ p 0) (N : ℕ) (hN : p N) :
    ∃ t, t < N ∧ ¬ p t ∧ p (t + 1) := by
  induction N with
  | zero => exact absurd hN h0
  | succ n ih =>
    by_cases hn : p n
    · obtain ⟨t, ht, h⟩ := ih hn
      exact ⟨t, by omega, h⟩
    · exact ⟨n, by omega, hn, hN⟩

/-- A count at most 1 at `t0` and at least 2 at a later `N` strictly increases in between. -/
theorem exists_increase (c : ℕ → ℕ) (t0 N : ℕ) (htN : t0 ≤ N) (h0 : c t0 ≤ 1) (hN : 2 ≤ c N) :
    ∃ t, t0 ≤ t ∧ t < N ∧ c t ≤ 1 ∧ 2 ≤ c (t + 1) := by
  obtain ⟨k, hk, h1, h2⟩ := first_step (fun k => 2 ≤ c (t0 + k))
    (by show ¬ 2 ≤ c (t0 + 0); rw [Nat.add_zero]; omega) (N - t0)
    (by show 2 ≤ c (t0 + (N - t0)); rw [Nat.add_sub_cancel' htN]; exact hN)
  exact ⟨t0 + k, by omega, by omega, by omega, by rw [Nat.add_assoc]; exact h2⟩

/-! ## 2. The six at one replay -/

/-- The six conditions holding at replay `N`. -/
def SixAt (s : System) (N : ℕ) : Prop :=
  CondO s ∧ RAt s N ∧ AAt s N ∧ CAt s N ∧ FAt s N ∧ SAt s N

/-- The six in form `P` hold at every late enough replay. -/
theorem P_imp_sixAt (s : System) (h : P s) : ∃ N₀, ∀ N, N₀ ≤ N → SixAt s N := by
  obtain ⟨hO, ⟨a, hR⟩, ⟨b, hA⟩, ⟨c, hC⟩, ⟨d, hF⟩, ⟨e, hS⟩⟩ := h
  exact ⟨a + b + c + d + e, fun N hN => ⟨hO, hR N (by omega), hA N (by omega),
    hC N (by omega), hF N (by omega), hS N (by omega)⟩⟩

/-! ## 3. Histories of carriers -/

/-- **Development from the point (varying carriers).** A history whose first carrier has one
possibility and which satisfies O at replay `N` passes from one possibility to at least two at
some replay before `N`. -/
theorem carrier_development (hs : ℕ → System) (h0 : Subsingleton (hs 0).Ω) (N : ℕ)
    (hN : CondO (hs N)) : ∃ t, t < N ∧ Subsingleton (hs t).Ω ∧ CondO (hs (t + 1)) := by
  obtain ⟨t, ht, h1, h2⟩ :=
    first_step (fun k => CondO (hs k)) ((not_condO_iff _).2 h0) N hN
  exact ⟨t, ht, (not_condO_iff _).1 h1, h2⟩

/-- The same when the history reaches the six (form `P`) at replay `N`. -/
theorem carrier_development_of_P (hs : ℕ → System) (h0 : Subsingleton (hs 0).Ω) (N : ℕ)
    (hN : P (hs N)) : ∃ t, t < N ∧ Subsingleton (hs t).Ω ∧ CondO (hs (t + 1)) :=
  carrier_development hs h0 N hN.1

/-- A history starting at the point model. -/
theorem carrier_development_from_point (hs : ℕ → System) (h0 : hs 0 = point) (N : ℕ)
    (hN : P (hs N)) : ∃ t, t < N ∧ Subsingleton (hs t).Ω ∧ CondO (hs (t + 1)) :=
  carrier_development_of_P hs (by rw [h0]; infer_instance) N hN

/-- With finite carriers, the number of possibilities strictly increases at that step. -/
theorem carrier_card_development (hs : ℕ → System) (hfin : ∀ t, Finite (hs t).Ω)
    (h0 : Subsingleton (hs 0).Ω) (N : ℕ) (hN : CondO (hs N)) :
    ∃ t, t < N ∧ Nat.card (hs t).Ω ≤ 1 ∧ 2 ≤ Nat.card (hs (t + 1)).Ω := by
  obtain ⟨t, ht, h1, ⟨a, b, hab⟩⟩ := carrier_development hs h0 N hN
  have := hfin t
  have := hfin (t + 1)
  have : Nontrivial (hs (t + 1)).Ω := ⟨⟨a, b, hab⟩⟩
  exact ⟨t, ht, Finite.card_le_one_iff_subsingleton.2 h1, Finite.one_lt_card_iff_nontrivial.2 this⟩

/-- **Development from NULL.** Worlds with NULL, starting from NULL alone, that satisfy O at
replay `N` pass from empty to non-empty at some replay before `N`. -/
theorem null_development (ws : ℕ → System) (h0 : IsEmpty (ws 0).Ω) (N : ℕ)
    (hN : CondO (withNull (ws N))) : ∃ t, t < N ∧ IsEmpty (ws t).Ω ∧ Nonempty (ws (t + 1)).Ω := by
  obtain ⟨t, ht, h1, h2⟩ := first_step (fun k => Nonempty (ws k).Ω) (not_nonempty_iff.2 h0) N
    ((condO_withNull_iff _).1 hN)
  exact ⟨t, ht, not_nonempty_iff.1 h1, h2⟩

/-- A world with NULL never satisfies the six at any replay (F fails at NULL). -/
theorem withNull_never_six (s : System) (N : ℕ) : ¬ SixAt (withNull s) N :=
  fun h => not_FAt_withNull s N h.2.2.2.2.1

/-! ## 4. One fixed carrier: registration classes -/

/-- Two possibilities are alike at replay `t` when they carry the same marks there. -/
def regSetoid (s : System) (t : ℕ) : Setoid s.Ω where
  r a b := ∀ l, s.reg a l t ↔ s.reg b l t
  iseqv := ⟨fun _ _ => Iff.rfl, fun h l => (h l).symm, fun h g l => (h l).trans (g l)⟩

/-- The classes of possibilities distinguishable by their records at replay `t`. -/
abbrev RegClasses (s : System) (t : ℕ) : Type := Quotient (regSetoid s t)

/-- The number of record classes at replay `t`. -/
noncomputable def regCount (s : System) (t : ℕ) : ℕ := Nat.card (RegClasses s t)

theorem regClasses_subsingleton_iff (s : System) (t : ℕ) :
    Subsingleton (RegClasses s t) ↔ ¬ RegDistinction s t := by
  constructor
  · rintro h ⟨a, b, hab⟩
    exact hab (Quotient.exact (Subsingleton.elim (⟦a⟧ : RegClasses s t) ⟦b⟧))
  · intro h
    refine ⟨fun x y => Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_⟩
    by_contra hn
    exact h ⟨a, b, hn⟩

theorem regClasses_nontrivial (s : System) (t : ℕ) (h : RegDistinction s t) :
    Nontrivial (RegClasses s t) := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨⟨⟦a⟧, ⟦b⟧, fun e => hab (Quotient.exact e)⟩⟩

/-- The six at a replay give a registered distinction there (O, F and R suffice). -/
theorem regDistinction_of_six (s : System) (N : ℕ) (h : SixAt s N) : RegDistinction s N := by
  obtain ⟨⟨a, b, hab⟩, hR, -, -, hF, -⟩ := h
  obtain ⟨l, hl⟩ := hF a
  exact ⟨a, b, fun h => hab (hR a b l hl ((h l).1 hl))⟩

/-- **The development step (fixed carrier).** No registered distinction at replay 0 and the six
at replay `N` force a replay before `N` at which the first registered distinction appears. -/
theorem development_step (s : System) (h0 : ¬ RegDistinction s 0) (N : ℕ) (hN : SixAt s N) :
    ∃ t, t < N ∧ ¬ RegDistinction s t ∧ RegDistinction s (t + 1) :=
  first_step _ h0 N (regDistinction_of_six s N hN)

theorem development_step_of_P (s : System) (h0 : ¬ RegDistinction s 0) (hP : P s) :
    ∃ t, ¬ RegDistinction s t ∧ RegDistinction s (t + 1) := by
  obtain ⟨N₀, h⟩ := P_imp_sixAt s hP
  obtain ⟨t, -, ht⟩ := development_step s h0 N₀ (h N₀ le_rfl)
  exact ⟨t, ht⟩

/-- **The count of distinguishable states increases.** With finitely many possibilities, the
number of record classes goes from at most 1 to at least 2 at the development step. -/
theorem development_count (s : System) [Finite s.Ω] (h0 : ¬ RegDistinction s 0) (N : ℕ)
    (hN : SixAt s N) : ∃ t, t < N ∧ regCount s t ≤ 1 ∧ 2 ≤ regCount s (t + 1) := by
  obtain ⟨t, ht, h1, h2⟩ := development_step s h0 N hN
  have := regClasses_nontrivial s (t + 1) h2
  exact ⟨t, ht, Finite.card_le_one_iff_subsingleton.2 ((regClasses_subsingleton_iff s t).2 h1),
    Finite.one_lt_card_iff_nontrivial.2 this⟩

theorem development_count_of_P (s : System) (h0 : ¬ RegDistinction s 0) (hP : P s) :
    ∃ t, regCount s t ≤ 1 ∧ 2 ≤ regCount s (t + 1) := by
  have := finite_of_P s hP
  obtain ⟨N₀, h⟩ := P_imp_sixAt s hP
  obtain ⟨t, -, ht⟩ := development_count s h0 N₀ (h N₀ le_rfl)
  exact ⟨t, ht⟩

/-- Every possibility unregistered at replay 0 is a start with no registered distinction. -/
theorem allNull_start (s : System) (h : ∀ x l, ¬ s.reg x l 0) : ¬ RegDistinction s 0 :=
  fun hd => by
    obtain ⟨x, l, hl⟩ := registered_of_regDistinction s 0 hd
    exact h x l hl

/-- **Development of a world with NULL.** If nothing is registered at replay 0 and the world
satisfies the six at `N`, the world with NULL acquires its first registered distinction at some
replay before `N`. -/
theorem null_world_development (s : System) (h0 : ∀ x l, ¬ s.reg x l 0) (N : ℕ)
    (hN : SixAt s N) :
    ∃ t, t < N ∧ ¬ RegDistinction (withNull s) t ∧ RegDistinction (withNull s) (t + 1) := by
  refine first_step _ ?_ N ?_
  · rw [regDistinction_withNull_iff]
    rintro ⟨x, l, hl⟩
    exact h0 x l hl
  · obtain ⟨x, l, hl⟩ := registered_of_regDistinction s N (regDistinction_of_six s N hN)
    exact (regDistinction_withNull_iff s N).2 ⟨x, l, hl⟩

/-! ## 5. Towers: the distinction count -/

section Tower

open ToE.BridgeFromReentry ToE.DistinctionTime

/-- **Development of the distinction count.** At most 1 at depth `t0`, at least 2 at a later
depth `N`: the count strictly increases at some depth in between, and that increase is the gain
of a persistence mark. -/
theorem D_development {X M : Type} (T : Tower X M) (x₀ : X) (t0 N : ℕ) (htN : t0 ≤ N)
    (h0 : D T x₀ t0 ≤ 1) (hN : 2 ≤ D T x₀ N) :
    ∃ t, t0 ≤ t ∧ t < N ∧ D T x₀ t < D T x₀ (t + 1) ∧
      ∃ q : ℕ × ℕ, ¬ (distSys T x₀).reg q () t ∧ (distSys T x₀).reg q () (t + 1) := by
  obtain ⟨t, h1, h2, h3, h4⟩ := exists_increase (D T x₀) t0 N htN h0 hN
  exact ⟨t, h1, h2, by omega, gain_of_D_lt T x₀ t (by omega)⟩

/-- On the point's own carrier the distinction count never increases. -/
theorem point_tower_no_development {M : Type} (T : Tower point.Ω M) (x₀ : point.Ω) (t : ℕ) :
    ¬ D T x₀ t < D T x₀ (t + 1) := by
  rw [point_D, point_D]
  exact lt_irrefl 1

end Tower

/-! ## 6. The initial condition is not entailed, but is consistent -/

theorem settled_sixAt (s : System) (h : Settled s) (t : ℕ) : SixAt s t := by
  obtain ⟨hO, hR, hA, hC, hF, hS⟩ := (settled_iff_always s).1 h
  exact ⟨hO, hR t, hA t, hC t, hF t, hS t⟩

/-- A settled system has a registered distinction at every replay. -/
theorem settled_regDistinction (s : System) (h : Settled s) (t : ℕ) : RegDistinction s t :=
  regDistinction_of_six s t (settled_sixAt s h t)

theorem no_development_settled (s : System) (h : Settled s) (t : ℕ) :
    ¬ (¬ RegDistinction s t ∧ RegDistinction s (t + 1)) :=
  fun hd => hd.1 (settled_regDistinction s h t)

/-- **The start is not entailed.** Some system satisfies the six and never develops. -/
theorem start_not_entailed :
    ∃ s : System, P s ∧ ∀ t, ¬ (¬ RegDistinction s t ∧ RegDistinction s (t + 1)) :=
  ⟨model 2 Empty, settled_imp_P _ (settled_model 2 le_rfl Empty),
    no_development_settled _ (settled_model 2 le_rfl Empty)⟩

/-- Two possibilities, nothing registered at replay 0, each its own mark from replay 1 on. -/
abbrev bloom : System := ⟨Fin 2, Fin 2, fun x l t => 1 ≤ t ∧ l = x⟩

theorem bloom_P : P bloom := by
  refine Q_imp_P bloom ⟨1, fun x => x, fun t ht x l => ⟨And.right, fun h => ⟨ht, h⟩⟩,
    fun _ _ h => h, ⟨[0, 1], fun x => by fin_cases x <;> simp⟩, ⟨0, 1, by decide⟩⟩

theorem bloom_start : ¬ RegDistinction bloom 0 :=
  allNull_start bloom fun _ _ h => absurd h.1 (by decide)

/-- **The start is consistent with the six.** `bloom` starts with no registered distinction,
satisfies the six, and develops at replay 0. -/
theorem bloom_development :
    P bloom ∧ ¬ RegDistinction bloom 0 ∧ RegDistinction bloom 1 :=
  ⟨bloom_P, bloom_start, ⟨(0 : Fin 2), (1 : Fin 2), fun h =>
    absurd ((h 0).1 ⟨le_rfl, rfl⟩).2 (by decide)⟩⟩

/-! ## 7. Dynamics -/

/-- The registration never changes. -/
def Static (s : System) : Prop := ∀ x l t, s.reg x l t ↔ s.reg x l 0

/-- The registration is constant from some replay on. -/
def EventuallyStatic (s : System) : Prop := ∃ N, ∀ x l t, N ≤ t → (s.reg x l t ↔ s.reg x l N)

theorem settled_static (s : System) (h : Settled s) : Static s := by
  obtain ⟨κ, hg, -⟩ := h
  intro x l t
  rw [hg, hg]

/-- **The six do not force dynamics.** A settled model satisfies the six from birth (and in
form `P`) and its registration never changes. -/
theorem six_not_force_dynamics : ∃ s : System, P s ∧ PBirth s ∧ Static s := by
  have hs := settled_model 2 le_rfl Empty
  obtain ⟨hO, hR, hA, hC, hF, hS⟩ := (settled_iff_always _).1 hs
  exact ⟨model 2 Empty, settled_imp_P _ hs, ⟨hO, hR, hA, hC, ⟨0, hF 0⟩, hS⟩,
    settled_static _ hs⟩

/-- **The six forbid lasting change of the registration.** -/
theorem P_eventually_static (s : System) (h : P s) : EventuallyStatic s := by
  obtain ⟨N, κ, hg, -⟩ := P_imp_Q s h
  exact ⟨N, fun x l t ht => by rw [hg t ht, hg N le_rfl]⟩

/-- Given the start, the six force the registration to change at least once. -/
theorem development_not_static (s : System) (h0 : ¬ RegDistinction s 0) (N : ℕ)
    (hN : SixAt s N) : ¬ Static s := by
  intro hst
  obtain ⟨a, b, hab⟩ := regDistinction_of_six s N hN
  exact h0 ⟨a, b, fun h' => hab fun l => (hst a l N).trans ((h' l).trans (hst b l N).symm)⟩

end ToE.Development
