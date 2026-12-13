import Mathlib
import SixConditions
import ConditionNeighbourhood
import ContinuumBarrier

/-!
# GCPU-03: all 64 subsets of the six conditions

GCPU (Generative Conditions and Possible Universes, EKOS `toe:research-programme:gcpu:20261213-v1`)
asks what every subset of the six conditions generates, the empty set included. This file
answers the first question for all 64 at once, in the eventual reading of `SixConditions.P`:
a subset `T` is the condition "every condition in `T` holds", with O as "two different
possibilities" and each of R, A, C, F, S as "from some replay on".

## Results (plain words)

* `implies_iff`: the model class of `T` lies inside the model class of `U` exactly when `U ⊆ T`.
  There is no hidden implication: no subset of the six forces a condition it does not contain.
* `classes_injective`, `card_subsets`: the 64 subsets generate 64 different model classes, and
  they are ordered by inclusion exactly as the subsets are, reversed. So the condition lattice is
  the Boolean lattice on six atoms, with nothing collapsed.
* `satSet_empty`: the empty set admits every system. `satSet_univ_iff_P`: the full set is `P`,
  and `Q_iff_univ`: the retained finite count `Q` holds exactly on the full set's models.
  `Q_fails_below_univ`: every proper subset has a model in which `Q` fails.
* `static_iff` (GCPU-06, stasis): every model of `T` is eventually static exactly when S, C and F
  are all in `T`. Removing any one of the three admits a model whose registration never settles.
  This is the guarantee reading: the forward direction needs a countermodel for each missing
  condition (`mS`, `accum`, `growing`). Permitting a static model is a different and empty
  property: every subset, the empty one included, has an eventually static, finite model
  (`static_finite_permitted`).
* `finite_iff` (GCPU-06, finiteness): every model of `T` has finitely many possibilities exactly
  when R, A and F are all in `T`.
* `weaken_iff` (GCPU-07, a family of equivalences): in every subset containing S, reading any of
  its other conditions as "infinitely often" instead of "from some replay on" changes nothing.
  This covers all 32 subsets containing S and every choice of weakened conditions at once.
* `weaken_exact` (GCPU-07, exact): for every subset and every choice of its conditions read as
  "infinitely often", the model class is unchanged exactly when each weakened condition is
  harmless: O always; R, C and F exactly when S is in the subset; A when S is in the subset or
  R, C and F all are (`A_of_freq`: then one replay of A already makes the possibilities finite);
  S never. Each failure has a model in which only the weakened condition flickers (`fR`, `fC`,
  `fF`, `fA1`, `fA2`, `fA3`, `stutter`).

* What removing conditions makes possible (GCPU-05). Sort models into four kinds: static or
  moving, finite or infinite. Every subset permits static finite. Static infinite is permitted
  exactly without one of R, A, F (`static_infinite_iff`); moving finite exactly without S or
  without C (`moving_finite_iff`, from `finite_static_iff`: among finite models S and C alone
  force stasis); moving infinite exactly when neither stasis nor finiteness is guaranteed
  (`moving_infinite_iff`). The kinds do not combine independently: the 8 subsets with S and C
  but not F permit infinite motion and forbid finite motion. Five patterns occur, on 42, 8, 6,
  6 and 2 subsets (`kind_pattern_counts`).
* Rulesets are not outcomes. Up to isomorphism (`NullAndO.Iso`), every configuration has
  infinitely many distinct universes (`infinitely_many_universes`), and no bound on their size:
  for every `K : Type`, each configuration has a model whose registered marks contain a copy of
  `K` (`unbounded_universes`; a bound within `Type`, the claim beyond it depends on universe
  levels). The variety sits in the replays before the conditions take hold. Under identical
  eventual behaviour (`EvEquiv`) the six have exactly one class for each `n ≥ 2`, the number of
  possibilities (`six_eventual_classes`).
* Two identifications (GCPU-09). Historical equivalence `HistEquiv`: the whole registration
  history equal up to relabelling. Eventual equivalence `EvEquiv`: the futures equal up to
  relabelling and a shift of the start, keeping every possibility (registered or not) and
  every mark used from the start on. `EvEquiv` is an equivalence relation
  (`evEquiv_equivalence`) and is implied by `HistEquiv` (`evEquiv_of_hist`). Keeping
  unregistered possibilities is what keeps removing F visible.
* Eventual classes by configuration. The 2 subsets containing R, A, C, F and S: models are
  eventually equivalent exactly when they have equally many possibilities
  (`settled_evEquiv_iff`); countably many classes, one per `n ≥ 2` with O
  (`six_eventual_classes`), one per `n ≥ 0` without (`minusO_eventual_classes`). The 56 subsets
  lacking one of R, A, F: no countable family of systems meets every class, so the classes are
  uncountable (`not_countable_classes`, within `Type`). The remaining 6 (R, A, F present, not
  both S and C) also have uncountably many, though every model has finitely many possibilities:
  the variety is in which replays change the registration (`not_countable_classes_moving`, from
  the families `swapping` and `gaining`). Together: countably many eventual classes exactly for
  the 2 subsets containing R, A, C, F and S (`countable_classes_iff`).
* A ladder of guaranteed structure (GCPU-03). Settled (eventually one fixed mark per
  possibility) exactly with S, C, F, the same set as stasis (`settled_iff`); settled with
  different possibilities on different marks exactly with R, S, C, F (`settledInj_iff`); Q
  exactly with all six (`Q_iff_univ`). On 8, 4 and 1 subsets (`card_ladder`).
* Exact sizes. Measured by the least family of systems meeting every eventual class: countably
  infinite for the 2 settled subsets; exactly continuum for the 6 finite moving ones, since
  each model is eventually a code in `ℕ × Set (ℕ × ℕ × ℕ)` and every covering family has at
  least `𝔠` members (`continuum_classes`); for the 56 permitting infinite models no family
  indexed by a type in `Type` suffices (`no_index_classes`). The last is a statement within
  `Type`.

Responsibility. Each property above is forced by an exact set of conditions, and by no smaller
one: two possibilities by O (`implies_iff` with `U = {O}`), finiteness by R, A, F, stasis by S, C, F,
the retained finite count Q by all six. Within the 64, no two configurations are equivalent
(`classes_injective`); the equivalences between readings are exactly those of `weaken_exact`.

Independence covers all six, O included: `wit c` fails exactly `c` and satisfies the other five,
for each of the six (`wit_fails`, `wit_holds`). With five independent atoms there would be 32
classes; `implies_iff` and `classes_injective` quantify over all six atoms.

All of this rests on the six independence models of `SixConditions` (each satisfies five
conditions from birth and fails the sixth even eventually), and on the non-static models of
`ConditionNeighbourhood` (`accum` without C, `growing` without F).

Scope. One reading per condition (O as two possibilities, the rest eventual). The weakened
readings (`weakO`, "infinitely often") are the neighbourhood of `ConditionNeighbourhood`; the 64
here are the subsets of the six, not of that wider space. Nothing here says which configuration
generates our universe: that our universe satisfies the six is the bridge hypothesis, which
this classification neither uses nor establishes.
-/

namespace ToE.ConditionLattice

open ToE.SixConditions ToE.ConditionNeighbourhood ToE.Development ToE.ContinuumBarrier

/-- The six conditions as atoms. -/
inductive Cond | O | R | A | C | F | S
  deriving DecidableEq, Repr

instance : Fintype Cond :=
  Fintype.ofList [.O, .R, .A, .C, .F, .S] (fun c => by cases c <;> simp)

/-- What it means for a system to satisfy one condition (the reading of `SixConditions.P`). -/
def Holds : Cond → System → Prop
  | .O, s => CondO s
  | .R, s => Eventually (RAt s)
  | .A, s => Eventually (AAt s)
  | .C, s => Eventually (CAt s)
  | .F, s => Eventually (FAt s)
  | .S, s => Eventually (SAt s)

/-- The condition generated by a subset: every condition in it holds. -/
def SatSet (T : Finset Cond) (s : System) : Prop := ∀ c ∈ T, Holds c s

theorem card_subsets : Fintype.card (Finset Cond) = 64 := by decide

theorem satSet_empty (s : System) : SatSet ∅ s := fun _ h => absurd h (Finset.notMem_empty _)

theorem satSet_univ_iff_P (s : System) : SatSet Finset.univ s ↔ P s := by
  constructor
  · intro h
    exact ⟨h .O (by simp), h .R (by simp), h .A (by simp), h .C (by simp), h .F (by simp),
      h .S (by simp)⟩
  · rintro ⟨hO, hR, hA, hC, hF, hS⟩ c -
    cases c <;> assumption

theorem Q_iff_univ (s : System) : Q s ↔ SatSet Finset.univ s :=
  (P_iff_Q s).symm.trans (satSet_univ_iff_P s).symm

/-! ## The independence witnesses -/

theorem ev_of_always {p : ℕ → Prop} (h : Always p) : Eventually p := ⟨0, fun t _ => h t⟩

/-- For each condition, the independence model of `SixConditions` that fails it. -/
abbrev wit : Cond → System
  | .O => mO | .R => mR | .A => mA | .C => mC | .F => mF | .S => mS

theorem wit_fails : ∀ c, ¬ Holds c (wit c) ∧ ¬ Q (wit c)
  | .O => ⟨independence_O.1, independence_O.2.2.2.2.2.2⟩
  | .R => ⟨independence_R.2.1, independence_R.2.2.2.2.2.2⟩
  | .A => ⟨independence_A.2.2.1, independence_A.2.2.2.2.2.2⟩
  | .C => ⟨independence_C.2.2.2.1, independence_C.2.2.2.2.2.2⟩
  | .F => ⟨independence_F.2.2.2.2.1, independence_F.2.2.2.2.2.2.2⟩
  | .S => ⟨independence_S.2.2.2.2.2.1, independence_S.2.2.2.2.2.2⟩

theorem wit_holds : ∀ c d, d ≠ c → Holds d (wit c) := by
  intro c d hdc
  cases c <;> cases d <;> first
    | exact absurd rfl hdc
    | (simp only [Holds, wit])
      first
        | exact independence_O.2.1 |> ev_of_always
        | exact independence_O.2.2.1 |> ev_of_always
        | exact independence_O.2.2.2.1 |> ev_of_always
        | exact independence_O.2.2.2.2.1 |> ev_of_always
        | exact independence_O.2.2.2.2.2.1 |> ev_of_always
        | exact independence_R.1
        | exact independence_R.2.2.1 |> ev_of_always
        | exact independence_R.2.2.2.1 |> ev_of_always
        | exact independence_R.2.2.2.2.1 |> ev_of_always
        | exact independence_R.2.2.2.2.2.1 |> ev_of_always
        | exact independence_A.1
        | exact independence_A.2.1 |> ev_of_always
        | exact independence_A.2.2.2.1 |> ev_of_always
        | exact independence_A.2.2.2.2.1 |> ev_of_always
        | exact independence_A.2.2.2.2.2.1 |> ev_of_always
        | exact independence_C.1
        | exact independence_C.2.1 |> ev_of_always
        | exact independence_C.2.2.1 |> ev_of_always
        | exact independence_C.2.2.2.2.1 |> ev_of_always
        | exact independence_C.2.2.2.2.2.1 |> ev_of_always
        | exact independence_F.1
        | exact independence_F.2.1 |> ev_of_always
        | exact independence_F.2.2.1 |> ev_of_always
        | exact independence_F.2.2.2.1 |> ev_of_always
        | exact independence_F.2.2.2.2.2.2.1 |> ev_of_always
        | exact independence_S.1
        | exact independence_S.2.1 |> ev_of_always
        | exact independence_S.2.2.1 |> ev_of_always
        | exact independence_S.2.2.2.1 |> ev_of_always
        | exact independence_S.2.2.2.2.1 |> ev_of_always

/-- A system satisfying every condition but `c` satisfies every subset without `c`. -/
theorem satSet_of_all_but {c : Cond} {s : System} (h : ∀ d, d ≠ c → Holds d s)
    {T : Finset Cond} (hc : c ∉ T) : SatSet T s :=
  fun d hd => h d (fun e => hc (e ▸ hd))

theorem satSet_wit {c : Cond} {T : Finset Cond} (hc : c ∉ T) : SatSet T (wit c) :=
  satSet_of_all_but (wit_holds c) hc

/-! ## The lattice -/

/-- **No hidden implication.** The models of `T` all satisfy `U` exactly when `U ⊆ T`. -/
theorem implies_iff (T U : Finset Cond) : (∀ s, SatSet T s → SatSet U s) ↔ U ⊆ T := by
  constructor
  · intro h c hcU
    by_contra hcT
    exact (wit_fails c).1 (h (wit c) (satSet_wit hcT) c hcU)
  · intro hUT s hs c hc
    exact hs c (hUT hc)

/-- **64 subsets, 64 model classes.** Different subsets have different model classes. -/
theorem classes_distinct {T U : Finset Cond} (h : T ≠ U) :
    ∃ s, ¬ (SatSet T s ↔ SatSet U s) := by
  by_contra hne
  push Not at hne
  apply h
  apply Finset.Subset.antisymm
  · exact (implies_iff U T).1 fun s hs => (hne s).2 hs
  · exact (implies_iff T U).1 fun s hs => (hne s).1 hs

theorem classes_injective : Function.Injective SatSet := by
  intro T U h
  by_contra hne
  obtain ⟨s, hs⟩ := classes_distinct hne
  exact hs (by rw [h])

/-- **Every proper subset admits a model without the retained finite count.** -/
theorem Q_fails_below_univ {T : Finset Cond} (hT : T ≠ Finset.univ) :
    ∃ s, SatSet T s ∧ ¬ Q s := by
  obtain ⟨c, hc⟩ : ∃ c, c ∉ T := by
    by_contra h
    push Not at h
    exact hT (Finset.eq_univ_iff_forall.2 h)
  exact ⟨wit c, satSet_wit hc, (wit_fails c).2⟩

/-! ## Stasis across the lattice (GCPU-06) -/

theorem mS_not_static : ¬ EventuallyStatic mS := fun h =>
  (wit_fails .S).1 (ev_S_of_static h)

theorem accum_all_but_C : ∀ d, d ≠ Cond.C → Holds d accum := by
  obtain ⟨hO, hR, hA, -, hF, hS⟩ := accum_minusC
  intro d hd
  cases d
  exacts [hO, hR, hA, absurd rfl hd, hF, hS]

theorem growing_all_but_F : ∀ d, d ≠ Cond.F → Holds d growing := by
  obtain ⟨hO, hR, hA, hC, -, hS⟩ := growing_minusF
  intro d hd
  cases d
  exacts [hO, hR, hA, hC, absurd rfl hd, hS]

/-- **Stasis is exactly S, C and F.** Every model of `T` has an eventually constant registration
exactly when S, C and F are all in `T`. -/
theorem static_iff (T : Finset Cond) :
    (∀ s, SatSet T s → EventuallyStatic s) ↔ Cond.S ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · by_contra hS
      exact mS_not_static (h _ (satSet_wit hS))
    · by_contra hC
      exact accum_not_static (h _ (satSet_of_all_but accum_all_but_C hC))
    · by_contra hF
      exact growing_not_static (h _ (satSet_of_all_but growing_all_but_F hF))
  · rintro ⟨hS, hC, hF⟩ s hs
    exact static_of_SCF (hs _ hS) (hs _ hC) (hs _ hF)

/-- The reference model `canon 2` (two possibilities, each on its own mark, from birth) satisfies
every condition, so it is a model of every subset. -/
theorem canon_holds : ∀ c, Holds c (canon 2) := by
  obtain ⟨hO, -, hR, hA, hC, hF, hS⟩ := fits_canon
  intro c
  cases c
  · exact hO.2 rfl
  · exact ev_of_always hR
  · exact ev_of_always hA
  · exact ev_of_always hC
  · exact ev_of_always hF
  · exact ev_of_always hS

/-- **Permitting is not guaranteeing.** Every one of the 64 subsets, the empty set included, has a
model that is eventually static and has finitely many possibilities. So `static_iff` and
`finite_iff` are about what a subset guarantees in all its models; that a subset admits a static
or finite model says nothing. -/
theorem static_finite_permitted (T : Finset Cond) :
    ∃ s, SatSet T s ∧ EventuallyStatic s ∧ Finite s.Ω :=
  ⟨canon 2, fun c _ => canon_holds c,
    P_eventually_static _ ((satSet_univ_iff_P _).1 fun c _ => canon_holds c), inferInstance⟩

/-- Of the 64 subsets, exactly 8 force stasis (those containing S, C and F). -/
theorem card_static_subsets :
    (Finset.univ.filter fun T : Finset Cond => Cond.S ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T).card = 8 := by
  decide

/-! ## Finiteness across the lattice (GCPU-06) -/

/-- Infinitely many possibilities sharing one mark: every condition but R. -/
abbrev mRinf : System := ⟨ℕ, ℕ, fun _ l _ => l = 0⟩

theorem mRinf_all_but_R : ∀ d, d ≠ Cond.R → Holds d mRinf := by
  intro d hd
  cases d
  · exact ⟨0, 1, by decide⟩
  · exact absurd rfl hd
  · exact ⟨0, fun _ _ => ⟨[0], fun _ l h => by rw [show l = 0 from h]; exact List.mem_singleton_self 0⟩⟩
  · exact ⟨0, fun _ _ _ _ _ hl hm => hl.trans hm.symm⟩
  · exact ⟨0, fun _ _ _ => ⟨0, rfl⟩⟩
  · exact ⟨0, fun _ _ _ _ h => h⟩

/-- **Finiteness is exactly R, A and F.** Every model of `T` has finitely many possibilities
exactly when R, A and F are all in `T`. -/
theorem finite_iff (T : Finset Cond) :
    (∀ s, SatSet T s → Finite s.Ω) ↔ Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.F ∈ T := by
  have hN : ¬ Finite ℕ := not_finite_iff_infinite.2 inferInstance
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · by_contra hR
      exact hN (h mRinf (satSet_of_all_but mRinf_all_but_R hR))
    · by_contra hA
      exact hN (h (wit .A) (satSet_wit hA))
    · by_contra hF
      exact hN (h growing (satSet_of_all_but growing_all_but_F hF))
  · rintro ⟨hR, hA, hF⟩ s hs
    obtain ⟨N1, h1⟩ := hs _ hR
    obtain ⟨N2, h2⟩ := hs _ hA
    obtain ⟨N3, h3⟩ := hs _ hF
    exact finite_of_RAF s (N1 + N2 + N3) (h1 _ (by omega)) (h2 _ (by omega)) (h3 _ (by omega))

theorem card_finite_subsets :
    (Finset.univ.filter fun T : Finset Cond => Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.F ∈ T).card = 8 := by
  decide

/-! ## Weakened readings across the lattice (GCPU-07) -/

/-- A condition read as "at infinitely many replays" (O is unchanged). -/
def HoldsFr : Cond → System → Prop
  | .O, s => CondO s
  | .R, s => Frequently (RAt s)
  | .A, s => Frequently (AAt s)
  | .C, s => Frequently (CAt s)
  | .F, s => Frequently (FAt s)
  | .S, s => Frequently (SAt s)

/-- The subset `T`, with the conditions in `W` read as "infinitely often". -/
def SatSetW (T W : Finset Cond) (s : System) : Prop :=
  ∀ c ∈ T, (c ∈ W → HoldsFr c s) ∧ (c ∉ W → Holds c s)

theorem holdsFr_of_holds : ∀ (c : Cond) (s : System), Holds c s → HoldsFr c s
  | .O, _, h => h
  | .R, _, h => freq_of_ev h
  | .A, _, h => freq_of_ev h
  | .C, _, h => freq_of_ev h
  | .F, _, h => freq_of_ev h
  | .S, _, h => freq_of_ev h

/-- **Under S, "infinitely often" is "from some replay on".** For every subset containing S, and
every set `W` of its other conditions read as "infinitely often", the model class is unchanged. -/
theorem weaken_iff (T W : Finset Cond) (hS : Cond.S ∈ T) (hSW : Cond.S ∉ W) (s : System) :
    SatSetW T W s ↔ SatSet T s := by
  constructor
  · intro h
    obtain ⟨N, hSN⟩ := (h _ hS).2 hSW
    intro c hc
    by_cases hcW : c ∈ W
    · have hfr := (h c hc).1 hcW
      cases c with
      | O => exact hfr
      | R => exact ev_of_freq_down (fun _ _ h1 h2 h => R_down hSN h1 h2 h) hfr
      | A => exact ev_of_freq_down (fun _ _ h1 h2 h => A_down hSN h1 h2 h) hfr
      | C => exact ev_of_freq_down (fun _ _ h1 h2 h => C_down hSN h1 h2 h) hfr
      | F => exact ev_of_freq_up (fun _ _ h1 h2 h => F_up hSN h1 h2 h) hfr
      | S => exact absurd hcW hSW
    · exact (h c hc).2 hcW
  · intro h c hc
    exact ⟨fun _ => holdsFr_of_holds c s (h c hc), fun _ => h c hc⟩

/-! ## Exactly which weakenings are harmless (GCPU-07) -/

/-- A condition at one replay (O does not depend on the replay). -/
def AtC : Cond → System → ℕ → Prop
  | .O, s, _ => CondO s
  | .R, s, t => RAt s t
  | .A, s, t => AAt s t
  | .C, s, t => CAt s t
  | .F, s, t => FAt s t
  | .S, s, t => SAt s t

theorem holds_iff (c : Cond) (hc : c ≠ .O) (s : System) : Holds c s ↔ Eventually (AtC c s) := by
  cases c <;> first | exact absurd rfl hc | exact Iff.rfl

theorem holdsFr_iff (c : Cond) (hc : c ≠ .O) (s : System) :
    HoldsFr c s ↔ Frequently (AtC c s) := by
  cases c <;> first | exact absurd rfl hc | exact Iff.rfl

/-- Registers by `g` at even replays and by `b` at odd ones. -/
abbrev flick {Ω Λ : Type} (g b : Ω → Λ → Prop) : System :=
  ⟨Ω, Λ, fun x l t => if t % 2 = 0 then g x l else b x l⟩

/-- Registers by `g` at every replay. -/
abbrev st {Ω Λ : Type} (g : Ω → Λ → Prop) : System := ⟨Ω, Λ, fun x l _ => g x l⟩

theorem flick_even {Ω Λ : Type} (g b : Ω → Λ → Prop) (c : Cond) (hc : c ≠ .S) {t : ℕ}
    (ht : t % 2 = 0) : AtC c (flick g b) t ↔ AtC c (st g) 0 := by
  cases c <;> first | exact absurd rfl hc | simp [AtC, RAt, AAt, CAt, FAt, CondO, ht]

theorem flick_odd {Ω Λ : Type} (g b : Ω → Λ → Prop) (c : Cond) (hc : c ≠ .S) {t : ℕ}
    (ht : t % 2 = 1) : AtC c (flick g b) t ↔ AtC c (st b) 0 := by
  cases c <;> first | exact absurd rfl hc | simp [AtC, RAt, AAt, CAt, FAt, CondO, ht]

theorem flick_holds {Ω Λ : Type} (g b : Ω → Λ → Prop) (c : Cond) (hc : c ≠ .O) (hcS : c ≠ .S)
    (hg : AtC c (st g) 0) (hb : AtC c (st b) 0) : Holds c (flick g b) := by
  rw [holds_iff c hc]
  refine ⟨0, fun t _ => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · exact (flick_even g b c hcS h).2 hg
  · exact (flick_odd g b c hcS h).2 hb

theorem flick_fr {Ω Λ : Type} (g b : Ω → Λ → Prop) (c : Cond) (hc : c ≠ .O) (hcS : c ≠ .S)
    (hg : AtC c (st g) 0) : HoldsFr c (flick g b) := by
  rw [holdsFr_iff c hc]
  exact fun N => ⟨2 * N, by omega, (flick_even g b c hcS (by omega)).2 hg⟩

theorem flick_not {Ω Λ : Type} (g b : Ω → Λ → Prop) (c : Cond) (hc : c ≠ .O) (hcS : c ≠ .S)
    (hb : ¬ AtC c (st b) 0) : ¬ Holds c (flick g b) := by
  rw [holds_iff c hc]
  rintro ⟨N, hN⟩
  exact hb ((flick_odd g b c hcS (by omega : (2 * N + 1) % 2 = 1)).1 (hN _ (by omega)))

theorem fin_A {Ω Λ : Type} [Fintype Λ] (g : Ω → Λ → Prop) : AtC .A (st g) 0 :=
  ⟨Finset.univ.toList, fun _ l _ => by simp⟩

theorem mA_not_A : ¬ AAt mA 0 := fun h => (wit_fails .A).1 ⟨0, fun _ _ => h⟩

/-- If a weakened condition holds in the model, the subset's class is not unchanged. -/
theorem not_equiv_of {T W : Finset Cond} (hWT : W ⊆ T) {c : Cond} (hc : c ∈ W) {s : System}
    (hfr : HoldsFr c s) (hnot : ¬ Holds c s) (hrest : ∀ d ∈ T, d ≠ c → Holds d s) :
    ¬ ∀ s, SatSetW T W s ↔ SatSet T s := by
  intro h
  refine hnot ((h s).1 (fun d hd => ⟨fun hdW => ?_, fun hdW => ?_⟩) c (hWT hc))
  · by_cases hdc : d = c
    · subst hdc; exact hfr
    · exact holdsFr_of_holds d s (hrest d hd hdc)
  · exact hrest d hd (fun h' => hdW (h' ▸ hc))

/-! ### The flickering models: one condition at even replays only, the rest throughout -/

/-- R flickers; O, A, C, F hold throughout. -/
abbrev fR : System := flick (fun (x l : Bool) => l = x) (fun (_ l : Bool) => l = false)

theorem fR_rest : ∀ d, d ≠ Cond.R → d ≠ Cond.S → Holds d fR := by
  intro d h1 h2
  cases d
  · exact ⟨false, true, by decide⟩
  · exact absurd rfl h1
  · exact flick_holds _ _ .A (by decide) (by decide) (fin_A _) (fin_A _)
  · exact flick_holds _ _ .C (by decide) (by decide) (fun _ _ _ h h' => h.trans h'.symm)
      (fun _ _ _ h h' => h.trans h'.symm)
  · exact flick_holds _ _ .F (by decide) (by decide) (fun x => ⟨x, rfl⟩) (fun _ => ⟨false, rfl⟩)
  · exact absurd rfl h2

theorem fR_fr : HoldsFr .R fR :=
  flick_fr _ _ .R (by decide) (by decide) (fun _ _ _ h h' => h.symm.trans h')

theorem fR_not : ¬ Holds .R fR :=
  flick_not _ _ .R (by decide) (by decide) fun h => absurd (h false true false rfl rfl) (by decide)

/-- C flickers; O, R, A, F hold throughout. -/
abbrev fC : System := flick (fun (x : Bool) (l : Bool × Bool) => l = (x, false))
  (fun (x : Bool) (l : Bool × Bool) => l.1 = x)

theorem fC_rest : ∀ d, d ≠ Cond.C → d ≠ Cond.S → Holds d fC := by
  intro d h1 h2
  cases d
  · exact ⟨false, true, by decide⟩
  · exact flick_holds _ _ .R (by decide) (by decide)
      (fun _ _ _ h h' => (Prod.mk.inj (h.symm.trans h')).1) (fun _ _ _ h h' => h.symm.trans h')
  · exact flick_holds _ _ .A (by decide) (by decide) (fin_A _) (fin_A _)
  · exact absurd rfl h1
  · exact flick_holds _ _ .F (by decide) (by decide) (fun x => ⟨(x, false), rfl⟩)
      (fun x => ⟨(x, false), rfl⟩)
  · exact absurd rfl h2

theorem fC_fr : HoldsFr .C fC :=
  flick_fr _ _ .C (by decide) (by decide) (fun _ _ _ h h' => h.trans h'.symm)

theorem fC_not : ¬ Holds .C fC :=
  flick_not _ _ .C (by decide) (by decide)
    fun h => absurd (h false (false, false) (false, true) rfl rfl) (by decide)

/-- F flickers; O, R, A, C hold throughout. -/
abbrev fF : System := flick (fun (x l : Bool) => l = x) (fun (x l : Bool) => x = false ∧ l = false)

theorem fF_rest : ∀ d, d ≠ Cond.F → d ≠ Cond.S → Holds d fF := by
  intro d h1 h2
  cases d
  · exact ⟨false, true, by decide⟩
  · exact flick_holds _ _ .R (by decide) (by decide) (fun _ _ _ h h' => h.symm.trans h')
      (fun _ _ _ h h' => h.1.trans h'.1.symm)
  · exact flick_holds _ _ .A (by decide) (by decide) (fin_A _) (fin_A _)
  · exact flick_holds _ _ .C (by decide) (by decide) (fun _ _ _ h h' => h.trans h'.symm)
      (fun _ _ _ h h' => h.2.trans h'.2.symm)
  · exact absurd rfl h1
  · exact absurd rfl h2

theorem fF_fr : HoldsFr .F fF := flick_fr _ _ .F (by decide) (by decide) (fun x => ⟨x, rfl⟩)

theorem fF_not : ¬ Holds .F fF :=
  flick_not _ _ .F (by decide) (by decide) fun h => by
    obtain ⟨l, hl, -⟩ := h true
    exact absurd hl (by decide)

/-- A flickers with infinitely many possibilities; O, C, F throughout (R fails at even replays). -/
abbrev fA1 : System := flick (fun (_ l : ℕ) => l = 0) (fun (x l : ℕ) => l = x)

theorem fA1_rest : ∀ d, d ≠ Cond.A → d ≠ Cond.S → d ≠ Cond.R → Holds d fA1 := by
  intro d h1 h2 h3
  cases d
  · exact ⟨0, 1, by decide⟩
  · exact absurd rfl h3
  · exact absurd rfl h1
  · exact flick_holds _ _ .C (by decide) (by decide) (fun _ _ _ h h' => h.trans h'.symm)
      (fun _ _ _ h h' => h.trans h'.symm)
  · exact flick_holds _ _ .F (by decide) (by decide) (fun _ => ⟨0, rfl⟩) (fun x => ⟨x, rfl⟩)
  · exact absurd rfl h2

theorem fA1_fr : HoldsFr .A fA1 :=
  flick_fr _ _ .A (by decide) (by decide)
    ⟨[0], fun _ l h => by rw [show l = 0 from h]; exact List.mem_singleton_self 0⟩

theorem fA1_not : ¬ Holds .A fA1 := flick_not _ _ .A (by decide) (by decide) mA_not_A

/-- A flickers with two possibilities; O, R, F throughout (C fails at odd replays). -/
abbrev fA2 : System := flick (fun (x : Bool) (l : ℕ) => l = if x then 1 else 0)
  (fun (x : Bool) (l : ℕ) => (x = false ∧ l ≠ 1) ∨ (x = true ∧ l = 1))

theorem fA2_rest : ∀ d, d ≠ Cond.A → d ≠ Cond.S → d ≠ Cond.C → Holds d fA2 := by
  intro d h1 h2 h3
  cases d
  · exact ⟨false, true, by decide⟩
  · refine flick_holds _ _ .R (by decide) (by decide) ?_ ?_
    · intro x y l h h'
      cases x <;> cases y <;> simp_all
    · intro x y l h h'
      cases x <;> cases y <;> simp_all
  · exact absurd rfl h1
  · exact absurd rfl h3
  · refine flick_holds _ _ .F (by decide) (by decide) (fun x => ⟨_, rfl⟩) ?_
    intro x
    cases x
    · exact ⟨0, Or.inl ⟨rfl, by decide⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl h2

theorem fA2_fr : HoldsFr .A fA2 :=
  flick_fr _ _ .A (by decide) (by decide) ⟨[0, 1], fun x l h => by cases x <;> simp_all⟩

theorem fA2_not : ¬ Holds .A fA2 :=
  flick_not _ _ .A (by decide) (by decide) fun ⟨L, hL⟩ => mA_not_A ⟨1 :: L, fun _ l _ => by
    by_cases h1 : l = 1
    · simp [h1]
    · exact List.mem_cons_of_mem _ (hL false l (Or.inl ⟨rfl, h1⟩))⟩

/-- A flickers with infinitely many possibilities; O, R, C throughout (F fails at even replays). -/
abbrev fA3 : System := flick (fun (x l : ℕ) => x = 0 ∧ l = 0) (fun (x l : ℕ) => l = x)

theorem fA3_rest : ∀ d, d ≠ Cond.A → d ≠ Cond.S → d ≠ Cond.F → Holds d fA3 := by
  intro d h1 h2 h3
  cases d
  · exact ⟨0, 1, by decide⟩
  · exact flick_holds _ _ .R (by decide) (by decide) (fun _ _ _ h h' => h.1.trans h'.1.symm)
      (fun _ _ _ h h' => h.symm.trans h')
  · exact absurd rfl h1
  · exact flick_holds _ _ .C (by decide) (by decide) (fun _ _ _ h h' => h.2.trans h'.2.symm)
      (fun _ _ _ h h' => h.trans h'.symm)
  · exact absurd rfl h3
  · exact absurd rfl h2

theorem fA3_fr : HoldsFr .A fA3 :=
  flick_fr _ _ .A (by decide) (by decide)
    ⟨[0], fun _ l h => by rw [h.2]; exact List.mem_singleton_self 0⟩

theorem fA3_not : ¬ Holds .A fA3 := flick_not _ _ .A (by decide) (by decide) mA_not_A

/-- S flickers (`stutter`); every other condition holds throughout. -/
theorem stutter_rest : ∀ d, d ≠ Cond.S → Holds d stutter := by
  obtain ⟨hO, -, hR, hA, hC, hF, -⟩ := fits_stutter
  intro d hd
  cases d
  · exact hO.2 rfl
  · exact ev_of_always hR
  · exact ev_of_always hA
  · exact ev_of_always hC
  · exact ev_of_always hF
  · exact absurd rfl hd

theorem stutter_fr : HoldsFr .S stutter := fits_stutter.2.2.2.2.2.2.1

theorem stutter_not : ¬ Holds .S stutter := fits_stutter.2.2.2.2.2.2.2

/-- Under eventual R, C and F, A infinitely often is A from some replay on: R, F and one replay
of A make the possibilities finite, and then C keeps the marks finite. -/
theorem A_of_freq (s : System) (hA : Frequently (AAt s)) (hR : Eventually (RAt s))
    (hC : Eventually (CAt s)) (hF : Eventually (FAt s)) : Eventually (AAt s) := by
  obtain ⟨N1, h1⟩ := hR
  obtain ⟨N2, h2⟩ := hC
  obtain ⟨N3, h3⟩ := hF
  obtain ⟨t0, ht0, hA0⟩ := hA (N1 + N2 + N3)
  have hfin : Finite s.Ω := finite_of_RAF s t0 (h1 _ (by omega)) hA0 (h3 _ (by omega))
  refine ⟨N1 + N2 + N3, fun t ht => ?_⟩
  have hFt : ∀ x, ∃ l, s.reg x l t := h3 t (by omega)
  choose κ hκ using hFt
  classical
  refine ⟨(Set.finite_range κ).toFinset.toList, fun x l hl => ?_⟩
  have : l = κ x := h2 t (by omega) x l (κ x) hl (hκ x)
  subst this
  simp

/-- When reading a condition of `T` as "infinitely often" leaves `T`'s model class unchanged. -/
def Harmless (T : Finset Cond) : Cond → Prop
  | .O => True
  | .R => Cond.S ∈ T
  | .A => Cond.S ∈ T ∨ (Cond.R ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T)
  | .C => Cond.S ∈ T
  | .F => Cond.S ∈ T
  | .S => False

/-- **Exactly which weakenings are harmless.** For any subset `T` and any set `W ⊆ T` of its
conditions read as "infinitely often", the model class is unchanged exactly when each weakened
condition is harmless: O always; R, C, F exactly when S is in `T`; A when S is in `T`, or when
R, C and F all are; S never. -/
theorem weaken_exact (T W : Finset Cond) (hWT : W ⊆ T) :
    (∀ s, SatSetW T W s ↔ SatSet T s) ↔ ∀ c ∈ W, Harmless T c := by
  constructor
  · intro h c hc
    by_contra hH
    cases c with
    | O => exact hH trivial
    | S =>
      exact not_equiv_of hWT hc stutter_fr stutter_not (fun d _ hd => stutter_rest d hd) h
    | R =>
      have hS : Cond.S ∉ T := hH
      exact not_equiv_of hWT hc fR_fr fR_not
        (fun d hd hdc => fR_rest d hdc fun e => hS (e ▸ hd)) h
    | C =>
      have hS : Cond.S ∉ T := hH
      exact not_equiv_of hWT hc fC_fr fC_not
        (fun d hd hdc => fC_rest d hdc fun e => hS (e ▸ hd)) h
    | F =>
      have hS : Cond.S ∉ T := hH
      exact not_equiv_of hWT hc fF_fr fF_not
        (fun d hd hdc => fF_rest d hdc fun e => hS (e ▸ hd)) h
    | A =>
      have hS : Cond.S ∉ T := fun h' => hH (Or.inl h')
      have h3 : ¬ (Cond.R ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T) := fun h' => hH (Or.inr h')
      by_cases hR : Cond.R ∈ T
      · by_cases hC : Cond.C ∈ T
        · have hF : Cond.F ∉ T := fun hF => h3 ⟨hR, hC, hF⟩
          exact not_equiv_of hWT hc fA3_fr fA3_not
            (fun d hd hdc => fA3_rest d hdc (fun e => hS (e ▸ hd)) fun e => hF (e ▸ hd)) h
        · exact not_equiv_of hWT hc fA2_fr fA2_not
            (fun d hd hdc => fA2_rest d hdc (fun e => hS (e ▸ hd)) fun e => hC (e ▸ hd)) h
      · exact not_equiv_of hWT hc fA1_fr fA1_not
          (fun d hd hdc => fA1_rest d hdc (fun e => hS (e ▸ hd)) fun e => hR (e ▸ hd)) h
  · intro hH s
    by_cases hS : Cond.S ∈ T
    · exact weaken_iff T W hS (fun h => hH _ h) s
    · constructor
      · intro h c hc
        by_cases hcW : c ∈ W
        · have hfr := (h c hc).1 hcW
          have hHc := hH c hcW
          cases c with
          | O => exact hfr
          | R => exact absurd hHc hS
          | C => exact absurd hHc hS
          | F => exact absurd hHc hS
          | S => exact absurd hc hS
          | A =>
            obtain ⟨hR, hC, hF⟩ := hHc.resolve_left hS
            have hRW : Cond.R ∉ W := fun h' => hS (hH _ h')
            have hCW : Cond.C ∉ W := fun h' => hS (hH _ h')
            have hFW : Cond.F ∉ W := fun h' => hS (hH _ h')
            exact A_of_freq s hfr ((h _ hR).2 hRW) ((h _ hC).2 hCW) ((h _ hF).2 hFW)
        · exact (h c hc).2 hcW
      · intro h c hc
        exact ⟨fun _ => holdsFr_of_holds c s (h c hc), fun _ => h c hc⟩

/-! ## What removing conditions makes possible (GCPU-05, GCPU-06)

Four kinds of model: static or moving (never eventually static), finite or infinite (number of
possibilities). Every subset permits the static finite kind (`static_finite_permitted`). The
other three are permitted exactly as below; they do not combine independently. -/

/-- **Among finite models, S and C alone force stasis.** Under S a registration persists and
under C each possibility has at most one mark, so with finitely many possibilities only finitely
many registrations can ever be added. F is not needed. -/
theorem finite_static_of_SC {s : System} [Finite s.Ω] (hS : Eventually (SAt s))
    (hC : Eventually (CAt s)) : EventuallyStatic s := by
  classical
  obtain ⟨N1, h1⟩ := hS
  obtain ⟨N2, h2⟩ := hC
  have : Fintype s.Ω := Fintype.ofFinite _
  let M := N1 + N2
  let tx : s.Ω → ℕ := fun x =>
    if h : ∃ t, M ≤ t ∧ ∃ l, s.reg x l t then Classical.choose h else M
  refine ⟨M + Finset.univ.sup tx, fun x l t ht => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · have hp : ∃ t, M ≤ t ∧ ∃ l, s.reg x l t := ⟨t, by omega, l, hr⟩
    obtain ⟨hM1, m, hm⟩ := Classical.choose_spec hp
    have htx : tx x = Classical.choose hp := dif_pos hp
    have hle : tx x ≤ Finset.univ.sup tx := Finset.le_sup (Finset.mem_univ x)
    have hmN : s.reg x m (M + Finset.univ.sup tx) :=
      persist (N := N1) h1 (by omega) (by omega) hm
    have hmt : s.reg x m t := persist (N := N1) h1 (by omega) ht hmN
    rw [h2 t (by omega) x l m hr hmt]
    exact hmN
  · exact persist (N := N1) h1 (by omega) ht hr

theorem mS_finite_moving : Finite mS.Ω ∧ ¬ EventuallyStatic mS := ⟨inferInstance, mS_not_static⟩

/-- **Finite stasis is exactly S and C.** Every finite model of `T` is eventually static exactly
when S and C are in `T`. -/
theorem finite_static_iff (T : Finset Cond) :
    (∀ s, SatSet T s → Finite s.Ω → EventuallyStatic s) ↔ Cond.S ∈ T ∧ Cond.C ∈ T := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hS
      exact mS_not_static (h _ (satSet_wit hS) inferInstance)
    · by_contra hC
      exact accum_not_static (h _ (satSet_of_all_but accum_all_but_C hC) inferInstance)
  · rintro ⟨hS, hC⟩ s hs hfin
    exact finite_static_of_SC (hs _ hS) (hs _ hC)

theorem static_of_const {s : System} (h : ∀ x l t, s.reg x l t ↔ s.reg x l 0) :
    EventuallyStatic s := ⟨0, fun x l t _ => h x l t⟩

/-- Only the possibility 0 is ever registered, on mark 0: every condition but F. -/
abbrev lone : System := ⟨ℕ, ℕ, fun x l _ => x = 0 ∧ l = 0⟩

theorem lone_all_but_F : ∀ d, d ≠ Cond.F → Holds d lone := by
  intro d hd
  cases d
  · exact ⟨0, 1, by decide⟩
  · exact ⟨0, fun _ _ _ _ _ h h' => h.1.trans h'.1.symm⟩
  · exact ⟨0, fun _ _ => ⟨[0], fun _ l h => by rw [h.2]; exact List.mem_singleton_self 0⟩⟩
  · exact ⟨0, fun _ _ _ _ _ h h' => h.2.trans h'.2.symm⟩
  · exact absurd rfl hd
  · exact ⟨0, fun _ _ _ _ h => h⟩

/-- **Static infinite models are permitted exactly without one of R, A, F.** -/
theorem static_infinite_iff (T : Finset Cond) :
    (∃ s, SatSet T s ∧ EventuallyStatic s ∧ Infinite s.Ω) ↔
      ¬ (Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.F ∈ T) := by
  constructor
  · rintro ⟨s, hs, -, hinf⟩ hRAF
    exact not_finite_iff_infinite.2 hinf ((finite_iff T).2 hRAF s hs)
  · intro h
    by_cases hR : Cond.R ∈ T
    · by_cases hA : Cond.A ∈ T
      · have hF : Cond.F ∉ T := fun hF => h ⟨hR, hA, hF⟩
        exact ⟨lone, satSet_of_all_but lone_all_but_F hF,
          static_of_const fun _ _ _ => Iff.rfl, inferInstance⟩
      · exact ⟨wit .A, satSet_wit hA, static_of_const fun _ _ _ => Iff.rfl,
          (inferInstance : Infinite ℕ)⟩
    · exact ⟨mRinf, satSet_of_all_but mRinf_all_but_R hR,
        static_of_const fun _ _ _ => Iff.rfl, (inferInstance : Infinite ℕ)⟩

/-- **Moving finite models are permitted exactly without S or without C.** -/
theorem moving_finite_iff (T : Finset Cond) :
    (∃ s, SatSet T s ∧ ¬ EventuallyStatic s ∧ Finite s.Ω) ↔
      ¬ (Cond.S ∈ T ∧ Cond.C ∈ T) := by
  constructor
  · rintro ⟨s, hs, hmov, hfin⟩ hSC
    exact hmov ((finite_static_iff T).2 hSC s hs hfin)
  · intro h
    by_cases hS : Cond.S ∈ T
    · have hC : Cond.C ∉ T := fun hC => h ⟨hS, hC⟩
      exact ⟨accum, satSet_of_all_but accum_all_but_C hC, accum_not_static,
        (inferInstance : Finite Bool)⟩
    · exact ⟨wit .S, satSet_wit hS, mS_not_static, (inferInstance : Finite Bool)⟩

/-- All possibilities share one mark, which alternates: every condition but R and S. -/
abbrev altSR : System := ⟨ℕ, Bool, fun _ l t => l = decide (t % 2 = 0)⟩

/-- Possibility `x` on mark `2x + (t mod 2)`: every condition but A and S. -/
abbrev altSA : System := ⟨ℕ, ℕ, fun x l t => l = 2 * x + t % 2⟩

/-- Every possibility on mark `false`, and also on `true` once `x < t`: every condition but
R and C. -/
abbrev accCR : System := ⟨ℕ, Bool, fun x l t => l = false ∨ (l = true ∧ x < t)⟩

/-- Possibility `x` on mark `2x`, and also on `2x + 1` once `x < t`: every condition but A and
C. -/
abbrev accCA : System := ⟨ℕ, ℕ, fun x l t => l = 2 * x ∨ (l = 2 * x + 1 ∧ x < t)⟩

theorem altSR_holds : ∀ d, d ≠ Cond.R → d ≠ Cond.S → Holds d altSR := by
  intro d h1 h2
  cases d
  · exact ⟨0, 1, by decide⟩
  · exact absurd rfl h1
  · exact ⟨0, fun _ _ => ⟨[false, true], fun _ l _ => by cases l <;> simp⟩⟩
  · exact ⟨0, fun _ _ _ _ _ h h' => h.trans h'.symm⟩
  · exact ⟨0, fun _ _ _ => ⟨_, rfl⟩⟩
  · exact absurd rfl h2

theorem altSA_holds : ∀ d, d ≠ Cond.A → d ≠ Cond.S → Holds d altSA := by
  intro d h1 h2
  cases d
  · exact ⟨0, 1, by decide⟩
  · exact ⟨0, fun t _ (x y : ℕ) (l : ℕ) h h' => by
      have e1 : l = 2 * x + t % 2 := h
      have e2 : l = 2 * y + t % 2 := h'
      show @Eq ℕ x y
      omega⟩
  · exact absurd rfl h1
  · exact ⟨0, fun _ _ _ _ _ h h' => h.trans h'.symm⟩
  · exact ⟨0, fun _ _ _ => ⟨_, rfl⟩⟩
  · exact absurd rfl h2

theorem accCR_holds : ∀ d, d ≠ Cond.R → d ≠ Cond.C → Holds d accCR := by
  intro d h1 h2
  cases d
  · exact ⟨0, 1, by decide⟩
  · exact absurd rfl h1
  · exact ⟨0, fun _ _ => ⟨[false, true], fun _ l _ => by cases l <;> simp⟩⟩
  · exact absurd rfl h2
  · exact ⟨0, fun _ _ _ => ⟨false, Or.inl rfl⟩⟩
  · exact ⟨0, fun _ _ x l h => by
      rcases h with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, by omega⟩⟩

theorem accCA_holds : ∀ d, d ≠ Cond.A → d ≠ Cond.C → Holds d accCA := by
  intro d h1 h2
  cases d
  · exact ⟨0, 1, by decide⟩
  · exact ⟨0, fun t _ (x y : ℕ) (l : ℕ) h h' => by
      have e1 : l = 2 * x ∨ (l = 2 * x + 1 ∧ x < t) := h
      have e2 : l = 2 * y ∨ (l = 2 * y + 1 ∧ y < t) := h'
      show @Eq ℕ x y
      omega⟩
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact ⟨0, fun _ _ x => ⟨2 * x, Or.inl rfl⟩⟩
  · exact ⟨0, fun _ _ x l h => by
      rcases h with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, by omega⟩⟩

theorem altSR_moving : ¬ EventuallyStatic altSR := by
  rintro ⟨N, hN⟩
  have h1 := hN 0 (decide (N % 2 = 0)) N le_rfl
  have h2 := hN 0 (decide (N % 2 = 0)) (N + 1) (by omega)
  have : ¬ (decide (N % 2 = 0) = decide ((N + 1) % 2 = 0)) := by
    rcases Nat.mod_two_eq_zero_or_one N with h | h <;> simp [h, Nat.succ_mod_two_eq_zero_iff]
  exact this ((h2.2 rfl))

theorem altSA_moving : ¬ EventuallyStatic altSA := by
  rintro ⟨N, hN⟩
  have h := (hN 0 (N % 2) (N + 1) (by omega)).2 (by simp)
  simp only at h
  omega

theorem accCR_moving : ¬ EventuallyStatic accCR := by
  rintro ⟨N, hN⟩
  have h := (hN N true (N + 1) (by omega)).1 (Or.inr ⟨rfl, by omega⟩)
  rcases h with h | ⟨-, h⟩
  · exact absurd h (by decide)
  · omega

theorem accCA_moving : ¬ EventuallyStatic accCA := by
  rintro ⟨N, hN⟩
  have h := (hN N (2 * N + 1) (N + 1) (by omega)).1 (Or.inr ⟨rfl, by omega⟩)
  rcases h with h | ⟨-, h⟩ <;> omega

/-- **Moving infinite models are permitted exactly when neither stasis nor finiteness is
guaranteed.** -/
theorem moving_infinite_iff (T : Finset Cond) :
    (∃ s, SatSet T s ∧ ¬ EventuallyStatic s ∧ Infinite s.Ω) ↔
      ¬ (Cond.S ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T) ∧ ¬ (Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.F ∈ T) := by
  constructor
  · rintro ⟨s, hs, hmov, hinf⟩
    exact ⟨fun h => hmov ((static_iff T).2 h s hs),
      fun h => not_finite_iff_infinite.2 hinf ((finite_iff T).2 h s hs)⟩
  · rintro ⟨hSCF, hRAF⟩
    have hinfN : Infinite ℕ := inferInstance
    by_cases hF : Cond.F ∈ T
    · have hSC : Cond.S ∉ T ∨ Cond.C ∉ T := by
        by_contra h; push Not at h; exact hSCF ⟨h.1, h.2, hF⟩
      have hRA : Cond.R ∉ T ∨ Cond.A ∉ T := by
        by_contra h; push Not at h; exact hRAF ⟨h.1, h.2, hF⟩
      rcases hSC with hS | hC <;> rcases hRA with hR | hA
      · exact ⟨altSR, fun d hd => altSR_holds d (fun e => hR (e ▸ hd)) (fun e => hS (e ▸ hd)),
          altSR_moving, hinfN⟩
      · exact ⟨altSA, fun d hd => altSA_holds d (fun e => hA (e ▸ hd)) (fun e => hS (e ▸ hd)),
          altSA_moving, hinfN⟩
      · exact ⟨accCR, fun d hd => accCR_holds d (fun e => hR (e ▸ hd)) (fun e => hC (e ▸ hd)),
          accCR_moving, hinfN⟩
      · exact ⟨accCA, fun d hd => accCA_holds d (fun e => hA (e ▸ hd)) (fun e => hC (e ▸ hd)),
          accCA_moving, hinfN⟩
    · exact ⟨growing, satSet_of_all_but growing_all_but_F hF, growing_not_static, hinfN⟩

/-- The five patterns of permitted kinds, counted over the 64 subsets: all four kinds (42); all
but moving finite (8); static finite and moving finite only (6); static finite and static
infinite only (6); static finite only (2). -/
theorem kind_pattern_counts :
    (Finset.univ.filter fun T : Finset Cond =>
        ¬ (Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.F ∈ T) ∧ ¬ (Cond.S ∈ T ∧ Cond.C ∈ T)).card = 42 ∧
    (Finset.univ.filter fun T : Finset Cond =>
        (Cond.S ∈ T ∧ Cond.C ∈ T) ∧ Cond.F ∉ T).card = 8 ∧
    (Finset.univ.filter fun T : Finset Cond =>
        (Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.F ∈ T) ∧ ¬ (Cond.S ∈ T ∧ Cond.C ∈ T)).card = 6 ∧
    (Finset.univ.filter fun T : Finset Cond =>
        (Cond.S ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T) ∧ ¬ (Cond.R ∈ T ∧ Cond.A ∈ T)).card = 6 ∧
    (Finset.univ.filter fun T : Finset Cond =>
        Cond.S ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T ∧ Cond.R ∈ T ∧ Cond.A ∈ T).card = 2 := by
  decide

/-! ## How many universes: rulesets are not outcomes

Two systems are the same universe when a bijection of possibilities and a bijection of marks
carry one registration onto the other at every replay (`NullAndO.Iso`). Under that reading the
count is not a finite number for any configuration, and not bounded at all. -/

theorem canon_all (n : ℕ) (hn : 2 ≤ n) : ∀ c, Holds c (canon n) := by
  obtain ⟨hO, hR, hA, hC, -, hS⟩ := PBirth_canon n hn
  intro c
  cases c
  · exact hO
  · exact ev_of_always hR
  · exact ev_of_always hA
  · exact ev_of_always hC
  · exact ⟨0, fun _ _ x => ⟨x, rfl⟩⟩
  · exact ev_of_always hS

/-- **Every configuration has infinitely many distinct universes**, even the two that guarantee
both stasis and finiteness: `canon (k + 2)` for each `k`, pairwise not isomorphic. -/
theorem infinitely_many_universes (T : Finset Cond) :
    ∃ f : ℕ → System, (∀ k, SatSet T (f k)) ∧
      ∀ i j, Nonempty (ToE.NullAndO.Iso (f i) (f j)) → i = j := by
  refine ⟨fun k => canon (k + 2), fun k c _ => canon_all (k + 2) (by omega) c, ?_⟩
  rintro i j ⟨e⟩
  have := Fintype.card_congr e.eΩ
  simp at this
  exact this

/-- A system that registers every element of `K` once, at replay 0, and then behaves as
`canon 2`. -/
abbrev big (K : Type) : System :=
  ⟨Bool, Bool ⊕ K, fun x l t =>
    if t = 0 then l = Sum.inl x ∨ (x = false ∧ l.isRight) else l = Sum.inl x⟩

theorem big_all (K : Type) : ∀ c, Holds c (big K) := by
  intro c
  cases c
  · exact ⟨false, true, Bool.false_ne_true⟩
  · refine ⟨1, fun t ht x y l h h' => ?_⟩
    simp only [show t ≠ 0 by omega, ite_false] at h h'
    exact Sum.inl_injective (h.symm.trans h')
  · refine ⟨1, fun t ht => ⟨[Sum.inl false, Sum.inl true], fun x l h => ?_⟩⟩
    simp only [show t ≠ 0 by omega, ite_false] at h
    subst h
    cases x <;> simp
  · refine ⟨1, fun t ht x l m h h' => ?_⟩
    simp only [show t ≠ 0 by omega, ite_false] at h h'
    exact h.trans h'.symm
  · refine ⟨1, fun t ht x => ⟨Sum.inl x, ?_⟩⟩
    simp [show t ≠ 0 by omega]
  · refine ⟨1, fun t ht x l h => ?_⟩
    simp only [show t ≠ 0 by omega, show t + 1 ≠ 0 by omega, ite_false] at h ⊢
    exact h

/-- **No bound on the size of a universe within `Type`, in any configuration.** For every `K : Type`,
every subset has a model whose registered marks include a copy of `K`. The difference lies in
what happens before the conditions take hold: the eventual reading leaves early replays free.
So no cardinal of `Type` bounds the universes of a configuration up to `Iso`. The stronger claim
that no cardinal count exists at all depends on universe levels and is not made here. -/
theorem unbounded_universes (T : Finset Cond) (K : Type) :
    ∃ s, SatSet T s ∧ ∃ f : K → s.Λ, Function.Injective f ∧ ∀ k, ∃ x t, s.reg x (f k) t :=
  ⟨big K, fun c _ => big_all K c, Sum.inr, Sum.inr_injective,
    fun _ => ⟨false, 0, by simp⟩⟩

/-! ## Eventual behaviour of the six (GCPU-09)

Two identifications of universes. Identical histories: `NullAndO.Iso`, registration matched at
every replay. Identical eventual behaviour: `EvIso`, matched from some replay on each side,
keeping the whole possibility space, all marks used from that replay on, and the registration
at every later replay; marks never used from that replay on are dropped. -/

/-- The marks used at or after replay `N`. -/
def usedFrom (s : System) (N : ℕ) : Type := {l : s.Λ // ∃ x t, N ≤ t ∧ s.reg x l t}

/-- `s` from replay `N` and `s'` from replay `N'` are the same system: a bijection of all
possibilities (registered or not), a bijection of the marks used from then on, and registration
matched at every later replay. -/
structure EvIsoAt (s s' : System) (N N' : ℕ) where
  eΩ : s.Ω ≃ s'.Ω
  eΛ : usedFrom s N ≃ usedFrom s' N'
  reg_iff : ∀ x (l : usedFrom s N) t, s.reg x l.1 (N + t) ↔ s'.reg (eΩ x) (eΛ l).1 (N' + t)

/-- Identical eventual behaviour: equal futures up to relabelling and a shift of the start. -/
def EvEquiv (s s' : System) : Prop := ∃ N N', Nonempty (EvIsoAt s s' N N')

/-- Identical histories: equal registration at every replay up to relabelling. -/
def HistEquiv (s s' : System) : Prop := Nonempty (ToE.NullAndO.Iso s s')

/-- A mark used from replay `M` on is used from any earlier replay `N` on. -/
def usedFrom.mono {s : System} {N M : ℕ} (h : N ≤ M) (l : usedFrom s M) : usedFrom s N :=
  ⟨l.1, by obtain ⟨x, t, ht, hr⟩ := l.2; exact ⟨x, t, by omega, hr⟩⟩

namespace EvIsoAt

variable {s s' s'' : System} {N N' K : ℕ}

def refl (s : System) (N : ℕ) : EvIsoAt s s N N :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ => Iff.rfl⟩

def symm (e : EvIsoAt s s' N N') : EvIsoAt s' s N' N where
  eΩ := e.eΩ.symm
  eΛ := e.eΛ.symm
  reg_iff x l t := by
    have := e.reg_iff (e.eΩ.symm x) (e.eΛ.symm l) t
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact this.symm

def comp (a : EvIsoAt s s' N N') (b : EvIsoAt s' s'' N' K) : EvIsoAt s s'' N K where
  eΩ := a.eΩ.trans b.eΩ
  eΛ := a.eΛ.trans b.eΛ
  reg_iff x l t := (a.reg_iff x l t).trans (b.reg_iff (a.eΩ x) (a.eΛ l) t)

theorem fwd (e : EvIsoAt s s' N N') (k : ℕ) (l : usedFrom s (N + k)) :
    ∃ x t, N' + k ≤ t ∧ s'.reg x (e.eΛ (usedFrom.mono (by omega) l)).1 t := by
  obtain ⟨x, t, ht, hr⟩ := l.2
  refine ⟨e.eΩ x, N' + (t - N), by omega, ?_⟩
  have := (e.reg_iff x (usedFrom.mono (by omega) l) (t - N)).1
  exact this (by rw [show N + (t - N) = t by omega]; exact hr)

/-- Starting both sides `k` replays later. -/
def shift (e : EvIsoAt s s' N N') (k : ℕ) : EvIsoAt s s' (N + k) (N' + k) where
  eΩ := e.eΩ
  eΛ :=
    { toFun := fun l => ⟨_, e.fwd k l⟩
      invFun := fun l => ⟨_, e.symm.fwd k l⟩
      left_inv := fun l => by
        apply Subtype.ext
        change (e.eΛ.symm (usedFrom.mono _ ⟨(e.eΛ (usedFrom.mono _ l)).1, _⟩)).1 = l.1
        have : (usedFrom.mono (by omega) ⟨(e.eΛ (usedFrom.mono (by omega) l)).1, e.fwd k l⟩ :
            usedFrom s' N') = e.eΛ (usedFrom.mono (by omega) l) := Subtype.ext rfl
        rw [this, Equiv.symm_apply_apply]
        rfl
      right_inv := fun l => by
        apply Subtype.ext
        change (e.eΛ (usedFrom.mono _ ⟨(e.eΛ.symm (usedFrom.mono _ l)).1, _⟩)).1 = l.1
        have : (usedFrom.mono (by omega) ⟨(e.eΛ.symm (usedFrom.mono (by omega) l)).1,
            e.symm.fwd k l⟩ : usedFrom s N) = e.eΛ.symm (usedFrom.mono (by omega) l) :=
          Subtype.ext rfl
        rw [this, Equiv.apply_symm_apply]
        rfl }
  reg_iff x l t := by
    have := e.reg_iff x (usedFrom.mono (by omega) l) (k + t)
    rw [← Nat.add_assoc, ← Nat.add_assoc] at this
    exact this

end EvIsoAt

/-- **Eventual equivalence is an equivalence relation**, so its classes are well defined. -/
theorem evEquiv_equivalence : Equivalence EvEquiv where
  refl s := ⟨0, 0, ⟨EvIsoAt.refl s 0⟩⟩
  symm := fun ⟨N, N', ⟨e⟩⟩ => ⟨N', N, ⟨e.symm⟩⟩
  trans := @fun _ s' s'' ⟨N1, N1', ⟨a⟩⟩ ⟨N2, N2', ⟨b⟩⟩ => by
    have b' : EvIsoAt s' s'' (N1' + N2) (N2' + N1') := by
      rw [Nat.add_comm N1' N2]; exact b.shift N1'
    exact ⟨N1 + N2, N2' + N1', ⟨(a.shift N2).comp b'⟩⟩

/-- Identical histories imply identical eventual behaviour. -/
theorem evEquiv_of_hist {s s' : System} (h : HistEquiv s s') : EvEquiv s s' := by
  obtain ⟨e⟩ := h
  refine ⟨0, 0, ⟨e.eΩ, ?_, fun x l t => ?_⟩⟩
  · exact
      { toFun := fun l => ⟨e.eΛ l.1, by
          obtain ⟨x, t, ht, hr⟩ := l.2; exact ⟨e.eΩ x, t, ht, (e.reg_iff x l.1 t).1 hr⟩⟩
        invFun := fun l => ⟨e.eΛ.symm l.1, by
          obtain ⟨x, t, ht, hr⟩ := l.2
          refine ⟨e.eΩ.symm x, t, ht, (e.reg_iff _ _ t).2 ?_⟩
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hr⟩
        left_inv := fun l => Subtype.ext (e.eΛ.symm_apply_apply l.1)
        right_inv := fun l => Subtype.ext (e.eΛ.apply_symm_apply l.1) }
  · exact e.reg_iff x l.1 (0 + t)

theorem finite_of_P {s : System} (h : P s) : Finite s.Ω :=
  (finite_iff Finset.univ).2 ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _⟩ s
    ((satSet_univ_iff_P s).2 h)

theorem two_le_card_of_O {s : System} [Finite s.Ω] (h : CondO s) : 2 ≤ Nat.card s.Ω := by
  obtain ⟨a, b, hab⟩ := h
  have : Nontrivial s.Ω := ⟨⟨a, b, hab⟩⟩
  exact Finite.one_lt_card_iff_nontrivial.2 this

theorem two_le_card_of_P {s : System} (h : P s) : 2 ≤ Nat.card s.Ω := by
  have := finite_of_P h
  exact two_le_card_of_O h.1

/-- Under eventual S, C, F and R the registration settles into one mark per possibility, the marks
of different possibilities different. -/
theorem settle {s : System} (hS : Eventually (SAt s)) (hC : Eventually (CAt s))
    (hF : Eventually (FAt s)) (hR : Eventually (RAt s)) :
    ∃ N, ∃ κ : s.Ω → s.Λ, (∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x) ∧
      ∀ x y, κ x = κ y → x = y := by
  obtain ⟨N1, h1⟩ := hS
  obtain ⟨N2, h2⟩ := hC
  obtain ⟨N3, h3⟩ := hF
  obtain ⟨N4, h4⟩ := hR
  have hFN : ∀ x, ∃ l, s.reg x l (N1 + N2 + N3 + N4) := h3 _ (by omega)
  choose κ hκ using hFN
  have hκt : ∀ t, N1 + N2 + N3 + N4 ≤ t → ∀ x, s.reg x (κ x) t := fun t ht x =>
    persist (N := N1) h1 (by omega) ht (hκ x)
  refine ⟨N1 + N2 + N3 + N4, κ, fun t ht x l => ⟨fun hr => ?_, fun hl => ?_⟩, fun x y hxy => ?_⟩
  · exact h2 t (by omega) x l (κ x) hr (hκt t ht x)
  · subst hl; exact hκt t ht x
  · exact h4 _ (by omega) x y (κ x) (hκ x) (hxy ▸ hκ y)

/-- Under the settled registration `κ` from replay `N`, the marks used from `N` on are exactly
the marks `κ x`, one for each possibility. -/
noncomputable def settledEquiv {s : System} {N : ℕ} {κ : s.Ω → s.Λ}
    (hN : ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x) (hinj : ∀ x y, κ x = κ y → x = y) :
    s.Ω ≃ usedFrom s N :=
  Equiv.ofBijective (fun x => ⟨κ x, x, N, le_rfl, (hN N le_rfl x (κ x)).2 rfl⟩)
    ⟨fun x y h => hinj x y (congrArg Subtype.val h), fun ⟨l, x, t, ht, hr⟩ =>
      ⟨x, Subtype.ext ((hN t ht x l).1 hr).symm⟩⟩

theorem settledEquiv_val {s : System} {N : ℕ} {κ : s.Ω → s.Λ}
    (hN : ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x) (hinj : ∀ x y, κ x = κ y → x = y)
    (x : s.Ω) : (settledEquiv hN hinj x).1 = κ x := rfl

/-- Two settled systems with equally many possibilities have identical eventual behaviour. -/
theorem evEquiv_of_settled {s s' : System} {N N' : ℕ} {κ : s.Ω → s.Λ} {κ' : s'.Ω → s'.Λ}
    (hN : ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x) (hinj : ∀ x y, κ x = κ y → x = y)
    (hN' : ∀ t, N' ≤ t → ∀ x l, s'.reg x l t ↔ l = κ' x) (hinj' : ∀ x y, κ' x = κ' y → x = y)
    (eΩ : s.Ω ≃ s'.Ω) : EvEquiv s s' := by
  let g := settledEquiv hN hinj
  let g' := settledEquiv hN' hinj'
  refine ⟨N, N', ⟨eΩ, g.symm.trans (eΩ.trans g'), fun x l t => ?_⟩⟩
  rw [hN (N + t) (by omega), hN' (N' + t) (by omega)]
  simp only [Equiv.trans_apply]
  rw [settledEquiv_val hN' hinj']
  constructor
  · intro hl
    have : g.symm l = x := by
      apply g.injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext hl
    rw [this]
  · intro hl
    have h1 : g.symm l = x := eΩ.injective (hinj' _ _ hl)
    rw [← h1]
    exact (settledEquiv_val hN hinj (g.symm l)).symm.trans
      (congrArg Subtype.val (Equiv.apply_symm_apply g l)) |>.symm

/-- **The settled configurations.** If `T` contains R, A, C, F and S, two models of `T` have
identical eventual behaviour exactly when they have the same (finite) number of possibilities. -/
theorem settled_evEquiv_iff {T : Finset Cond} (hR : Cond.R ∈ T) (hA : Cond.A ∈ T)
    (hC : Cond.C ∈ T) (hF : Cond.F ∈ T) (hS : Cond.S ∈ T) {s s' : System} (hs : SatSet T s)
    (hs' : SatSet T s') : EvEquiv s s' ↔ Nat.card s.Ω = Nat.card s'.Ω := by
  have := (finite_iff T).2 ⟨hR, hA, hF⟩ s hs
  have := (finite_iff T).2 ⟨hR, hA, hF⟩ s' hs'
  constructor
  · rintro ⟨N, N', ⟨e⟩⟩
    exact Nat.card_congr e.eΩ
  · intro hcard
    obtain ⟨eΩ⟩ := Finite.card_eq.1 hcard
    obtain ⟨N, κ, hN, hinj⟩ := settle (hs _ hS) (hs _ hC) (hs _ hF) (hs _ hR)
    obtain ⟨N', κ', hN', hinj'⟩ := settle (hs' _ hS) (hs' _ hC) (hs' _ hF) (hs' _ hR)
    exact evEquiv_of_settled hN hinj hN' hinj' eΩ

/-- **The eventual universes of the six are classified by one number.** -/
theorem six_evEquiv_iff {s s' : System} (h : P s) (h' : P s') :
    EvEquiv s s' ↔ Nat.card s.Ω = Nat.card s'.Ω :=
  settled_evEquiv_iff (T := Finset.univ) (Finset.mem_univ _) (Finset.mem_univ _)
    (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) ((satSet_univ_iff_P s).2 h)
    ((satSet_univ_iff_P s').2 h')

/-- **Exactly countably many eventual universes for the six, indexed by `n ≥ 2`.** -/
theorem six_eventual_classes :
    (∀ s s', P s → P s' → (EvEquiv s s' ↔ Nat.card s.Ω = Nat.card s'.Ω)) ∧
    (∀ s, P s → 2 ≤ Nat.card s.Ω) ∧
    (∀ n, 2 ≤ n → ∃ s, P s ∧ Nat.card s.Ω = n) :=
  ⟨fun _ _ h h' => six_evEquiv_iff h h', fun _ h => two_le_card_of_P h, fun n hn =>
    ⟨canon n, (satSet_univ_iff_P _).1 fun c _ => canon_all n hn c, by simp⟩⟩

/-- `canon n` satisfies R, A, C, F and S for every `n`, including 0 and 1. -/
theorem canon_RACFS (n : ℕ) : ∀ c, c ≠ Cond.O → Holds c (canon n) := by
  intro c hc
  cases c
  · exact absurd rfl hc
  · exact ⟨0, fun _ _ _ _ _ h h' => h.symm.trans h'⟩
  · exact ⟨0, fun _ _ => ⟨Finset.univ.toList, fun _ l _ => by simp⟩⟩
  · exact ⟨0, fun _ _ _ _ _ h h' => h.trans h'.symm⟩
  · exact ⟨0, fun _ _ x => ⟨x, rfl⟩⟩
  · exact ⟨0, fun _ _ _ _ h => h⟩

/-- **The six without O.** Models with R, A, C, F and S have one eventual universe for each
`n ≥ 0`. -/
theorem minusO_eventual_classes :
    let T : Finset Cond := {Cond.R, Cond.A, Cond.C, Cond.F, Cond.S}
    (∀ s s', SatSet T s → SatSet T s' → (EvEquiv s s' ↔ Nat.card s.Ω = Nat.card s'.Ω)) ∧
    (∀ n, ∃ s, SatSet T s ∧ Nat.card s.Ω = n) := by
  intro T
  refine ⟨fun s s' hs hs' => settled_evEquiv_iff (by decide) (by decide) (by decide) (by decide)
    (by decide) hs hs', fun n => ⟨canon n, fun c hc => canon_RACFS n c ?_, by simp⟩⟩
  intro h; subst h; exact absurd hc (by decide)

/-! ### The configurations that permit infinite models -/

/-- Every possibility on one mark: every condition but R. -/
abbrev oneMark (K : Type) : System := ⟨Bool × K, Unit, fun _ _ _ => True⟩

/-- Each possibility on its own mark: every condition but A. -/
abbrev ownMark (K : Type) : System := ⟨Bool × K, Bool × K, fun x l _ => l = x⟩

/-- Nothing registered: every condition but F. -/
abbrev noMark (K : Type) : System := ⟨Bool × K, Unit, fun _ _ _ => False⟩

theorem oneMark_holds (K : Type) (k : K) : ∀ d, d ≠ Cond.R → Holds d (oneMark K) := by
  intro d hd
  cases d
  · exact ⟨(false, k), (true, k), by simp⟩
  · exact absurd rfl hd
  · exact ⟨0, fun _ _ => ⟨[()], fun _ _ _ => by simp⟩⟩
  · exact ⟨0, fun _ _ _ _ _ _ _ => rfl⟩
  · exact ⟨0, fun _ _ _ => ⟨(), trivial⟩⟩
  · exact ⟨0, fun _ _ _ _ h => h⟩

theorem ownMark_holds (K : Type) (k : K) : ∀ d, d ≠ Cond.A → Holds d (ownMark K) := by
  intro d hd
  cases d
  · exact ⟨(false, k), (true, k), by simp⟩
  · exact ⟨0, fun _ _ _ _ _ h h' => h.symm.trans h'⟩
  · exact absurd rfl hd
  · exact ⟨0, fun _ _ _ _ _ h h' => h.trans h'.symm⟩
  · exact ⟨0, fun _ _ x => ⟨x, rfl⟩⟩
  · exact ⟨0, fun _ _ _ _ h => h⟩

theorem noMark_holds (K : Type) (k : K) : ∀ d, d ≠ Cond.F → Holds d (noMark K) := by
  intro d hd
  cases d
  · exact ⟨(false, k), (true, k), by simp⟩
  · exact ⟨0, fun _ _ _ _ _ h => h.elim⟩
  · exact ⟨0, fun _ _ => ⟨[], fun _ _ h => h.elim⟩⟩
  · exact ⟨0, fun _ _ _ _ _ h => h.elim⟩
  · exact absurd rfl hd
  · exact ⟨0, fun _ _ _ _ h => h.elim⟩

/-- **Uncountably many eventual universes when infinite models are permitted.** If `T` lacks one
of R, A, F, then for every countable family of systems `f`, some model of `T` has eventual
behaviour different from every member: its possibility space is too large (Cantor). So no
countable list of eventual universes is complete. (Within `Type`.) -/
theorem not_countable_classes (T : Finset Cond) (h : ¬ (Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.F ∈ T))
    {K : Type} (f : K → System) : ∃ s, SatSet T s ∧ ∀ n, ¬ EvEquiv s (f n) := by
  let α := Σ n, (f n).Ω
  have key : ∀ s : System, s.Ω = (Bool × Set α) → ∀ n, ¬ EvEquiv s (f n) := by
    intro s hΩ n ⟨N, N', ⟨e⟩⟩
    let g : Set α → α := fun S => ⟨n, e.eΩ (cast hΩ.symm (false, S))⟩
    refine Function.cantor_injective g fun S S' hSS => ?_
    have h1 : e.eΩ (cast hΩ.symm (false, S)) = e.eΩ (cast hΩ.symm (false, S')) :=
      eq_of_heq (Sigma.mk.inj hSS).2
    have h2 := e.eΩ.injective h1
    have h3 : ((false, S) : Bool × Set α) = (false, S') := (cast_inj _).1 h2
    exact (Prod.mk.inj h3).2
  by_cases hR : Cond.R ∈ T
  · by_cases hA : Cond.A ∈ T
    · have hF : Cond.F ∉ T := fun hF => h ⟨hR, hA, hF⟩
      exact ⟨noMark (Set α), satSet_of_all_but (noMark_holds _ ∅) hF, key _ rfl⟩
    · exact ⟨ownMark (Set α), satSet_of_all_but (ownMark_holds _ ∅) hA, key _ rfl⟩
  · exact ⟨oneMark (Set α), satSet_of_all_but (oneMark_holds _ ∅) hR, key _ rfl⟩

/-! ### The configurations that guarantee finiteness but not stasis -/

/-- A replay where some possibility gains a mark it did not have. -/
def Grows (s : System) (t : ℕ) : Prop := ∃ x l, s.reg x l (t + 1) ∧ ¬ s.reg x l t

theorem EvIsoAt.grows {s s' : System} {N N' : ℕ} (e : EvIsoAt s s' N N') (t : ℕ) :
    Grows s (N + t) → Grows s' (N' + t) := by
  rintro ⟨x, l, h1, h2⟩
  let lu : usedFrom s N := ⟨l, x, N + t + 1, by omega, h1⟩
  exact ⟨e.eΩ x, (e.eΛ lu).1, (e.reg_iff x lu (t + 1)).1 h1,
    fun h => h2 ((e.reg_iff x lu t).2 h)⟩

/-- In a family whose growth replays spell out the sequence `b`, eventually equivalent members
have sequences equal after a shift. -/
theorem seq_of_evEquiv {m : (ℕ → Bool) → System} (hm : ∀ b t, Grows (m b) t ↔ b t = true)
    {b b' : ℕ → Bool} (h : EvEquiv (m b) (m b')) : ∃ N N', ∀ t, b' (N' + t) = b (N + t) := by
  obtain ⟨N, N', ⟨e⟩⟩ := h
  refine ⟨N, N', fun t => Bool.eq_iff_iff.2 ?_⟩
  rw [← hm, ← hm]
  exact ⟨e.symm.grows t, e.grows t⟩

/-- Each class meets such a family in countably many members. -/
theorem countable_class {m : (ℕ → Bool) → System} (hm : ∀ b t, Grows (m b) t ↔ b t = true)
    (b : ℕ → Bool) : {b' | EvEquiv (m b) (m b')}.Countable := by
  refine (Set.countable_range fun q : ℕ × ℕ × Finset ℕ => fun t =>
    if t < q.2.1 then decide (t ∈ q.2.2) else b (q.1 + (t - q.2.1))).mono ?_
  intro b' hb'
  obtain ⟨N, N', hNN⟩ := seq_of_evEquiv hm hb'
  refine ⟨(N, N', (Finset.range N').filter fun t => b' t = true), funext fun t => ?_⟩
  by_cases ht : t < N'
  · simp only [ht, ite_true, Finset.mem_filter, Finset.mem_range, true_and]
    cases b' t <;> simp
  · simp only [ht, ite_false]
    rw [← hNN]
    congr 1
    omega

theorem not_countable_seq : ¬ Countable (ℕ → Bool) := fun _ => by
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg fun n => !(g n n)
  exact Bool.not_ne_self _ (congrFun hn n).symm

/-- Each class meets such a family in countably many members. -/
theorem meets_countable {m : (ℕ → Bool) → System} (hm : ∀ b t, Grows (m b) t ↔ b t = true)
    (s' : System) : {b | EvEquiv (m b) s'}.Countable := by
  by_cases hne : ∃ b0, EvEquiv (m b0) s'
  · obtain ⟨b0, h0⟩ := hne
    refine (countable_class hm b0).mono fun b hb => ?_
    exact evEquiv_equivalence.trans h0 (evEquiv_equivalence.symm hb)
  · convert Set.countable_empty
    ext b
    exact ⟨fun hb => hne ⟨b, hb⟩, fun hb => hb.elim⟩

/-- A family of models indexed by every sequence meets uncountably many classes. -/
theorem family_not_countable {m : (ℕ → Bool) → System}
    (hm : ∀ b t, Grows (m b) t ↔ b t = true) (f : ℕ → System) :
    ∃ b, ∀ n, ¬ EvEquiv (m b) (f n) := by
  have hc : ∀ n, {b | EvEquiv (m b) (f n)}.Countable := fun n => meets_countable hm (f n)
  by_contra hall
  push Not at hall
  apply not_countable_seq
  rw [← Set.countable_univ_iff]
  refine (Set.countable_iUnion hc).mono fun b _ => ?_
  obtain ⟨n, hn⟩ := hall b
  exact Set.mem_iUnion.2 ⟨n, hn⟩

/-- Parity of the growth replays so far. -/
def par (b : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | t + 1 => xor (par b t) (b t)

/-- Count of the growth replays so far. -/
def cnt (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => cnt b t + if b t then 1 else 0

/-- Two possibilities swap their two marks at the replays where `b` is true: every condition
but S. -/
abbrev swapping (b : ℕ → Bool) : System := ⟨Bool, Bool, fun x l t => l = xor x (par b t)⟩

/-- Two possibilities each gain a new mark at the replays where `b` is true: every condition
but C. -/
abbrev gaining (b : ℕ → Bool) : System :=
  ⟨Bool, ℕ × Bool, fun x l t => l.2 = x ∧ l.1 ≤ cnt b t⟩

theorem swapping_grows (b : ℕ → Bool) (t : ℕ) : Grows (swapping b) t ↔ b t = true := by
  constructor
  · rintro ⟨x, l, h1, h2⟩
    by_contra hb
    have hb' : b t = false := by simpa using hb
    apply h2
    change l = xor x (par b t)
    have : par b (t + 1) = par b t := by simp [par, hb']
    rw [← this]; exact h1
  · intro hb
    refine ⟨false, par b (t + 1), by simp, ?_⟩
    change ¬ par b (t + 1) = xor false (par b t)
    simp [par, hb]

theorem gaining_grows (b : ℕ → Bool) (t : ℕ) : Grows (gaining b) t ↔ b t = true := by
  constructor
  · rintro ⟨x, l, ⟨h1, h1'⟩, h2⟩
    by_contra hb
    have hb' : b t = false := by simpa using hb
    have : cnt b (t + 1) = cnt b t := by simp [cnt, hb']
    exact h2 ⟨h1, this ▸ h1'⟩
  · intro hb
    refine ⟨false, (cnt b (t + 1), false), ⟨rfl, le_rfl⟩, fun h => ?_⟩
    have : cnt b (t + 1) = cnt b t + 1 := by simp [cnt, hb]
    have := h.2
    simp only at this
    omega

theorem swapping_holds (b : ℕ → Bool) : ∀ d, d ≠ Cond.S → Holds d (swapping b) := by
  intro d hd
  cases d
  · exact ⟨false, true, Bool.false_ne_true⟩
  · refine ⟨0, fun t _ x y l h h' => ?_⟩
    change l = xor x (par b t) at h
    change l = xor y (par b t) at h'
    rw [h] at h'
    revert h'
    generalize par b t = q
    cases x <;> cases y <;> cases q <;> simp
  · exact ⟨0, fun _ _ => ⟨[false, true], fun _ l _ => by cases l <;> simp⟩⟩
  · exact ⟨0, fun _ _ _ _ _ h h' => h.trans h'.symm⟩
  · exact ⟨0, fun _ _ x => ⟨_, rfl⟩⟩
  · exact absurd rfl hd

theorem cnt_le_succ (b : ℕ → Bool) (t : ℕ) : cnt b t ≤ cnt b (t + 1) :=
  Nat.le_add_right _ _

theorem gaining_holds (b : ℕ → Bool) : ∀ d, d ≠ Cond.C → Holds d (gaining b) := by
  intro d hd
  cases d
  · exact ⟨false, true, Bool.false_ne_true⟩
  · exact ⟨0, fun _ _ _ _ _ h h' => h.1.symm.trans h'.1⟩
  · refine ⟨0, fun t _ => ⟨((Finset.range (cnt b t + 1)) ×ˢ (Finset.univ : Finset Bool)).toList,
      fun _ l h => ?_⟩⟩
    simp only [Finset.mem_toList, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    have := h.2
    omega
  · exact absurd rfl hd
  · exact ⟨0, fun _ _ x => ⟨(0, x), rfl, Nat.zero_le _⟩⟩
  · exact ⟨0, fun t _ _ _ h => ⟨h.1, h.2.trans (cnt_le_succ b t)⟩⟩

/-- **Uncountably many eventual universes when finiteness is guaranteed but stasis is not.** If
`T` lacks S or C, no countable family of systems meets every eventual class of models of `T`,
even though every model of `T` with R, A, F has finitely many possibilities. The variety is in
the dynamics: which replays change the registration. -/
theorem not_countable_classes_moving (T : Finset Cond) (h : ¬ (Cond.S ∈ T ∧ Cond.C ∈ T))
    (f : ℕ → System) : ∃ s, SatSet T s ∧ ∀ n, ¬ EvEquiv s (f n) := by
  by_cases hS : Cond.S ∈ T
  · have hC : Cond.C ∉ T := fun hC => h ⟨hS, hC⟩
    obtain ⟨b, hb⟩ := family_not_countable (gaining_grows) f
    exact ⟨gaining b, satSet_of_all_but (gaining_holds b) hC, hb⟩
  · obtain ⟨b, hb⟩ := family_not_countable (swapping_grows) f
    exact ⟨swapping b, satSet_of_all_but (swapping_holds b) hS, hb⟩

/-- **The eventual classification across all 64 configurations.** Countably many classes
(by the number of possibilities) exactly for the 2 subsets containing R, A, C, F and S; for the
other 62, no countable family of systems meets every class. -/
theorem countable_classes_iff (T : Finset Cond) :
    (Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T ∧ Cond.S ∈ T →
      ∀ s s', SatSet T s → SatSet T s' → (EvEquiv s s' ↔ Nat.card s.Ω = Nat.card s'.Ω)) ∧
    (¬ (Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T ∧ Cond.S ∈ T) →
      ∀ f : ℕ → System, ∃ s, SatSet T s ∧ ∀ n, ¬ EvEquiv s (f n)) := by
  refine ⟨fun ⟨hR, hA, hC, hF, hS⟩ _ _ hs hs' => settled_evEquiv_iff hR hA hC hF hS hs hs',
    fun h f => ?_⟩
  by_cases hRAF : Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.F ∈ T
  · exact not_countable_classes_moving T (fun ⟨hS, hC⟩ =>
      h ⟨hRAF.1, hRAF.2.1, hC, hRAF.2.2, hS⟩) f
  · exact not_countable_classes T hRAF f

/-! ### How many eventual universes, exactly -/

open Cardinal in
theorem mk_seq : #(ℕ → Bool) = 𝔠 := by
  rw [← power_def, mk_bool, mk_nat, two_power_aleph0]

open Cardinal in
/-- Any family meeting every class of such a family of models has at least continuum many
members. -/
theorem continuum_le_of_cover {m : (ℕ → Bool) → System} (hm : ∀ b t, Grows (m b) t ↔ b t = true)
    {K : Type} (f : K → System) (hcov : ∀ b, ∃ k, EvEquiv (m b) (f k)) : 𝔠 ≤ #K := by
  choose g hg using hcov
  have hfib : ∀ k, #(g ⁻¹' {k}) ≤ ℵ₀ := fun k =>
    mk_le_aleph0_iff.2 ((meets_countable hm (f k)).mono fun b hb => by
      have : g b = k := hb
      exact this ▸ hg b).to_subtype
  have h1 := mk_le_mk_mul_of_mk_preimage_le g hfib
  rw [mk_seq] at h1
  by_contra hlt
  push Not at hlt
  exact absurd h1 (not_le.2 (mul_lt_of_lt aleph0_le_continuum hlt aleph0_lt_continuum))

/-- The marks used from a replay on, under eventual A, are countably many. -/
theorem countable_usedFrom {s : System} {N : ℕ} (hA : ∀ t, N ≤ t → AAt s t) :
    Countable (usedFrom s N) := by
  classical
  let L : ℕ → List s.Λ := fun t => if h : N ≤ t then Classical.choose (hA t h) else []
  have hS : (⋃ t, {l | l ∈ L t}).Countable :=
    Set.countable_iUnion fun t => (List.finite_toSet (L t)).countable
  have hsub : {l | ∃ x t, N ≤ t ∧ s.reg x l t} ⊆ ⋃ t, {l | l ∈ L t} := by
    rintro l ⟨x, t, ht, hr⟩
    refine Set.mem_iUnion.2 ⟨t, ?_⟩
    change l ∈ L t
    simp only [L, dif_pos ht]
    exact Classical.choose_spec (hA t ht) x l hr
  exact (hS.mono hsub).to_subtype

/-- The canonical system with possibilities `Fin n`, marks `ℕ` and registration `S`. -/
abbrev code (q : ℕ × Set (ℕ × ℕ × ℕ)) : System :=
  ⟨Fin q.1, ℕ, fun i k t => (i.val, k, t) ∈ q.2⟩

/-- **Countable data suffices.** A system with finitely many possibilities and eventual A has
identical eventual behaviour to one of the codes. -/
theorem evEquiv_code {s : System} [Finite s.Ω] (hA : Eventually (AAt s)) :
    ∃ q, EvEquiv s (code q) := by
  obtain ⟨N, hN⟩ := hA
  have := countable_usedFrom hN
  obtain ⟨enc, henc⟩ := exists_injective_nat (usedFrom s N)
  let e := Finite.equivFin s.Ω
  let S : Set (ℕ × ℕ × ℕ) := {p | ∃ (h : p.1 < Nat.card s.Ω) (l : usedFrom s N),
    enc l = p.2.1 ∧ s.reg (e.symm ⟨p.1, h⟩) l.1 (N + p.2.2)}
  have hreg : ∀ i k t, (code (Nat.card s.Ω, S)).reg i k t ↔
      ∃ l : usedFrom s N, enc l = k ∧ s.reg (e.symm i) l.1 (N + t) := by
    intro i k t
    exact ⟨fun ⟨_, l, h1, h2⟩ => ⟨l, h1, h2⟩, fun ⟨l, h1, h2⟩ => ⟨i.isLt, l, h1, h2⟩⟩
  let φ : usedFrom s N → usedFrom (code (Nat.card s.Ω, S)) 0 := fun l =>
    ⟨enc l, by
      obtain ⟨x, t, ht, hr⟩ := l.2
      refine ⟨e x, t - N, Nat.zero_le _, (hreg _ _ _).2 ⟨l, rfl, ?_⟩⟩
      rw [Equiv.symm_apply_apply, show N + (t - N) = t by omega]
      exact hr⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun l l' h => henc (congrArg Subtype.val h), fun ⟨k, i, t, _, hr⟩ => ?_⟩
    obtain ⟨l, hl, _⟩ := (hreg i k t).1 hr
    exact ⟨l, Subtype.ext hl⟩
  refine ⟨(Nat.card s.Ω, S), N, 0, ⟨e, Equiv.ofBijective φ hφ, fun x l t => ?_⟩⟩
  rw [Nat.zero_add]
  change _ ↔ (code (Nat.card s.Ω, S)).reg (e x) (enc l) t
  rw [hreg]
  constructor
  · intro h
    exact ⟨l, rfl, by rw [Equiv.symm_apply_apply]; exact h⟩
  · rintro ⟨l', hl', h⟩
    rw [Equiv.symm_apply_apply, henc hl'] at h
    exact h

open Cardinal in
theorem mk_codes : #(ℕ × Set (ℕ × ℕ × ℕ)) = 𝔠 := by
  simp [mk_set, two_power_aleph0]

open Cardinal in
/-- **Exactly continuum many eventual universes when finiteness is guaranteed but stasis is
not.** For the 6 subsets with R, A, F and without both S and C: a family of continuum many
systems meets every eventual class of models, and every family meeting every class has at
least continuum many members. -/
theorem continuum_classes (T : Finset Cond) (hR : Cond.R ∈ T) (hA : Cond.A ∈ T)
    (hF : Cond.F ∈ T) (h : ¬ (Cond.S ∈ T ∧ Cond.C ∈ T)) :
    (∀ s, SatSet T s → ∃ q, EvEquiv s (code q)) ∧ #(ℕ × Set (ℕ × ℕ × ℕ)) = 𝔠 ∧
    (∀ {K : Type} (f : K → System), (∀ s, SatSet T s → ∃ k, EvEquiv s (f k)) → 𝔠 ≤ #K) := by
  refine ⟨fun s hs => ?_, mk_codes, fun f hcov => ?_⟩
  · have := (finite_iff T).2 ⟨hR, hA, hF⟩ s hs
    exact evEquiv_code (hs _ hA)
  · by_cases hS : Cond.S ∈ T
    · have hC : Cond.C ∉ T := fun hC => h ⟨hS, hC⟩
      exact continuum_le_of_cover gaining_grows f fun b =>
        hcov _ (satSet_of_all_but (gaining_holds b) hC)
    · exact continuum_le_of_cover swapping_grows f fun b =>
        hcov _ (satSet_of_all_but (swapping_holds b) hS)

/-- **No type indexes the eventual universes when infinite models are permitted.** For the 56
subsets lacking one of R, A, F, every family of systems indexed by a type `K : Type` misses some
class. (A statement within `Type`; families indexed beyond it are not considered.) -/
theorem no_index_classes (T : Finset Cond) (h : ¬ (Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.F ∈ T))
    {K : Type} (f : K → System) : ¬ ∀ s, SatSet T s → ∃ k, EvEquiv s (f k) := fun hcov => by
  obtain ⟨s, hs, hn⟩ := not_countable_classes T h f
  obtain ⟨k, hk⟩ := hcov s hs
  exact hn k hk

/-! ### A ladder of guaranteed structure (GCPU-03) -/

/-- Eventually each possibility has exactly one mark, the same at every replay. -/
def Settled (s : System) : Prop :=
  ∃ N, ∃ κ : s.Ω → s.Λ, ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x

/-- Settled, with different possibilities on different marks. -/
def SettledInj (s : System) : Prop :=
  ∃ N, ∃ κ : s.Ω → s.Λ, (∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l = κ x) ∧
    ∀ x y, κ x = κ y → x = y

theorem static_of_settled {s : System} (h : Settled s) : EventuallyStatic s := by
  obtain ⟨N, κ, hN⟩ := h
  exact ⟨N, fun x l t ht => (hN t ht x l).trans (hN N le_rfl x l).symm⟩

theorem settled_of_SCF {s : System} (hS : Eventually (SAt s)) (hC : Eventually (CAt s))
    (hF : Eventually (FAt s)) : Settled s := by
  obtain ⟨N1, h1⟩ := hS
  obtain ⟨N2, h2⟩ := hC
  obtain ⟨N3, h3⟩ := hF
  have hFN : ∀ x, ∃ l, s.reg x l (N1 + N2 + N3) := h3 _ (by omega)
  choose κ hκ using hFN
  have hκt : ∀ t, N1 + N2 + N3 ≤ t → ∀ x, s.reg x (κ x) t := fun t ht x =>
    persist (N := N1) h1 (by omega) ht (hκ x)
  refine ⟨N1 + N2 + N3, κ, fun t ht x l => ⟨fun hr => ?_, fun hl => ?_⟩⟩
  · exact h2 t (by omega) x l (κ x) hr (hκt t ht x)
  · subst hl; exact hκt t ht x

/-- **Settled exactly with S, C, F**: the same minimal set as stasis. -/
theorem settled_iff (T : Finset Cond) :
    (∀ s, SatSet T s → Settled s) ↔ Cond.S ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T := by
  constructor
  · intro h
    refine (static_iff T).1 fun s hs => static_of_settled (h s hs)
  · rintro ⟨hS, hC, hF⟩ s hs
    exact settled_of_SCF (hs _ hS) (hs _ hC) (hs _ hF)

theorem oneMark_not_inj : ¬ SettledInj (oneMark Unit) := by
  rintro ⟨N, κ, -, hinj⟩
  exact absurd (hinj (false, ()) (true, ()) rfl) (by simp)

/-- **Settled and injective exactly with R, S, C, F.** -/
theorem settledInj_iff (T : Finset Cond) :
    (∀ s, SatSet T s → SettledInj s) ↔
      Cond.R ∈ T ∧ Cond.S ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T := by
  constructor
  · intro h
    have hSCF := (settled_iff T).1 fun s hs => by
      obtain ⟨N, κ, hN, -⟩ := h s hs
      exact ⟨N, κ, hN⟩
    refine ⟨?_, hSCF⟩
    by_contra hR
    exact oneMark_not_inj (h _ (satSet_of_all_but (oneMark_holds Unit ()) hR))
  · rintro ⟨hR, hS, hC, hF⟩ s hs
    obtain ⟨N, κ, hN⟩ := settled_of_SCF (hs _ hS) (hs _ hC) (hs _ hF)
    obtain ⟨NR, hRt⟩ := hs _ hR
    refine ⟨N, κ, hN, fun x y hxy => ?_⟩
    exact hRt (N + NR) (by omega) x y (κ x) ((hN _ (by omega) x _).2 rfl)
      ((hN _ (by omega) y _).2 hxy)

/-- The ladder, counted: settled on 8 subsets, settled and injective on 4, Q on 1. -/
theorem card_ladder :
    (Finset.univ.filter fun T : Finset Cond =>
      Cond.S ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T).card = 8 ∧
    (Finset.univ.filter fun T : Finset Cond =>
      Cond.R ∈ T ∧ Cond.S ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T).card = 4 ∧
    (Finset.univ.filter fun T : Finset Cond => T = Finset.univ).card = 1 := by
  decide

theorem card_settled_subsets :
    (Finset.univ.filter fun T : Finset Cond =>
      Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.C ∈ T ∧ Cond.F ∈ T ∧ Cond.S ∈ T).card = 2 ∧
    (Finset.univ.filter fun T : Finset Cond =>
      ¬ (Cond.R ∈ T ∧ Cond.A ∈ T ∧ Cond.F ∈ T)).card = 56 := by
  decide

end ToE.ConditionLattice
