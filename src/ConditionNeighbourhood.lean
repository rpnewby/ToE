import Mathlib
import SixConditions
import GeneratorExtensions
import Development
import SpineInterface
import LastingDynamics

/-!
# The condition neighbourhood of the six: one removed and one weakened variant per condition

The six generative conditions (O, R, A, C, F, S, in the form `SixConditions.P`: O, and each
replay-indexed condition from some replay on) are one point in a space of condition sets. This
file studies a bounded neighbourhood of that point and follows the dependency map

  condition set → generated models → native dynamics → emergent structure.

Nothing here is steered toward a target: static, involutive and readout-poor universes are
recorded as legitimate members of the neighbourhood.

## The neighbourhood (plain words)

A condition set is a `Spec`: for O one of *on* (two different possibilities), *weak* (at least
one possibility) or *off*; for each of R, A, C, F, S one of *ev* (holds from some replay on, as
in `P`), *fr* (holds at infinitely many replays) or *off* (removed). `Sat G s` says the system
`s` satisfies `G`.

* `six`: all on / ev. `sat_six`: this is `SixConditions.P`.
* `minusX` for X ∈ {O, R, A, C, F, S}: X removed, the other five as in `P`.
* `weakO`: O weakened to "there is a possibility".
* `freqX` for X ∈ {R, A, C, F, S}: X weakened from "from some replay on" to "at infinitely many
  replays".

Each `Sat G` is a condition in the generator space (`sat_isoInvariant`). Generated-model
equivalence of two condition sets is equality of their model classes; families are the classes.

## Classification of the condition sets

* `freqR_iff_six`, `freqA_iff_six`, `freqC_iff_six`, `freqF_iff_six`: weakening R, A, C or F to
  "infinitely often" changes nothing. Persistence carries R, A and C *backwards* from a later
  replay (`R_down`, `A_down`, `C_down`) and F *forwards* (`F_up`), so one good late replay
  suffices.
* `variants_distinct`: the nine remaining condition sets `six, minusO, weakO, minusR, minusA,
  minusC, minusF, minusS, freqS` have pairwise different model classes. The separating models
  are the repository's independence models, the empty system and a stuttering swap, each with a
  proved profile (`model_fits`); the separation is a kernel-checked table (`table_sep`).
* `six_sub`: every variant contains the six-condition class (removing or weakening a condition
  only enlarges the model class). So nothing possible under the six becomes impossible.

## Native dynamics per family

* Static families. `static_of_SCF`: eventual S, C, F force an eventually constant registration.
  So `six`, `minusO`, `weakO`, `minusR`, `minusA` (and the four `freq` sets equal to `six`) are
  eventually static (`static_of_spec`). `relPerm_one_of_static`: after settling, the relative
  permutation between any two registrations is the identity, so motion below the registration
  needs a pre-settling reference. `minusF_static_of_finite`: without F, finitely many
  possibilities still force stasis; `growing` (infinitely many possibilities, registered one by
  one) never settles.
* `minusO`: the new models have at most one possibility (`minusO_split`), on which every
  permutation is the identity (`perm_trivial_of_subsingleton`): no relative motion at all.
* `minusA`: the new models are exactly the infinite ones (`minusA_six_iff_finite`); a reference
  can then be an aperiodic shift with no finite cycle (`zshift_aperiodic`).
* `minusR`: the registration settles to a fixed, possibly non-injective count κ
  (`minusR_settles`). A permutation g with κ ∘ g = κ is not determined by the registration; it
  is the identity when κ is injective (`fibre_perm_one`) and can fail to be an involution only
  inside a fibre of at least three possibilities (`fibre_three`). In `fib n` every permutation
  of the possibilities preserves the registration at every replay (`fib_any_perm`); the one mark
  is carried by every possibility, so the column constraint of K fails.
* `minusC`: the registration can grow forever (`accum_not_static`, rows growing without bound,
  `accum_row`) but never returns to an earlier state (`no_return`): lasting change that is
  monotone, with no permutation (the registration is not a map).
* `minusS`, `freqS`: lasting change of the registration itself is possible, and inside these
  families the six-condition class is exactly the static part (`minusS_static_iff`,
  `freqS_static_iff`). `rot π` realises every permutation π natively: at every replay the step
  relative permutation is π (`relPerm_pow_succ`, `rot_native`); `stut π` does the same with
  pauses (`stut_native`). Lasting spine motion then holds iff π is not an involution
  (`rot_lasting_iff`, from `LastingDynamics.spine_lasting_iff`).
* `six_reference_any`: under the six, every permutation of `Fin n` (n ≥ 2) arises as the relative
  permutation between a transient and the settled registration (the generalisation of
  `SpineInterface.cycleSys`), hence in every variant (`six_sub`).

What is not proved here (computed in `spectrum.py`, labelled in the report): spectra of τσ,
frequency multiplicities, the dimension of the commutant, and the constraint stabilisers. The
polar complex structure J of a skew operator is the other agent's result (`NativeComplex`).
-/

namespace ToE.ConditionNeighbourhood

open ToE.SixConditions ToE.NullAndO ToE.GeneratorExtensions ToE.Development ToE.SpineInterface
open ToE.SpineJoin (E tau tau_skew)
open ToE.ParityAndReversibility (replay)
open Function

/-! ## 1. Condition sets -/

/-- Holds at infinitely many replays. -/
def Frequently (p : ℕ → Prop) : Prop := ∀ N, ∃ t, N ≤ t ∧ p t

/-- How O enters a condition set. -/
inductive OMode | on | weak | off
  deriving DecidableEq

/-- How a replay-indexed condition enters a condition set. -/
inductive Mode | ev | fr | off
  deriving DecidableEq

def OMode.sat : OMode → System → Prop
  | .on, s => CondO s
  | .weak, s => Nonempty s.Ω
  | .off, _ => True

def Mode.sat : Mode → (ℕ → Prop) → Prop
  | .ev, p => Eventually p
  | .fr, p => Frequently p
  | .off, _ => True

/-- A condition set in the neighbourhood of the six. -/
structure Spec where
  o : OMode
  r : Mode
  a : Mode
  c : Mode
  f : Mode
  s : Mode
  deriving DecidableEq

def Sat (G : Spec) (s : System) : Prop :=
  G.o.sat s ∧ G.r.sat (RAt s) ∧ G.a.sat (AAt s) ∧ G.c.sat (CAt s) ∧ G.f.sat (FAt s) ∧
    G.s.sat (SAt s)

def six : Spec := ⟨.on, .ev, .ev, .ev, .ev, .ev⟩
def minusO : Spec := ⟨.off, .ev, .ev, .ev, .ev, .ev⟩
def weakO : Spec := ⟨.weak, .ev, .ev, .ev, .ev, .ev⟩
def minusR : Spec := ⟨.on, .off, .ev, .ev, .ev, .ev⟩
def freqR : Spec := ⟨.on, .fr, .ev, .ev, .ev, .ev⟩
def minusA : Spec := ⟨.on, .ev, .off, .ev, .ev, .ev⟩
def freqA : Spec := ⟨.on, .ev, .fr, .ev, .ev, .ev⟩
def minusC : Spec := ⟨.on, .ev, .ev, .off, .ev, .ev⟩
def freqC : Spec := ⟨.on, .ev, .ev, .fr, .ev, .ev⟩
def minusF : Spec := ⟨.on, .ev, .ev, .ev, .off, .ev⟩
def freqF : Spec := ⟨.on, .ev, .ev, .ev, .fr, .ev⟩
def minusS : Spec := ⟨.on, .ev, .ev, .ev, .ev, .off⟩
def freqS : Spec := ⟨.on, .ev, .ev, .ev, .ev, .fr⟩

/-- The six-condition set is `SixConditions.P`. -/
theorem sat_six (s : System) : Sat six s ↔ P s := Iff.rfl

theorem freq_of_ev {p : ℕ → Prop} (h : Eventually p) : Frequently p := by
  obtain ⟨N, hN⟩ := h
  exact fun M => ⟨max N M, le_max_right _ _, hN _ (le_max_left _ _)⟩

/-! ### Every condition set is a condition in the generator space -/

theorem Mode.sat_imp (m : Mode) {p q : ℕ → Prop} (h : ∀ t, p t → q t) : m.sat p → m.sat q := by
  cases m
  · rintro ⟨N, hN⟩; exact ⟨N, fun t ht => h t (hN t ht)⟩
  · intro hp N; obtain ⟨t, ht, hpt⟩ := hp N; exact ⟨t, ht, h t hpt⟩
  · intro _; trivial

theorem sat_iso {s s' : System} (e : Iso s s') (G : Spec) : Sat G s → Sat G s' := by
  rintro ⟨ho, hr, ha, hc, hf, hs⟩
  refine ⟨?_, G.r.sat_imp (fun t => RAt_iso e t) hr, G.a.sat_imp (fun t => AAt_iso e t) ha,
    G.c.sat_imp (fun t => CAt_iso e t) hc, G.f.sat_imp (fun t => FAt_iso e t) hf,
    G.s.sat_imp (fun t => SAt_iso e t) hs⟩
  cases h : G.o <;> rw [h] at ho
  · exact O_iso e ho
  · obtain ⟨x⟩ := ho; exact ⟨e.eΩ x⟩
  · trivial

/-- Each condition set of the neighbourhood is invariant under isomorphism. -/
theorem sat_isoInvariant (G : Spec) : IsoInvariant (Sat G) :=
  fun _ _ ⟨e⟩ h => sat_iso e G h

/-! ### Weakening only enlarges the model class -/

def OMode.rank : OMode → ℕ | .off => 0 | .weak => 1 | .on => 2
def Mode.rank : Mode → ℕ | .off => 0 | .fr => 1 | .ev => 2

theorem Mode.sat_weaken {m m' : Mode} (h : m.rank ≤ m'.rank) {p : ℕ → Prop} (hp : m'.sat p) :
    m.sat p := by
  cases m <;> cases m' <;> simp [Mode.rank] at h
  · exact hp
  · exact freq_of_ev hp
  · exact hp
  all_goals trivial

theorem OMode.sat_weaken {m m' : OMode} (h : m.rank ≤ m'.rank) {s : System} (hp : m'.sat s) :
    m.sat s := by
  cases m <;> cases m' <;> simp [OMode.rank] at h
  · exact hp
  · obtain ⟨a, -, -⟩ := (hp : CondO s); exact ⟨a⟩
  · exact hp
  all_goals trivial

/-- `G` is at most as strong as `G'`, clause by clause. -/
def Spec.weaker (G G' : Spec) : Bool :=
  decide (G.o.rank ≤ G'.o.rank) && decide (G.r.rank ≤ G'.r.rank) &&
    decide (G.a.rank ≤ G'.a.rank) && decide (G.c.rank ≤ G'.c.rank) &&
      decide (G.f.rank ≤ G'.f.rank) && decide (G.s.rank ≤ G'.s.rank)

theorem sat_weaker {G G' : Spec} (h : G.weaker G' = true) {s : System} (hs : Sat G' s) :
    Sat G s := by
  simp only [Spec.weaker, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ho, hr⟩, ha⟩, hc⟩, hf⟩, hS⟩ := h
  obtain ⟨o, r, a, c, f, s'⟩ := hs
  exact ⟨OMode.sat_weaken ho o, Mode.sat_weaken hr r, Mode.sat_weaken ha a, Mode.sat_weaken hc c,
    Mode.sat_weaken hf f, Mode.sat_weaken hS s'⟩


/-! ## 2. Persistence moves R, A, C backwards and F forwards -/

section Persist
variable {s : System} {N : ℕ}

theorem persist (hS : ∀ t, N ≤ t → SAt s t) {t t' : ℕ} (ht : N ≤ t) (htt : t ≤ t') {x : s.Ω}
    {l : s.Λ} (h : s.reg x l t) : s.reg x l t' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htt
  induction k with
  | zero => exact h
  | succ k ih => exact hS (t + k) (by omega) x l (ih (by omega))

theorem R_down (hS : ∀ t, N ≤ t → SAt s t) {t t' : ℕ} (ht : N ≤ t) (htt : t ≤ t')
    (h : RAt s t') : RAt s t :=
  fun x y l hx hy => h x y l (persist hS ht htt hx) (persist hS ht htt hy)

theorem C_down (hS : ∀ t, N ≤ t → SAt s t) {t t' : ℕ} (ht : N ≤ t) (htt : t ≤ t')
    (h : CAt s t') : CAt s t :=
  fun x l m hl hm => h x l m (persist hS ht htt hl) (persist hS ht htt hm)

theorem A_down (hS : ∀ t, N ≤ t → SAt s t) {t t' : ℕ} (ht : N ≤ t) (htt : t ≤ t')
    (h : AAt s t') : AAt s t := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun x l hx => hL x l (persist hS ht htt hx)⟩

theorem F_up (hS : ∀ t, N ≤ t → SAt s t) {t t' : ℕ} (ht : N ≤ t) (htt : t ≤ t')
    (h : FAt s t) : FAt s t' := fun x => by
  obtain ⟨l, hl⟩ := h x
  exact ⟨l, persist hS ht htt hl⟩

theorem ev_of_freq_down {p : ℕ → Prop} (hd : ∀ t t', N ≤ t → t ≤ t' → p t' → p t)
    (h : Frequently p) : Eventually p :=
  ⟨N, fun t ht => by obtain ⟨t', h1, h2⟩ := h t; exact hd t t' ht h1 h2⟩

theorem ev_of_freq_up {p : ℕ → Prop} (hu : ∀ t t', N ≤ t → t ≤ t' → p t → p t')
    (h : Frequently p) : Eventually p := by
  obtain ⟨t₀, h0, h1⟩ := h N
  exact ⟨t₀, fun t ht => hu t₀ t h0 ht h1⟩

end Persist

/-- R weakened to "infinitely often" is redundant: same model class as the six. -/
theorem freqR_iff_six (s : System) : Sat freqR s ↔ Sat six s := by
  constructor
  · rintro ⟨hO, hR, hA, hC, hF, ⟨N, hS⟩⟩
    exact ⟨hO, ev_of_freq_down (fun _ _ h1 h2 h => R_down hS h1 h2 h) hR, hA, hC, hF, N, hS⟩
  · rintro ⟨hO, hR, hA, hC, hF, hS⟩
    exact ⟨hO, freq_of_ev hR, hA, hC, hF, hS⟩

/-- A weakened to "infinitely often" is redundant. -/
theorem freqA_iff_six (s : System) : Sat freqA s ↔ Sat six s := by
  constructor
  · rintro ⟨hO, hR, hA, hC, hF, ⟨N, hS⟩⟩
    exact ⟨hO, hR, ev_of_freq_down (fun _ _ h1 h2 h => A_down hS h1 h2 h) hA, hC, hF, N, hS⟩
  · rintro ⟨hO, hR, hA, hC, hF, hS⟩
    exact ⟨hO, hR, freq_of_ev hA, hC, hF, hS⟩

/-- C weakened to "infinitely often" is redundant. -/
theorem freqC_iff_six (s : System) : Sat freqC s ↔ Sat six s := by
  constructor
  · rintro ⟨hO, hR, hA, hC, hF, ⟨N, hS⟩⟩
    exact ⟨hO, hR, hA, ev_of_freq_down (fun _ _ h1 h2 h => C_down hS h1 h2 h) hC, hF, N, hS⟩
  · rintro ⟨hO, hR, hA, hC, hF, hS⟩
    exact ⟨hO, hR, hA, freq_of_ev hC, hF, hS⟩

/-- F weakened to "infinitely often" is redundant. -/
theorem freqF_iff_six (s : System) : Sat freqF s ↔ Sat six s := by
  constructor
  · rintro ⟨hO, hR, hA, hC, hF, ⟨N, hS⟩⟩
    exact ⟨hO, hR, hA, hC, ev_of_freq_up (fun _ _ h1 h2 h => F_up hS h1 h2 h) hF, N, hS⟩
  · rintro ⟨hO, hR, hA, hC, hF, hS⟩
    exact ⟨hO, hR, hA, hC, freq_of_ev hF, hS⟩

/-! ## 3. Profiles and the separation table -/

/-- How a replay-indexed condition behaves along a model: at every replay, at none, or at
infinitely many but not from any replay on. -/
inductive Tri | always | never | freq
  deriving DecidableEq

def Tri.holds : Tri → (ℕ → Prop) → Prop
  | .always, p => Always p
  | .never, p => ∀ t, ¬ p t
  | .freq, p => Frequently p ∧ ¬ Eventually p

def Mode.eval : Mode → Tri → Bool
  | .off, _ => true
  | .ev, .always => true
  | .ev, _ => false
  | .fr, .never => false
  | .fr, _ => true

theorem Mode.sat_iff (m : Mode) {τ : Tri} {p : ℕ → Prop} (h : τ.holds p) :
    m.sat p ↔ m.eval τ = true := by
  cases m <;> cases τ
  · exact iff_of_true ⟨0, fun t _ => h t⟩ rfl
  · exact iff_of_false (fun ⟨N, hN⟩ => h N (hN N le_rfl)) (by decide)
  · exact iff_of_false h.2 (by decide)
  · exact iff_of_true (fun M => ⟨M, le_rfl, h M⟩) rfl
  · exact iff_of_false (fun hf => by obtain ⟨t, -, ht⟩ := hf 0; exact h t ht) (by decide)
  · exact iff_of_true h.1 rfl
  all_goals exact iff_of_true trivial rfl

def OMode.eval : OMode → Bool → Bool → Bool
  | .on, o, _ => o
  | .weak, _, ne => ne
  | .off, _, _ => true

/-- The profile of a model: O, nonemptiness, and the behaviour of R, A, C, F, S. -/
structure Profile where
  o : Bool
  ne : Bool
  r : Tri
  a : Tri
  c : Tri
  f : Tri
  s : Tri
  deriving DecidableEq

def Fits (s : System) (π : Profile) : Prop :=
  (CondO s ↔ π.o = true) ∧ (Nonempty s.Ω ↔ π.ne = true) ∧ π.r.holds (RAt s) ∧
    π.a.holds (AAt s) ∧ π.c.holds (CAt s) ∧ π.f.holds (FAt s) ∧ π.s.holds (SAt s)

def Spec.eval (G : Spec) (π : Profile) : Bool :=
  G.o.eval π.o π.ne && G.r.eval π.r && G.a.eval π.a && G.c.eval π.c && G.f.eval π.f &&
    G.s.eval π.s

theorem OMode.sat_iff (m : OMode) {s : System} {π : Profile} (ho : CondO s ↔ π.o = true)
    (hne : Nonempty s.Ω ↔ π.ne = true) : m.sat s ↔ m.eval π.o π.ne = true := by
  cases m
  · exact ho
  · exact hne
  · exact iff_of_true trivial rfl

/-- On a model with a known profile, membership in a condition set is a Boolean evaluation. -/
theorem sat_iff_eval {s : System} {π : Profile} (h : Fits s π) (G : Spec) :
    Sat G s ↔ G.eval π = true := by
  obtain ⟨ho, hne, hr, ha, hc, hf, hs⟩ := h
  simp only [Spec.eval, Bool.and_eq_true, and_assoc]
  exact and_congr (OMode.sat_iff G.o ho hne) (and_congr (G.r.sat_iff hr) (and_congr
    (G.a.sat_iff ha) (and_congr (G.c.sat_iff hc) (and_congr (G.f.sat_iff hf) (G.s.sat_iff hs)))))

/-! ### The separating models -/

/-- The empty system: no possibilities, no marks. -/
abbrev void : System := ⟨Empty, Empty, fun _ _ _ => False⟩

/-- The stuttering swap: two possibilities exchange their marks at every second replay. -/
abbrev stutter : System := ⟨Bool, Bool, fun x l t => l = (x != ((t / 2) % 2 == 1))⟩

def allP : Profile := ⟨true, true, .always, .always, .always, .always, .always⟩

theorem fits_canon : Fits (canon 2) allP := by
  obtain ⟨hO, hR, hA, hC, -, hS⟩ := PBirth_canon 2 le_rfl
  exact ⟨iff_of_true hO rfl, iff_of_true ⟨0⟩ rfl, hR, hA, hC, fun _ x => ⟨x, rfl⟩, hS⟩

theorem fits_mO : Fits mO ⟨false, true, .always, .always, .always, .always, .always⟩ := by
  obtain ⟨hO, hR, hA, hC, hF, hS, -⟩ := independence_O
  exact ⟨iff_of_false hO (by decide), iff_of_true ⟨()⟩ rfl, hR, hA, hC, hF, hS⟩

theorem fits_void : Fits void ⟨false, false, .always, .always, .always, .always, .always⟩ :=
  ⟨iff_of_false (fun ⟨a, _, _⟩ => a.elim) (by decide),
    iff_of_false (fun ⟨a⟩ => a.elim) (by decide), fun _ x => x.elim,
    fun _ => ⟨[], fun x => x.elim⟩, fun _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim⟩

theorem fits_mR : Fits mR ⟨true, true, .never, .always, .always, .always, .always⟩ := by
  obtain ⟨hO, hR, hA, hC, hF, hS, -⟩ := independence_R
  exact ⟨iff_of_true hO rfl, iff_of_true ⟨false⟩ rfl, fun t h => hR ⟨t, fun _ _ => h⟩,
    hA, hC, hF, hS⟩

theorem fits_mA : Fits mA ⟨true, true, .always, .never, .always, .always, .always⟩ := by
  obtain ⟨hO, hR, hA, hC, hF, hS, -⟩ := independence_A
  exact ⟨iff_of_true hO rfl, iff_of_true ⟨0⟩ rfl, hR, fun t h => hA ⟨t, fun _ _ => h⟩,
    hC, hF, hS⟩

theorem fits_mC : Fits mC ⟨true, true, .always, .always, .never, .always, .always⟩ := by
  obtain ⟨hO, hR, hA, hC, hF, hS, -⟩ := independence_C
  exact ⟨iff_of_true hO rfl, iff_of_true ⟨false⟩ rfl, hR, hA,
    fun t h => hC ⟨t, fun _ _ => h⟩, hF, hS⟩

theorem fits_mF : Fits mF ⟨true, true, .always, .always, .always, .never, .always⟩ := by
  obtain ⟨hO, hR, hA, hC, -, hF, hS, -⟩ := independence_F
  exact ⟨iff_of_true hO rfl, iff_of_true ⟨false⟩ rfl, hR, hA, hC, fun t h => hF ⟨t, h⟩, hS⟩

theorem mS_never (t : ℕ) : ¬ SAt mS t := by
  intro h
  have h1 := h false _ rfl
  simp only at h1
  have : (t + 1) % 2 = 1 ↔ ¬ (t % 2 = 1) := by omega
  by_cases hN : t % 2 = 1 <;> simp_all

theorem fits_mS : Fits mS ⟨true, true, .always, .always, .always, .always, .never⟩ := by
  obtain ⟨hO, hR, hA, hC, hF, -, -⟩ := independence_S
  exact ⟨iff_of_true hO rfl, iff_of_true ⟨false⟩ rfl, hR, hA, hC, hF, mS_never⟩

theorem stutter_S_iff (t : ℕ) : SAt stutter t ↔ t % 2 = 0 := by
  constructor
  · intro h
    have h1 := h false _ rfl
    simp only at h1
    by_contra ht
    have e : (t + 1) / 2 = t / 2 + 1 := by omega
    rw [e] at h1
    have : (t / 2 + 1) % 2 = 1 ↔ ¬ (t / 2 % 2 = 1) := by omega
    by_cases hN : t / 2 % 2 = 1 <;> simp_all
  · intro ht x l h
    have e : (t + 1) / 2 = t / 2 := by omega
    show l = (x != ((t + 1) / 2 % 2 == 1))
    rw [e]; exact h

theorem fits_stutter : Fits stutter ⟨true, true, .always, .always, .always, .always, .freq⟩ := by
  refine ⟨iff_of_true ⟨false, true, by decide⟩ rfl, iff_of_true ⟨false⟩ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x y l hx hy
    simp only at hx hy
    rw [hx] at hy
    cases x <;> cases y <;> simp_all
  · exact fun _ => ⟨[false, true], fun _ l _ => by cases l <;> simp⟩
  · intro t x l m hl hm
    simp only at hl hm
    rw [hl, hm]
  · exact fun _ _ => ⟨_, rfl⟩
  · refine ⟨fun N => ⟨2 * N, by omega, (stutter_S_iff _).2 (by omega)⟩, ?_⟩
    rintro ⟨N, hN⟩
    have := (stutter_S_iff _).1 (hN (2 * N + 1) (by omega))
    omega

/-- The nine condition sets that remain after the redundancies. -/
def variant : Fin 9 → Spec
  | 0 => six | 1 => minusO | 2 => weakO | 3 => minusR | 4 => minusA | 5 => minusC
  | 6 => minusF | 7 => minusS | 8 => freqS

/-- The separating models. -/
def model : Fin 9 → System
  | 0 => canon 2 | 1 => mO | 2 => void | 3 => mR | 4 => mA | 5 => mC | 6 => mF | 7 => mS
  | 8 => stutter

def profile : Fin 9 → Profile
  | 0 => allP
  | 1 => ⟨false, true, .always, .always, .always, .always, .always⟩
  | 2 => ⟨false, false, .always, .always, .always, .always, .always⟩
  | 3 => ⟨true, true, .never, .always, .always, .always, .always⟩
  | 4 => ⟨true, true, .always, .never, .always, .always, .always⟩
  | 5 => ⟨true, true, .always, .always, .never, .always, .always⟩
  | 6 => ⟨true, true, .always, .always, .always, .never, .always⟩
  | 7 => ⟨true, true, .always, .always, .always, .always, .never⟩
  | 8 => ⟨true, true, .always, .always, .always, .always, .freq⟩

theorem model_fits : ∀ k, Fits (model k) (profile k) := by
  intro k
  fin_cases k
  exacts [fits_canon, fits_mO, fits_void, fits_mR, fits_mA, fits_mC, fits_mF, fits_mS,
    fits_stutter]

/-- The kernel-checked separation table. -/
theorem table_sep : ∀ i j : Fin 9, i ≠ j →
    ∃ k : Fin 9, (variant i).eval (profile k) ≠ (variant j).eval (profile k) := by
  decide

/-- **The nine condition sets are pairwise inequivalent**: for any two of them some model
satisfies one and not the other. -/
theorem variants_distinct (i j : Fin 9) (h : i ≠ j) :
    ∃ s : System, ¬ (Sat (variant i) s ↔ Sat (variant j) s) := by
  obtain ⟨k, hk⟩ := table_sep i j h
  refine ⟨model k, fun hiff => hk ?_⟩
  rw [sat_iff_eval (model_fits k), sat_iff_eval (model_fits k)] at hiff
  exact Bool.eq_iff_iff.2 hiff

/-- **Weakening only enlarges.** Every model of the six is a model of every variant. -/
theorem six_sub (i : Fin 9) {s : System} (h : Sat six s) : Sat (variant i) s :=
  sat_weaker (by revert i; decide) h

/-! ## 4. Static families -/

/-- Eventual S, C and F force an eventually constant registration. -/
theorem static_of_SCF {s : System} (hS : Eventually (SAt s)) (hC : Eventually (CAt s))
    (hF : Eventually (FAt s)) : EventuallyStatic s := by
  obtain ⟨NS, hS⟩ := hS
  obtain ⟨NC, hC⟩ := hC
  obtain ⟨NF, hF⟩ := hF
  refine ⟨NS + NC + NF, fun x l t ht => ⟨fun h => ?_, fun h => persist hS (by omega) ht h⟩⟩
  obtain ⟨m, hm⟩ := hF (NS + NC + NF) (by omega) x
  rw [hC t (by omega) x l m h (persist hS (by omega) ht hm)]
  exact hm

theorem static_of_spec (G : Spec) (hs : G.s = .ev) (hc : G.c = .ev) (hf : G.f = .ev)
    {s : System} (h : Sat G s) : EventuallyStatic s := by
  obtain ⟨-, -, -, hC, hF, hS⟩ := h
  rw [hc] at hC
  rw [hf] at hF
  rw [hs] at hS
  exact static_of_SCF hS hC hF

/-- **Static families.** Every model of `six`, `minusO`, `weakO`, `minusR` or `minusA` has an
eventually constant registration. -/
theorem static_families (G : Spec) (hG : G ∈ [six, minusO, weakO, minusR, minusA]) {s : System}
    (h : Sat G s) : EventuallyStatic s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl | rfl | rfl <;> exact static_of_spec _ rfl rfl rfl h

/-- Stasis gives persistence from some replay on. -/
theorem ev_S_of_static {s : System} (h : EventuallyStatic s) : Eventually (SAt s) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun t ht x l hx => (hN x l (t + 1) (by omega)).2 ((hN x l t ht).1 hx)⟩

/-- After stasis, the relative permutation between any two registrations is the identity. -/
theorem relPerm_one_of_static {s : System} (h : EventuallyStatic s) :
    ∃ N, ∀ t₁ t₂, N ≤ t₁ → N ≤ t₂ → ∀ (k₁ k₂ : s.Ω → s.Λ) (h₁ : Injective k₁)
      (h₂ : Injective k₂) (hr : Set.range k₁ = Set.range k₂),
      Registers s t₁ k₁ → Registers s t₂ k₂ → relPerm k₁ k₂ h₁ h₂ hr = 1 := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun t₁ t₂ ht₁ ht₂ k₁ k₂ h₁ h₂ hr r₁ r₂ => ?_⟩
  have r₁' : Registers s t₂ k₁ := fun x l =>
    ((hN x l t₂ ht₂).trans (hN x l t₁ ht₁).symm).trans (r₁ x l)
  have hk : k₁ = k₂ := registers_unique r₁' r₂
  refine Equiv.ext fun x => h₂ ?_
  rw [relPerm_spec k₁ k₂ h₁ h₂ hr, Equiv.Perm.one_apply, hk]

/-! ### Without F: stasis iff finitely many possibilities can still be registered -/

/-- Without F, finitely many possibilities still force an eventually constant registration. -/
theorem minusF_static_of_finite {s : System} (h : Sat minusF s) [Finite s.Ω] :
    EventuallyStatic s := by
  obtain ⟨-, -, -, ⟨NC, hC⟩, -, ⟨NS, hS⟩⟩ := h
  let D : ℕ →o Set s.Ω := ⟨fun k => {x | ∃ l, s.reg x l (NC + NS + k)}, fun a b hab => by
    rintro x ⟨l, hl⟩
    exact ⟨l, persist hS (by omega) (by omega) hl⟩⟩
  obtain ⟨M, hM⟩ := WellFoundedGT.monotone_chain_condition' D
  refine ⟨NC + NS + M, fun x l t ht => ⟨fun hreg => ?_, fun hreg => persist hS (by omega) ht hreg⟩⟩
  have hx : x ∈ D (t - (NC + NS)) := ⟨l, by rwa [Nat.add_sub_cancel' (by omega)]⟩
  have hDe : D M = D (t - (NC + NS)) :=
    eq_of_le_of_not_lt (D.monotone (by omega)) (hM (t - (NC + NS)) (by omega))
  obtain ⟨m, hm⟩ : x ∈ D M := hDe ▸ hx
  rw [hC t (by omega) x l m hreg (persist hS (by omega) (by omega) hm)]
  exact hm

/-- Infinitely many possibilities, possibility x registered (with mark x) from replay x on. -/
abbrev growing : System := ⟨ℕ, ℕ, fun x l t => x ≤ t ∧ l = x⟩

theorem growing_minusF : Sat minusF growing := by
  refine ⟨⟨0, 1, by decide⟩, ⟨0, fun t _ x y l hx hy => hx.2.symm.trans hy.2⟩,
    ⟨0, fun t _ => ⟨List.range (t + 1), fun x l h => ?_⟩⟩,
    ⟨0, fun t _ x l m hl hm => hl.2.trans hm.2.symm⟩, trivial,
    ⟨0, fun t _ x l h => ⟨Nat.le_succ_of_le h.1, h.2⟩⟩⟩
  obtain ⟨h1, rfl⟩ := h
  simp only [List.mem_range]
  omega

theorem growing_not_static : ¬ EventuallyStatic growing := by
  rintro ⟨N, hN⟩
  have := (hN (N + 1) (N + 1) (N + 1) (by omega)).1 ⟨le_rfl, rfl⟩
  exact absurd this.1 (by omega)

/-! ## 5. Without O: the new models are trivial -/

theorem perm_trivial_of_subsingleton {Ω : Type} [Subsingleton Ω] (g : Equiv.Perm Ω) : g = 1 :=
  Equiv.ext fun _ => Subsingleton.elim _ _

/-- Without O the class splits into the six-condition models and models with at most one
possibility. -/
theorem minusO_split (s : System) :
    Sat minusO s ↔ Sat six s ∨ (Sat minusO s ∧ Subsingleton s.Ω) := by
  constructor
  · intro h
    by_cases hO : CondO s
    · obtain ⟨-, rest⟩ := h
      exact Or.inl ⟨hO, rest⟩
    · exact Or.inr ⟨h, ⟨fun a b => by_contra fun hab => hO ⟨a, b, hab⟩⟩⟩
  · rintro (h | ⟨h, -⟩)
    · exact sat_weaker (by decide) h
    · exact h

/-! ## 6. Without A: the new models are the infinite ones -/

theorem minusA_six_iff_finite {s : System} (h : Sat minusA s) : Sat six s ↔ Finite s.Ω := by
  constructor
  · exact fun h6 => finite_of_P s h6
  · intro hfin
    obtain ⟨hO, hR, -, ⟨NC, hC⟩, ⟨NF, hF⟩, hS⟩ := h
    refine ⟨hO, hR, ⟨NC + NF, fun t ht => ?_⟩, ⟨NC, hC⟩, ⟨NF, hF⟩, hS⟩
    have := Fintype.ofFinite s.Ω
    choose κ hκ using hF t (by omega)
    refine ⟨Finset.univ.toList.map κ, fun x l hl => ?_⟩
    rw [hC t (by omega) x l (κ x) hl (hκ x)]
    exact List.mem_map.2 ⟨x, by simp, rfl⟩

/-- Integers; at replay 0 each possibility carries the next mark, afterwards its own. -/
abbrev zshift : System := ⟨ℤ, ℤ, fun x l t => if t = 0 then l = x + 1 else l = x⟩

theorem zshift_reg (t : ℕ) (ht : 1 ≤ t) (x l : ℤ) : zshift.reg x l t ↔ l = x := by
  show (if t = 0 then l = x + 1 else l = x) ↔ l = x
  simp [show t ≠ 0 by omega]

theorem zshift_minusA : Sat minusA zshift := by
  refine ⟨⟨0, 1, by decide⟩, ⟨1, fun t ht x y l hx hy => ?_⟩, trivial,
    ⟨1, fun t ht x l m hl hm => ?_⟩, ⟨1, fun t ht x => ⟨x, (zshift_reg t ht x x).2 rfl⟩⟩,
    ⟨1, fun t ht x l h => (zshift_reg (t + 1) (by omega) x l).2 ((zshift_reg t ht x l).1 h)⟩⟩
  · rw [zshift_reg t ht] at hx hy
    exact hx.symm.trans hy
  · rw [zshift_reg t ht] at hl hm
    exact hl.trans hm.symm

theorem zshift_registers : Registers zshift 0 (fun x => x + 1) ∧ Registers zshift 1 id :=
  ⟨fun x l => by show (if (0 : ℕ) = 0 then l = x + 1 else l = x) ↔ _; simp,
    fun x l => zshift_reg 1 le_rfl x l⟩

theorem succ_injective : Injective (fun x : ℤ => x + 1) := fun a b h => by simpa using h

theorem zshift_range : Set.range (id : ℤ → ℤ) = Set.range (fun x : ℤ => x + 1) := by
  rw [Set.range_id]
  exact (Set.range_eq_univ.2 fun y => ⟨y - 1, by ring⟩).symm

/-- **An aperiodic reference.** Without A, the relative permutation between the settled
registration of `zshift` and its replay-0 registration has no finite cycle at all. -/
theorem zshift_aperiodic (k : ℕ) (hk : 0 < k) (x : ℤ) :
    (relPerm id (fun x : ℤ => x + 1) injective_id succ_injective zshift_range ^ k) x ≠ x := by
  set g := relPerm id (fun x : ℤ => x + 1) injective_id succ_injective zshift_range
  have hg : ∀ y, g y + 1 = y := fun y =>
    relPerm_spec id (fun x : ℤ => x + 1) injective_id succ_injective zshift_range y
  have hpow : ∀ j : ℕ, ∀ y, (g ^ j) y = y - j := by
    intro j
    induction j with
    | zero => intro y; simp
    | succ j ih =>
      intro y
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      have := hg y
      push_cast
      linarith
  rw [hpow]
  omega

/-! ## 7. Without R: the registration does not fix the identification -/

/-- `n` possibilities, one mark, carried by every possibility at every replay. -/
abbrev fib (n : ℕ) : System := ⟨Fin n, Unit, fun _ _ _ => True⟩

theorem fib_minusR (n : ℕ) (hn : 2 ≤ n) : Sat minusR (fib n) := by
  refine ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => ?_⟩, trivial,
    ⟨0, fun _ _ => ⟨[()], fun _ l _ => by simp⟩⟩, ⟨0, fun _ _ _ _ _ _ _ => rfl⟩,
    ⟨0, fun _ _ _ => ⟨(), trivial⟩⟩, ⟨0, fun _ _ _ _ h => h⟩⟩
  have := congrArg Fin.val h
  simp at this

theorem fib_not_R (n : ℕ) (hn : 2 ≤ n) (t : ℕ) : ¬ RAt (fib n) t := fun h => by
  have := congrArg Fin.val (h ⟨0, by omega⟩ ⟨1, by omega⟩ () trivial trivial)
  simp at this

/-- Every permutation of the possibilities preserves the registration of `fib n` at every
replay; for `n ≥ 3` some of them are not involutions. -/
theorem fib_any_perm (n : ℕ) (hn : 3 ≤ n) :
    (∀ (g : Equiv.Perm (Fin n)) x l t, (fib n).reg (g x) l t ↔ (fib n).reg x l t) ∧
      ∃ g : Equiv.Perm (Fin n), ∃ a, g (g a) ≠ a := by
  refine ⟨fun _ _ _ _ => Iff.rfl, ?_⟩
  exact exists_non_involution (n := Fin n) (by simpa using hn)

/-- An injective count leaves no freedom: a permutation preserving it is the identity. -/
theorem fibre_perm_one {Ω Λ : Type} (k : Ω → Λ) (hk : Injective k) (g : Equiv.Perm Ω)
    (hg : ∀ x, k (g x) = k x) : g = 1 :=
  Equiv.ext fun x => hk (hg x)

/-- A non-involution preserving a count moves three distinct possibilities inside one fibre. -/
theorem fibre_three {Ω Λ : Type} (k : Ω → Λ) (g : Equiv.Perm Ω) (hg : ∀ x, k (g x) = k x)
    (a : Ω) (ha : g (g a) ≠ a) :
    a ≠ g a ∧ g a ≠ g (g a) ∧ g (g a) ≠ a ∧ k (g a) = k a ∧ k (g (g a)) = k a := by
  have h1 : a ≠ g a := fun h => ha (by rw [← h, ← h])
  exact ⟨h1, fun h => h1 (g.injective h), ha, hg a, (hg (g a)).trans (hg a)⟩

/-- Without R the registration still settles, to the graph of one fixed count κ. -/
theorem minusR_settles {s : System} (h : Sat minusR s) :
    ∃ N, ∃ κ : s.Ω → s.Λ, ∀ t, N ≤ t → Registers s t κ := by
  obtain ⟨-, -, -, ⟨NC, hC⟩, ⟨NF, hF⟩, ⟨NS, hS⟩⟩ := h
  obtain ⟨M, hM⟩ := static_of_SCF ⟨NS, hS⟩ ⟨NC, hC⟩ ⟨NF, hF⟩
  choose κ hκ using hF (M + NC + NF) (by omega)
  refine ⟨M + NC + NF, κ, fun t ht x l => ?_⟩
  rw [(hM x l t (by omega)).trans (hM x l (M + NC + NF) (by omega)).symm]
  exact ⟨fun h => hC _ (by omega) x l (κ x) h (hκ x), fun h => h ▸ hκ x⟩

/-! ## 8. Without C: lasting, monotone growth with no return -/

/-- Two possibilities; at replay t, `false` carries the even marks up to 2t + 1 and `true` the
odd ones. -/
abbrev accum : System := ⟨Bool, ℕ, fun x l t => l ≤ 2 * t + 1 ∧ (l % 2 = 1 ↔ x = true)⟩

theorem accum_minusC : Sat minusC accum := by
  refine ⟨⟨false, true, by decide⟩,
    ⟨0, fun t _ x y l hx hy => Bool.eq_iff_iff.2 (hx.2.symm.trans hy.2)⟩,
    ⟨0, fun t _ => ⟨List.range (2 * t + 2), fun x l h => ?_⟩⟩, trivial,
    ⟨0, fun t _ x => ⟨if x then 1 else 0, ?_⟩⟩,
    ⟨0, fun t _ x l h => ⟨by have := h.1; omega, h.2⟩⟩⟩
  · have := h.1
    simp only [List.mem_range]
    omega
  · cases x <;> simp

theorem accum_row (t m : ℕ) (hm : m ≤ t) : accum.reg false (2 * m) t :=
  ⟨by omega, iff_of_false (by omega) (by decide)⟩

theorem accum_not_C : ¬ Eventually (CAt accum) := by
  rintro ⟨N, hN⟩
  have : (2 * 0 : ℕ) = 2 * 1 := hN (N + 1) (by omega) false (2 * 0) (2 * 1)
    (accum_row _ _ (by omega)) (accum_row _ _ (by omega))
  omega

theorem accum_not_static : ¬ EventuallyStatic accum := by
  rintro ⟨N, hN⟩
  have := (hN false (2 * N + 2) (N + 1) (by omega)).1 (accum_row (N + 1) (N + 1) le_rfl)
  exact absurd this.1 (by omega)

/-- **No return.** Under eventual persistence, a registration that changes never comes back. -/
theorem no_return {s : System} (h : Eventually (SAt s)) :
    ∃ N, ∀ t t' t'', N ≤ t → t ≤ t' → t' ≤ t'' →
      (∀ x l, s.reg x l t'' ↔ s.reg x l t) → ∀ x l, s.reg x l t' ↔ s.reg x l t := by
  obtain ⟨N, hS⟩ := h
  exact ⟨N, fun t t' t'' ht h1 h2 he x l =>
    ⟨fun h' => (he x l).1 (persist hS (by omega) h2 h'), fun h' => persist hS ht h1 h'⟩⟩

/-! ## 9. Without S: native lasting permutations -/

theorem minusS_static_iff {s : System} (h : Sat minusS s) : EventuallyStatic s ↔ Sat six s := by
  obtain ⟨hO, hR, hA, hC, hF, -⟩ := h
  exact ⟨fun hst => ⟨hO, hR, hA, hC, hF, ev_S_of_static hst⟩,
    fun h6 => static_of_spec six rfl rfl rfl h6⟩

theorem freqS_static_iff {s : System} (h : Sat freqS s) : EventuallyStatic s ↔ Sat six s := by
  obtain ⟨hO, hR, hA, hC, hF, -⟩ := h
  exact ⟨fun hst => ⟨hO, hR, hA, hC, hF, ev_S_of_static hst⟩,
    fun h6 => static_of_spec six rfl rfl rfl h6⟩

theorem range_pow {Ω : Type} (π : Equiv.Perm Ω) (a b : ℕ) :
    Set.range ⇑(π ^ a) = Set.range ⇑(π ^ b) := by
  rw [(π ^ a).surjective.range_eq, (π ^ b).surjective.range_eq]

/-- The relative permutation from the registration π^m to π^(m+1) is π. -/
theorem relPerm_pow_succ {Ω : Type} (π : Equiv.Perm Ω) (m : ℕ) :
    relPerm ⇑(π ^ (m + 1)) ⇑(π ^ m) (π ^ (m + 1)).injective (π ^ m).injective
      (range_pow π _ _) = π :=
  Equiv.ext fun x => (π ^ m).injective (by
    rw [relPerm_spec ⇑(π ^ (m + 1)) ⇑(π ^ m) (π ^ (m + 1)).injective (π ^ m).injective
      (range_pow π _ _), pow_succ, Equiv.Perm.mul_apply])

/-- The rotating registration: at replay t, possibility x carries mark πᵗ x. -/
abbrev rot {n : ℕ} (π : Equiv.Perm (Fin n)) : System := ⟨Fin n, Fin n, fun x l t => l = (π ^ t) x⟩

theorem fin_two_ne {n : ℕ} (hn : 2 ≤ n) : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
  have := congrArg Fin.val h
  simp at this

theorem rot_static_iff {n : ℕ} (π : Equiv.Perm (Fin n)) : EventuallyStatic (rot π) ↔ π = 1 := by
  constructor
  · rintro ⟨N, hN⟩
    refine Equiv.ext fun x => (π ^ N).injective ?_
    have h : (π ^ N) x = (π ^ (N + 1)) x := (hN x ((π ^ N) x) (N + 1) (by omega)).2 rfl
    rw [Equiv.Perm.one_apply, h, pow_succ, Equiv.Perm.mul_apply]
  · rintro rfl
    exact ⟨0, fun x l t _ => by
      show l = ((1 : Equiv.Perm (Fin n)) ^ t) x ↔ l = ((1 : Equiv.Perm (Fin n)) ^ 0) x
      simp⟩

/-- **Native lasting permutations without S.** For every permutation π of `n ≥ 2`
possibilities, `rot π` satisfies the six without S; at every replay it registers πᵗ, the step
relative permutation is π itself (no reference data needed), and the registration never settles
unless π = 1. -/
theorem rot_native {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 2 ≤ n) :
    Sat minusS (rot π) ∧ (∀ t, Registers (rot π) t ⇑(π ^ t)) ∧
      (∀ t, relPerm ⇑(π ^ (t + 1)) ⇑(π ^ t) (π ^ (t + 1)).injective (π ^ t).injective
        (range_pow π _ _) = π) ∧ (EventuallyStatic (rot π) ↔ π = 1) := by
  refine ⟨⟨⟨_, _, fin_two_ne hn⟩, ⟨0, fun t _ x y l hx hy => (π ^ t).injective (hx.symm.trans hy)⟩,
    ⟨0, fun t _ => ⟨List.finRange n, fun _ l _ => List.mem_finRange l⟩⟩,
    ⟨0, fun t _ x l m hl hm => hl.trans hm.symm⟩, ⟨0, fun t _ x => ⟨_, rfl⟩⟩, trivial⟩,
    fun _ _ _ => Iff.rfl, fun t => relPerm_pow_succ π t, rot_static_iff π⟩

/-- Lasting spine motion driven by the native step permutation of `rot π` exists iff π is not an
involution (`LastingDynamics.spine_lasting_iff`). -/
theorem rot_lasting_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    let σ := relPerm ⇑(π ^ (t + 1)) ⇑(π ^ t) (π ^ (t + 1)).injective (π ^ t).injective
      (range_pow π _ _)
    (∃ y : E (Fin n), ∀ k,
        (replay (tau σ) (tau_skew σ) lam)^[k + 1] y ≠ (replay (tau σ) (tau_skew σ) lam)^[k] y ∧
        ‖(replay (tau σ) (tau_skew σ) lam)^[k + 1] y‖ <
          ‖(replay (tau σ) (tau_skew σ) lam)^[k] y‖) ↔ ∃ a, π (π a) ≠ a := by
  intro σ
  have hσ : σ = π := relPerm_pow_succ π t
  rw [hσ]
  exact ToE.LastingDynamics.spine_lasting_iff π hlam

/-- The stuttering rotation: the registration advances by π at every second replay. -/
abbrev stut {n : ℕ} (π : Equiv.Perm (Fin n)) : System :=
  ⟨Fin n, Fin n, fun x l t => l = (π ^ (t / 2)) x⟩

theorem stut_S_even {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) : SAt (stut π) (2 * m) :=
  fun x l h => by
    have h' : l = (π ^ (2 * m / 2)) x := h
    show l = (π ^ ((2 * m + 1) / 2)) x
    rw [show (2 * m + 1) / 2 = m by omega]
    rwa [show 2 * m / 2 = m by omega] at h'

theorem stut_S_odd {n : ℕ} (π : Equiv.Perm (Fin n)) (hπ : π ≠ 1) (m : ℕ) :
    ¬ SAt (stut π) (2 * m + 1) := by
  intro h
  apply hπ
  refine Equiv.ext fun x => (π ^ m).injective ?_
  have h1 : (π ^ ((2 * m + 1) / 2)) x = (π ^ ((2 * m + 1 + 1) / 2)) x := h x _ rfl
  rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega, pow_succ,
    Equiv.Perm.mul_apply] at h1
  rw [Equiv.Perm.one_apply]
  exact h1.symm

/-- **Native lasting permutations with S only infinitely often.** `stut π` satisfies the
weakened set `freqS`; between replays 2m + 1 and 2m + 2 the step relative permutation is π; the
registration never settles unless π = 1. -/
theorem stut_native {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 2 ≤ n) (hπ : π ≠ 1) :
    Sat freqS (stut π) ∧ ¬ Eventually (SAt (stut π)) ∧ ¬ EventuallyStatic (stut π) ∧
      ∀ m, Registers (stut π) (2 * m + 1) ⇑(π ^ m) ∧
        Registers (stut π) (2 * m + 2) ⇑(π ^ (m + 1)) := by
  have hnS : ¬ Eventually (SAt (stut π)) := fun ⟨N, hN⟩ =>
    stut_S_odd π hπ N (hN (2 * N + 1) (by omega))
  refine ⟨⟨⟨_, _, fin_two_ne hn⟩,
    ⟨0, fun t _ x y l hx hy => (π ^ (t / 2)).injective (hx.symm.trans hy)⟩,
    ⟨0, fun t _ => ⟨List.finRange n, fun _ l _ => List.mem_finRange l⟩⟩,
    ⟨0, fun t _ x l m hl hm => hl.trans hm.symm⟩, ⟨0, fun t _ x => ⟨_, rfl⟩⟩,
    fun N => ⟨2 * N, by omega, stut_S_even π N⟩⟩, hnS, fun h => hnS (ev_S_of_static h),
    fun m => ⟨fun x l => ?_, fun x l => ?_⟩⟩
  · show l = (π ^ ((2 * m + 1) / 2)) x ↔ _
    rw [show (2 * m + 1) / 2 = m by omega]
  · show l = (π ^ ((2 * m + 2) / 2)) x ↔ _
    rw [show (2 * m + 2) / 2 = m + 1 by omega]

/-! ## 10. Under the six every permutation is a possible reference -/

/-- Registration π at replay 0, the identity afterwards. -/
abbrev refSys {n : ℕ} (π : Equiv.Perm (Fin n)) : System :=
  ⟨Fin n, Fin n, fun x l t => if t = 0 then l = π x else l = x⟩

theorem refSys_range {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Set.range (id : Fin n → Fin n) = Set.range ⇑π := by
  rw [Set.range_id, π.surjective.range_eq]

/-- **Every permutation is a transient reference under the six** (generalising
`SpineInterface.cycleSys`): `refSys π` satisfies the six, registers π at replay 0 and the
identity afterwards, and the relative permutation between the settled registration and the
replay-0 reference is π⁻¹. Since every variant contains the six (`six_sub`), every permutation,
hence every cycle type, is possible as a reference in every variant. -/
theorem six_reference_any {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 2 ≤ n) :
    Sat six (refSys π) ∧ Registers (refSys π) 0 ⇑π ∧ Registers (refSys π) 1 id ∧
      relPerm id ⇑π injective_id π.injective (refSys_range π) = π⁻¹ := by
  refine ⟨Q_imp_P _ ⟨1, id, fun t ht x l => ?_, fun _ _ h => h,
    ⟨List.finRange n, fun x => List.mem_finRange x⟩, ⟨_, _, fin_two_ne hn⟩⟩,
    fun x l => ?_, fun x l => ?_, ?_⟩
  · show (if t = 0 then l = π x else l = x) ↔ l = x
    simp [show t ≠ 0 by omega]
  · show (if (0 : ℕ) = 0 then l = π x else l = x) ↔ _
    simp
  · show (if (1 : ℕ) = 0 then l = π x else l = x) ↔ _
    simp
  · refine Equiv.ext fun x => π.injective ?_
    rw [relPerm_spec id (⇑π) injective_id π.injective (refSys_range π)]
    simp

end ToE.ConditionNeighbourhood
