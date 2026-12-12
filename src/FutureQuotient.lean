import Mathlib
import ScaleSpaces

/-!
# Future quotients and the first-run recipient

This file works on the open obligation "first-run R_omega classification": build the
one-generator first run, decide whether its raw iteration algebra is initial, and classify every
recipient that a retained/future profile can produce from it.

## The general principle (owner's proposal)

For a type `X` with a step `f : X → X` and a readout `r : X → O`, two states are
*future-equivalent* when no future history tells them apart:
`futureEquiv f r x y := ∀ n, r (f^[n] x) = r (f^[n] y)`.
* `futureEquiv_equivalence`, `futureEquiv_step`, `futureEquiv_readout`: it is an equivalence,
  a congruence for the step, and refines the readout.
* `le_futureEquiv`, `futureEquiv_iff_exists_congr`: it is the coarsest such relation
  (Myhill–Nerode universal property).
* `Recipient f r` is the quotient, with induced `Recipient.step` and `Recipient.readout`;
  `Recipient.reduced`: in the quotient, states with the same future readouts are equal.
* `gauge_futureEquiv`, `gauge_descends_to_id`: any re-presentation of states commuting with the
  step and preserving the readout is invisible in the quotient (it descends to the identity).

## The first run

* `nat_initial`: (ℕ, 0, succ) is initial among pointed unary algebras: the raw one-generator
  iteration algebra is initial. `orbit_initial`: for a run in any `X`, the orbit map is the
  unique such morphism.
* `classify`: every congruence of (ℕ, succ) is either equality or `tailRel m p` for some
  `p > 0`: `a = b`, or `a, b ≥ m` and `a ≡ b [MOD p]`. `tailRel_congr` shows each of these
  occurs. `tailQuotientEquiv`: the tail quotient has exactly `m + p` elements.

## Recipients of the first run

For a readout `r : ℕ → O` of the first run:
* `separates_iff_not_eventuallyPeriodic`: the future profile separates points iff `r` is not
  eventually periodic.
* `recipient_dichotomy`, `recipient_classification`: either the recipient is ℕ itself
  (`Recipient ≃ ℕ`) or it is a finite eventually periodic quotient `Recipient ≃ Fin (m + p)`.
  No third recipient class exists.

## Which case does the GM contract give?

* Finite range alone does not decide it: `powTwo_separates` gives a two-valued readout whose
  future profile separates every point, so finite range at a single replay does not force a
  collapse. The exact criterion is (non-)eventual periodicity.
* `finiteState_eventuallyPeriodic`, `finite_states_not_separates`: if the readout is produced by
  a finite-state rule compatible with the step (or the states themselves form a finite set), the
  recipient is finite periodic. `single_replay_RAF_not_separates`: in particular when the run's
  states carry a registration with R, A and F at one single replay (via `finite_of_RAF`).
* Scale form of the bridge (`ScaleData` from `ScaleSpaces`: finite marks at each scale,
  refinement, separation by history): `scale_futureEquiv_iff`, `scale_separates_iff`: the combined
  future-and-scale profile identifies two times exactly when the run revisits a state; it
  separates iff the orbit is injective. The only clause used is `ScaleData.sep` (separation by
  history); finiteness and refinement are not needed for this direction.
  `first_run_scale_free`: on the free first run (ℕ, succ, from 0) every scale-form registration
  gives the recipient ℕ. `single_scale_closed_periodic`: at any single scale whose marks are
  updated by a rule of their own (the scale is closed under the step) the recipient is finite
  periodic. `dyadicMod` is a scale registration of ℕ in which every single scale is closed (so
  finite periodic) while the whole scale profile gives ℕ: both halves hold at once.

## What stays open

Whether the GM contract *forces* a scale-form registration of the first run's states (that is,
the bridge clause `sep`, separation by history) is not proved here: it is a hypothesis. Given it,
the free Nat recipient is derived, not chosen. Without it, i.e. with a single fixed replay under
R, A, F, or any finite-state readout, the recipient is finite periodic. A finite-range readout at
one replay that is not finite-state is not settled by the contract: either case can occur.
-/

namespace ToE.FutureQuotient

open Function

/-! ## 1. General theory -/

section General

variable {X O : Type*} (f : X → X) (r : X → O)

/-- Two states are future-equivalent when every future readout agrees. -/
def futureEquiv (x y : X) : Prop := ∀ n : ℕ, r (f^[n] x) = r (f^[n] y)

theorem futureEquiv_refl (x : X) : futureEquiv f r x x := fun _ => rfl

theorem futureEquiv_equivalence : Equivalence (futureEquiv f r) :=
  ⟨futureEquiv_refl f r, fun h n => (h n).symm, fun h₁ h₂ n => (h₁ n).trans (h₂ n)⟩

/-- Future equivalence is a congruence for the step. -/
theorem futureEquiv_step {x y : X} (h : futureEquiv f r x y) :
    futureEquiv f r (f x) (f y) := by
  intro n
  have := h (n + 1)
  rwa [iterate_succ_apply, iterate_succ_apply] at this

/-- Future equivalence refines the readout. -/
theorem futureEquiv_readout {x y : X} (h : futureEquiv f r x y) : r x = r y := h 0

/-- Myhill–Nerode: every congruence for the step that refines the readout is contained in
future equivalence. -/
theorem le_futureEquiv (c : X → X → Prop) (hf : ∀ x y, c x y → c (f x) (f y))
    (hr : ∀ x y, c x y → r x = r y) {x y : X} (h : c x y) : futureEquiv f r x y := by
  intro n
  induction n generalizing x y with
  | zero => exact hr x y h
  | succ n ih => rw [iterate_succ_apply, iterate_succ_apply]; exact ih (hf x y h)

/-- Future equivalence is the coarsest step-congruence refining the readout. -/
theorem futureEquiv_iff_exists_congr (x y : X) :
    futureEquiv f r x y ↔ ∃ c : X → X → Prop, (∀ a b, c a b → c (f a) (f b)) ∧
      (∀ a b, c a b → r a = r b) ∧ c x y :=
  ⟨fun h => ⟨futureEquiv f r, fun _ _ => futureEquiv_step f r,
      fun _ _ => futureEquiv_readout f r, h⟩,
    fun ⟨c, hf, hr, h⟩ => le_futureEquiv f r c hf hr h⟩

/-- The setoid of future equivalence. -/
def futureSetoid : Setoid X := ⟨futureEquiv f r, futureEquiv_equivalence f r⟩

/-- The recipient: the space of distinguishable futures. -/
def Recipient : Type _ := Quotient (futureSetoid f r)

namespace Recipient

/-- The class of a state. -/
def mk (x : X) : Recipient f r := Quotient.mk (futureSetoid f r) x

/-- The induced step. -/
def step : Recipient f r → Recipient f r :=
  Quotient.map f (fun _ _ h => futureEquiv_step f r h)

/-- The induced readout. -/
def readout : Recipient f r → O :=
  Quotient.lift r (fun _ _ h => futureEquiv_readout f r h)

theorem step_mk (x : X) : step f r (mk f r x) = mk f r (f x) := rfl

theorem readout_mk (x : X) : readout f r (mk f r x) = r x := rfl

theorem mk_eq_iff (x y : X) : mk f r x = mk f r y ↔ futureEquiv f r x y := Quotient.eq

theorem mk_surjective : Surjective (mk f r) := Quotient.mk_surjective

theorem step_iterate_mk (n : ℕ) (x : X) : (step f r)^[n] (mk f r x) = mk f r (f^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; rfl

/-- The recipient is reduced: two classes with the same future readouts are equal. -/
theorem reduced (q q' : Recipient f r)
    (h : ∀ n, readout f r ((step f r)^[n] q) = readout f r ((step f r)^[n] q')) : q = q' := by
  obtain ⟨x, rfl⟩ := mk_surjective f r q
  obtain ⟨y, rfl⟩ := mk_surjective f r q'
  rw [mk_eq_iff]
  intro n
  have := h n
  rwa [step_iterate_mk, step_iterate_mk, readout_mk, readout_mk] at this

end Recipient

/-- A re-presentation (gauge) commuting with the step and preserving the readout identifies each
state with its image. -/
theorem gauge_futureEquiv (g : X → X) (hgf : ∀ x, g (f x) = f (g x))
    (hgr : ∀ x, r (g x) = r x) (x : X) : futureEquiv f r (g x) x := by
  intro n
  have hc : Function.Commute g f := hgf
  rw [← hc.iterate_right n x, hgr]

/-- Such a re-presentation descends to the identity on the recipient. -/
theorem gauge_descends_to_id (g : X → X) (hgf : ∀ x, g (f x) = f (g x))
    (hgr : ∀ x, r (g x) = r x) (x : X) : Recipient.mk f r (g x) = Recipient.mk f r x :=
  (Recipient.mk_eq_iff f r _ _).2 (gauge_futureEquiv f r g hgf hgr x)

/-- And it preserves future equivalence in both directions. -/
theorem gauge_preserves (g : X → X) (hgf : ∀ x, g (f x) = f (g x))
    (hgr : ∀ x, r (g x) = r x) (x y : X) :
    futureEquiv f r (g x) (g y) ↔ futureEquiv f r x y := by
  have e := futureEquiv_equivalence f r
  have hx := gauge_futureEquiv f r g hgf hgr x
  have hy := gauge_futureEquiv f r g hgf hgr y
  exact ⟨fun h => e.trans (e.symm hx) (e.trans h hy),
    fun h => e.trans hx (e.trans h (e.symm hy))⟩

end General

/-! ## 2. The first run: initiality and congruences of (ℕ, succ) -/

/-- (ℕ, 0, succ) is initial among pointed unary algebras. -/
theorem nat_initial {A : Type*} (a : A) (g : A → A) :
    ∃! h : ℕ → A, h 0 = a ∧ ∀ n, h (n + 1) = g (h n) := by
  refine ⟨fun n => g^[n] a, ⟨rfl, fun n => iterate_succ_apply' g n a⟩, ?_⟩
  rintro h ⟨h0, hs⟩
  funext n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hs, ih, iterate_succ_apply']

/-- For a run from `x₀` in any state space, the orbit map is the unique morphism from ℕ. -/
theorem orbit_initial {X : Type*} (f : X → X) (x₀ : X) (h : ℕ → X)
    (h0 : h 0 = x₀) (hs : ∀ n, h (n + 1) = f (h n)) : h = fun n => f^[n] x₀ := by
  obtain ⟨u, -, hu⟩ := nat_initial x₀ f
  exact (hu h ⟨h0, hs⟩).trans (hu (fun n => f^[n] x₀) ⟨rfl, fun n => iterate_succ_apply' f n x₀⟩).symm

theorem succ_iterate (n x : ℕ) : Nat.succ^[n] x = x + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih]; rfl

/-- A congruence of the successor algebra. -/
structure SuccCongr (c : ℕ → ℕ → Prop) : Prop where
  equiv : Equivalence c
  succ : ∀ a b, c a b → c (a + 1) (b + 1)

/-- The eventually periodic congruence with preperiod `m` and period `p`. -/
def tailRel (m p : ℕ) (a b : ℕ) : Prop := a = b ∨ (m ≤ a ∧ m ≤ b ∧ a ≡ b [MOD p])

theorem SuccCongr.shift {c : ℕ → ℕ → Prop} (hc : SuccCongr c) {a b : ℕ} (h : c a b) (k : ℕ) :
    c (a + k) (b + k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact hc.succ _ _ ih

/-- Each tail relation is a congruence of (ℕ, succ). -/
theorem tailRel_congr (m p : ℕ) : SuccCongr (tailRel m p) := by
  refine ⟨⟨fun a => Or.inl rfl, ?_, ?_⟩, ?_⟩
  · rintro a b (h | ⟨ha, hb, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨hb, ha, h.symm⟩
  · rintro a b c (rfl | ⟨ha, hb, h⟩) (rfl | ⟨hb', hc, h'⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb', hc, h'⟩
    · exact Or.inr ⟨ha, hb, h⟩
    · exact Or.inr ⟨ha, hc, h.trans h'⟩
  · rintro a b (rfl | ⟨ha, hb, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega, h.add_right 1⟩

/-- **Classification of congruences of the first run.** Every congruence of (ℕ, succ) is
equality or an eventually periodic tail relation with positive period. -/
theorem classify {c : ℕ → ℕ → Prop} (hc : SuccCongr c) :
    (∀ a b, c a b → a = b) ∨ ∃ m p, 0 < p ∧ ∀ a b, c a b ↔ tailRel m p a b := by
  classical
  by_cases hne : ∃ a b, a ≠ b ∧ c a b
  swap
  · left
    intro a b h
    by_contra hab
    exact hne ⟨a, b, hab, h⟩
  right
  have hP : ∃ a, ∃ b, a < b ∧ c a b := by
    obtain ⟨a, b, hab, h⟩ := hne
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨a, b, hlt, h⟩
    · exact ⟨b, a, hlt, hc.equiv.symm h⟩
  set m := Nat.find hP with hm_def
  have hm_min : ∀ a b, a ≠ b → c a b → m ≤ a := by
    intro a b hab h
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact Nat.find_min' hP ⟨b, hlt, h⟩
    · exact le_trans (Nat.find_min' hP ⟨a, hlt, hc.equiv.symm h⟩) hlt.le
  have hQ : ∃ d, 0 < d ∧ c m (m + d) := by
    obtain ⟨b, hb, h⟩ := Nat.find_spec hP
    refine ⟨b - m, by omega, ?_⟩
    rwa [Nat.add_sub_cancel' hb.le]
  set p := Nat.find hQ with hp_def
  have hp : 0 < p := (Nat.find_spec hQ).1
  have hmp : c m (m + p) := (Nat.find_spec hQ).2
  have hp_min : ∀ d, 0 < d → c m (m + d) → p ≤ d := fun d hd h => Nat.find_min' hQ ⟨hd, h⟩
  -- every state at or after m is equivalent to its representative in [m, m + p)
  have hred : ∀ k, c (m + k) (m + k % p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < p
      · rw [Nat.mod_eq_of_lt hk]; exact hc.equiv.refl _
      · have hk' : p ≤ k := not_lt.mp hk
        have h1 : c (m + (k - p)) (m + (k - p) % p) := ih (k - p) (by omega)
        have h2 : c (m + (k - p)) (m + k) := by
          have := hc.shift hmp (k - p)
          have e : m + p + (k - p) = m + k := by omega
          rwa [e] at this
        rw [Nat.mod_eq_sub_mod hk']
        exact hc.equiv.trans (hc.equiv.symm h2) h1
  -- distinct representatives are not identified
  have hsep_lt : ∀ u v, u < v → v < p → ¬ c (m + u) (m + v) := by
    intro u v huv hvp h
    have h1 := hc.shift h (p - v)
    have e1 : m + v + (p - v) = m + p := by omega
    rw [e1] at h1
    have h2 : c m (m + (u + (p - v))) := by
      have := hc.equiv.trans h1 (hc.equiv.symm hmp)
      have e2 : m + u + (p - v) = m + (u + (p - v)) := by omega
      rw [e2] at this
      exact hc.equiv.symm this
    have := hp_min _ (by omega) h2
    omega
  have hsep : ∀ u v, u < p → v < p → c (m + u) (m + v) → u = v := by
    intro u v hu hv h
    rcases lt_trichotomy u v with huv | huv | huv
    · exact absurd h (hsep_lt u v huv hv)
    · exact huv
    · exact absurd (hc.equiv.symm h) (hsep_lt v u huv hu)
  refine ⟨m, p, hp, fun a b => ⟨?_, ?_⟩⟩
  · intro h
    by_cases hab : a = b
    · exact Or.inl hab
    have ha := hm_min a b hab h
    have hb := hm_min b a (Ne.symm hab) (hc.equiv.symm h)
    have ra := hred (a - m)
    have rb := hred (b - m)
    rw [Nat.add_sub_cancel' ha] at ra
    rw [Nat.add_sub_cancel' hb] at rb
    have hrep : c (m + (a - m) % p) (m + (b - m) % p) :=
      hc.equiv.trans (hc.equiv.symm ra) (hc.equiv.trans h rb)
    have heq := hsep _ _ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hrep
    refine Or.inr ⟨ha, hb, ?_⟩
    have : (a - m) ≡ (b - m) [MOD p] := heq
    have := this.add_right m
    rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at this
  · rintro (rfl | ⟨ha, hb, hmod⟩)
    · exact hc.equiv.refl _
    have hmod' : (a - m) ≡ (b - m) [MOD p] := by
      apply Nat.ModEq.add_right_cancel' m
      rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
    have ra := hred (a - m)
    have rb := hred (b - m)
    rw [Nat.add_sub_cancel' ha] at ra
    rw [Nat.add_sub_cancel' hb] at rb
    have e : (a - m) % p = (b - m) % p := hmod'
    rw [e] at ra
    exact hc.equiv.trans ra (hc.equiv.symm rb)

theorem tailRel_rep {m p : ℕ} (hp : 0 < p) (a : ℕ) : ∃ k, k < m + p ∧ tailRel m p a k := by
  by_cases ha : a < m
  · exact ⟨a, by omega, Or.inl rfl⟩
  · rw [not_lt] at ha
    refine ⟨m + (a - m) % p, by have := Nat.mod_lt (a - m) hp; omega, Or.inr ⟨ha, by omega, ?_⟩⟩
    have h1 : (a - m) ≡ (a - m) % p [MOD p] := (Nat.mod_modEq _ _).symm
    have := h1.add_right m
    rwa [Nat.sub_add_cancel ha, add_comm ((a - m) % p) m] at this

theorem tailRel_rep_unique {m p k k' : ℕ} (hk : k < m + p) (hk' : k' < m + p)
    (h : tailRel m p k k') : k = k' := by
  rcases h with h | ⟨h1, h2, hmod⟩
  · exact h
  · have hmod' : (k - m) ≡ (k' - m) [MOD p] := by
      apply Nat.ModEq.add_right_cancel' m
      rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
    have e : (k - m) % p = (k' - m) % p := hmod'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    omega

/-- The tail setoid. -/
def tailSetoid (m p : ℕ) : Setoid ℕ := ⟨tailRel m p, (tailRel_congr m p).equiv⟩

/-- The tail quotient has exactly `m + p` elements. -/
noncomputable def tailQuotientEquiv (m p : ℕ) (hp : 0 < p) :
    Quotient (tailSetoid m p) ≃ Fin (m + p) :=
  (Equiv.ofBijective (fun i : Fin (m + p) => Quotient.mk (tailSetoid m p) i.val)
    ⟨fun i j h => Fin.ext (tailRel_rep_unique i.isLt j.isLt (Quotient.exact h)),
     fun q => by
      induction q using Quotient.inductionOn with
      | h a =>
        obtain ⟨k, hk, hak⟩ := tailRel_rep (m := m) hp a
        exact ⟨⟨k, hk⟩, Quotient.sound ((tailRel_congr m p).equiv.symm hak)⟩⟩).symm

/-! ## 3. The recipient dichotomy for the first run -/

section Recipients

variable {O : Type*} (r : ℕ → O)

/-- The future profile of the readout separates points. -/
def Separates : Prop := ∀ x y, futureEquiv Nat.succ r x y → x = y

/-- The readout is eventually periodic. -/
def EventuallyPeriodic : Prop := ∃ m p, 0 < p ∧ ∀ x, m ≤ x → r (x + p) = r x

theorem futureEquiv_nat_iff (x y : ℕ) : futureEquiv Nat.succ r x y ↔ ∀ n, r (x + n) = r (y + n) := by
  unfold futureEquiv
  simp only [succ_iterate]

theorem succCongr_futureEquiv : SuccCongr (futureEquiv Nat.succ r) :=
  ⟨futureEquiv_equivalence _ _, fun _ _ h => futureEquiv_step Nat.succ r h⟩

/-- The future profile separates points exactly when the readout is not eventually periodic. -/
theorem separates_iff_not_eventuallyPeriodic : Separates r ↔ ¬ EventuallyPeriodic r := by
  constructor
  · rintro hs ⟨m, p, hp, hper⟩
    have : futureEquiv Nat.succ r m (m + p) := by
      rw [futureEquiv_nat_iff]
      intro n
      rw [Nat.add_right_comm, hper (m + n) (by omega)]
    have := hs _ _ this
    omega
  · intro hnp x y h
    by_contra hxy
    rw [futureEquiv_nat_iff] at h
    apply hnp
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · refine ⟨x, y - x, by omega, fun z hz => ?_⟩
      have := h (z - x)
      have e1 : x + (z - x) = z := by omega
      have e2 : y + (z - x) = z + (y - x) := by omega
      rw [e1, e2] at this
      exact this.symm
    · refine ⟨y, x - y, by omega, fun z hz => ?_⟩
      have := h (z - y)
      have e1 : y + (z - y) = z := by omega
      have e2 : x + (z - y) = z + (x - y) := by omega
      rw [e1, e2] at this
      exact this

/-- **Recipient dichotomy.** Either the future profile separates points, or the recipient
congruence is an eventually periodic tail relation. -/
theorem recipient_dichotomy :
    Separates r ∨ ∃ m p, 0 < p ∧ ∀ a b, futureEquiv Nat.succ r a b ↔ tailRel m p a b :=
  classify (succCongr_futureEquiv r)

/-- The two cases are exclusive. -/
theorem recipient_dichotomy_exclusive (h : Separates r) :
    ¬ ∃ m p, 0 < p ∧ ∀ a b, futureEquiv Nat.succ r a b ↔ tailRel m p a b := by
  rintro ⟨m, p, hp, hiff⟩
  have := h m (m + p) ((hiff _ _).2 (Or.inr ⟨le_rfl, by omega, by simp [Nat.ModEq]⟩))
  omega

/-- **Recipient classification.** The first-run recipient is either ℕ or finite with
`m + p` elements, eventually periodic. -/
theorem recipient_classification :
    Nonempty (Recipient Nat.succ r ≃ ℕ) ∨
      ∃ m p, 0 < p ∧ Nonempty (Recipient Nat.succ r ≃ Fin (m + p)) := by
  rcases recipient_dichotomy r with h | ⟨m, p, hp, hiff⟩
  · left
    refine ⟨(Equiv.ofBijective (Recipient.mk Nat.succ r) ⟨fun x y hxy => ?_,
      Recipient.mk_surjective _ _⟩).symm⟩
    exact h x y ((Recipient.mk_eq_iff _ _ x y).1 hxy)
  · right
    refine ⟨m, p, hp, ⟨(Quotient.congr (Equiv.refl ℕ) (fun a b => hiff a b)).trans
      (tailQuotientEquiv m p hp)⟩⟩

end Recipients

/-! ## 4. Which case the GM contract gives -/

/-- A readout produced by a finite-state rule compatible with the step is eventually
periodic. -/
theorem finiteState_eventuallyPeriodic {S O : Type*} [Finite S] (s : ℕ → S) (δ : S → S)
    (hs : ∀ n, s (n + 1) = δ (s n)) (o : S → O) : EventuallyPeriodic (o ∘ s) := by
  obtain ⟨i, j, hij, hsij⟩ := Finite.exists_ne_map_eq_of_infinite s
  have shift : ∀ a b, s a = s b → ∀ k, s (a + k) = s (b + k) := by
    intro a b h k
    induction k with
    | zero => exact h
    | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, hs, hs, ih]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨i, j - i, by omega, fun x hx => ?_⟩
    have := shift i j hsij (x - i)
    have e1 : i + (x - i) = x := by omega
    have e2 : j + (x - i) = x + (j - i) := by omega
    rw [e1, e2] at this
    simp only [comp_apply, this]
  · refine ⟨j, i - j, by omega, fun x hx => ?_⟩
    have := shift j i hsij.symm (x - j)
    have e1 : j + (x - j) = x := by omega
    have e2 : i + (x - j) = x + (i - j) := by omega
    rw [e1, e2] at this
    simp only [comp_apply, this]

/-- A run in a finite state space has a finite periodic recipient, whatever the readout. -/
theorem finite_states_not_separates {X O : Type*} [Finite X] (f : X → X) (x₀ : X) (r : X → O) :
    ¬ Separates (fun n => r (f^[n] x₀)) := by
  rw [separates_iff_not_eventuallyPeriodic, not_not]
  exact finiteState_eventuallyPeriodic (fun n => f^[n] x₀) f
    (fun n => iterate_succ_apply' f n x₀) r

open ToE.SixConditions ToE.ContinuumBarrier in
/-- R, A and F at one single replay for the run's states force a finite periodic recipient. -/
theorem single_replay_RAF_not_separates {O : Type*} (s : System) (t : ℕ) (hR : RAt s t)
    (hA : AAt s t) (hF : FAt s t) (f : s.Ω → s.Ω) (x₀ : s.Ω) (r : s.Ω → O) :
    ¬ Separates (fun n => r (f^[n] x₀)) := by
  have := finite_of_RAF s t hR hA hF
  exact finite_states_not_separates f x₀ r

/-- The power-of-two indicator: two values only. -/
def powTwo (n : ℕ) : Prop := ∃ k, 2 ^ k = n

theorem powTwo_finite_range : (Set.range powTwo).Finite := Set.toFinite _

/-- Finite range does not force a collapse: the power-of-two indicator separates every point
under its future profile. -/
theorem powTwo_separates : Separates powTwo := by
  rw [separates_iff_not_eventuallyPeriodic]
  rintro ⟨m, p, hp, hper⟩
  set k := m + p
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have := hper (2 ^ k) (by omega)
  obtain ⟨i, hi⟩ : ∃ i, 2 ^ i = 2 ^ k + p := by
    have h : powTwo (2 ^ k) := ⟨k, rfl⟩
    rw [← this] at h
    exact h
  have hki : k < i := by
    by_contra hle
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hle)
    omega
  have h2 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hki
  rw [pow_succ] at h2
  omega

/-! ### The scale form of the bridge -/

open ToE.ScaleSpaces

section Scale

variable {X Λ : Type}

/-- The combined scale profile of the run: at time n, all scale marks of the state. -/
def scaleProfile (D : ScaleData X Λ) (f : X → X) (x₀ : X) (n : ℕ) : ℕ → Λ :=
  fun t => D.m t (f^[n] x₀)

/-- The combined future-and-scale profile identifies two times exactly when the run is in the
same state. Only `ScaleData.sep` is used. -/
theorem scale_futureEquiv_iff (D : ScaleData X Λ) (f : X → X) (x₀ : X) (a b : ℕ) :
    futureEquiv Nat.succ (scaleProfile D f x₀) a b ↔ f^[a] x₀ = f^[b] x₀ := by
  rw [futureEquiv_nat_iff]
  constructor
  · intro h
    apply D.sep
    intro t
    have := congrFun (h 0) t
    simpa [scaleProfile] using this
  · intro h n
    funext t
    simp only [scaleProfile]
    rw [add_comm a n, add_comm b n, iterate_add_apply, iterate_add_apply, h]

/-- Under the scale-form bridge, the run's recipient is ℕ exactly when the run never revisits
a state. -/
theorem scale_separates_iff (D : ScaleData X Λ) (f : X → X) (x₀ : X) :
    Separates (scaleProfile D f x₀) ↔ Injective (fun n => f^[n] x₀) := by
  constructor
  · intro h a b hab
    exact h a b ((scale_futureEquiv_iff D f x₀ a b).2 hab)
  · intro h a b hab
    exact h ((scale_futureEquiv_iff D f x₀ a b).1 hab)

/-- **The free first run under the scale-form bridge.** For any scale registration of the free
first run (ℕ, succ) from 0, the combined future-and-scale profile separates points, so the
recipient is the free Nat object. -/
theorem first_run_scale_free (D : ScaleData ℕ Λ) :
    Separates (scaleProfile D Nat.succ 0) ∧ Nonempty (Recipient Nat.succ (scaleProfile D Nat.succ 0) ≃ ℕ) := by
  have hs : Separates (scaleProfile D Nat.succ 0) := by
    rw [scale_separates_iff]
    intro a b h
    simpa [succ_iterate] using h
  refine ⟨hs, ⟨(Equiv.ofBijective (Recipient.mk _ _) ⟨fun x y hxy => ?_,
    Recipient.mk_surjective _ _⟩).symm⟩⟩
  exact hs x y ((Recipient.mk_eq_iff _ _ x y).1 hxy)

/-- **A single closed scale.** If the scale-t marks are updated by a rule of their own (the scale
is closed under the step), the single-scale recipient is finite periodic. -/
theorem single_scale_closed_periodic (D : ScaleData X Λ) (t : ℕ) (f : X → X) (x₀ : X)
    (δ : Λ → Λ) (hδ : ∀ x, D.m t (f x) = δ (D.m t x)) :
    EventuallyPeriodic (fun n => D.m t (f^[n] x₀)) ∧ ¬ Separates (fun n => D.m t (f^[n] x₀)) := by
  have : Finite (Set.range (D.m t)) := (D.fin t).to_subtype
  let s : ℕ → Set.range (D.m t) := fun n => ⟨D.m t (f^[n] x₀), ⟨_, rfl⟩⟩
  let δ' : Set.range (D.m t) → Set.range (D.m t) := fun l =>
    ⟨δ l.1, by obtain ⟨x, hx⟩ := l.2; exact ⟨f x, by rw [hδ, hx]⟩⟩
  have hs : ∀ n, s (n + 1) = δ' (s n) := by
    intro n
    apply Subtype.ext
    show D.m t (f^[n + 1] x₀) = δ (D.m t (f^[n] x₀))
    rw [iterate_succ_apply', hδ]
  have hp := finiteState_eventuallyPeriodic s δ' hs Subtype.val
  refine ⟨hp, ?_⟩
  rw [separates_iff_not_eventuallyPeriodic, not_not]
  exact hp

/-- Each single scale has finitely many marks, so on an infinite state space R fails at every
single scale (`toSystem_not_R`); the single-scale readout has finite range. -/
theorem single_scale_finite_range (D : ScaleData X Λ) (t : ℕ) (f : X → X) (x₀ : X) :
    (Set.range (fun n => D.m t (f^[n] x₀))).Finite :=
  (D.fin t).subset (by rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩)

end Scale

/-- The dyadic residue registration of ℕ: marks `n % 2^t`. -/
def dyadicMod : ScaleData ℕ ℕ where
  m t n := n % 2 ^ t
  fin t := (Set.finite_Iio (2 ^ t)).subset (by
    rintro _ ⟨n, rfl⟩
    exact Nat.mod_lt _ (by positivity))
  r t l := l % 2 ^ t
  refine t n := (Nat.mod_mod_of_dvd n (pow_dvd_pow 2 (Nat.le_succ t))).symm
  sep x y h := by
    have hx : x < 2 ^ (x + y) := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hy : y < 2 ^ (x + y) := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have := h (x + y)
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- In the dyadic registration every single scale is closed under succ, hence finite periodic,
while the whole scale profile gives the free Nat recipient. -/
theorem dyadicMod_both (t : ℕ) :
    ¬ Separates (fun n => dyadicMod.m t (Nat.succ^[n] 0)) ∧
      Separates (scaleProfile dyadicMod Nat.succ 0) := by
  refine ⟨(single_scale_closed_periodic dyadicMod t Nat.succ 0 (fun l => (l + 1) % 2 ^ t)
    (fun x => ?_)).2, (first_run_scale_free dyadicMod).1⟩
  show (x + 1) % 2 ^ t = (x % 2 ^ t + 1) % 2 ^ t
  rw [Nat.add_mod x 1, Nat.add_mod (x % 2 ^ t) 1, Nat.mod_mod]

end ToE.FutureQuotient
