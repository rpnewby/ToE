import RoleSplit

/-!
# The burden family as the residual of the structure block (RTP_UPPER_LINKS, second link)

Owner definitions: the burden family Δ_M, Δ_X, Δ_E "is the expression of residual generator identities
on κ" (7 Dec 2026). Source meanings (P1422_DELTA_BURDEN_THREE_COORDINATE_RESTORATION_v1, sha 77b47359):
Δ_M the multiplicity obligation, Δ_X the distinction-preservation obligation, Δ_E the
external-discrimination obligation. On the registration relation these are the residual failures of
the three conditions that define κ (`structure_iff_embedding`):

* `resM t` (multiplicity): possibilities carrying two different marks (C still owed);
* `resX t` (distinction preservation): pairs of different possibilities sharing a mark (R still owed);
* `resE t` (external discrimination): possibilities carrying no mark (F still owed).

Results.
* `burden_zero_iff_kappa`: all three residuals are empty at t exactly when the registration at t is
  the graph of an injective map κ. Zero burden is κ.
* `resE_shrinks`, `resM_grows`, `resX_grows`: under persistence S, external-discrimination burden can
  only be paid down; multiplicity and distinction burden, once incurred, persist.
* `only_E_under_birth_persistence`: with S at every replay and C, R from some replay on, Δ_M and Δ_X
  are empty at every replay. So under persistence from birth the whole burden is Δ_E.
* `mx_needs_late_persistence`: a history with persistence only from replay 1 on (the amendment)
  carries multiplicity burden at replay 0 and still settles to an injective κ: Δ_M and Δ_X arise only
  in a pre-persistence epoch.
* `same_kappa_different_burden`: two histories with the same κ from replay 1 on carry different
  external-discrimination burden at replay 0 (κ-equivalent, not burden-equivalent).

Reading. That the three source obligations are these three residuals is the identification made here;
the theorems are exact. Υ (the realised norm) and τ are later links and are not treated.
-/

namespace ToE.BurdenFamily

open ToE.SixConditions

variable (s : System)

def resM (t : Nat) (x : s.Ω) : Prop := ∃ l m, s.reg x l t ∧ s.reg x m t ∧ l ≠ m
def resX (t : Nat) (x y : s.Ω) : Prop := x ≠ y ∧ ∃ l, s.reg x l t ∧ s.reg y l t
def resE (t : Nat) (x : s.Ω) : Prop := ∀ l, ¬ s.reg x l t

theorem burden_zero_iff_structure (t : Nat) :
    ((∀ x, ¬ resM s t x) ∧ (∀ x y, ¬ resX s t x y) ∧ (∀ x, ¬ resE s t x)) ↔
      (RAt s t ∧ CAt s t ∧ FAt s t) := by
  constructor
  · rintro ⟨hM, hX, hE⟩
    refine ⟨fun x y l hx hy => ?_, fun x l m hl hm => ?_, fun x => ?_⟩
    · exact Classical.byContradiction fun hne => hX x y ⟨hne, l, hx, hy⟩
    · exact Classical.byContradiction fun hne => hM x ⟨l, m, hl, hm, hne⟩
    · exact Classical.byContradiction fun hno => hE x fun l hl => hno ⟨l, hl⟩
  · rintro ⟨hR, hC, hF⟩
    refine ⟨fun x ⟨l, m, hl, hm, hne⟩ => hne (hC x l m hl hm),
      fun x y ⟨hne, l, hx, hy⟩ => hne (hR x y l hx hy), fun x hE => ?_⟩
    obtain ⟨l, hl⟩ := hF x
    exact hE l hl

theorem burden_zero_iff_kappa (t : Nat) :
    ((∀ x, ¬ resM s t x) ∧ (∀ x y, ¬ resX s t x y) ∧ (∀ x, ¬ resE s t x)) ↔
      ∃ κ : s.Ω → s.Λ, (∀ a b, κ a = κ b → a = b) ∧ ∀ x l, s.reg x l t ↔ κ x = l :=
  (burden_zero_iff_structure s t).trans (ToE.RoleSplit.structure_iff_embedding s t)

theorem resE_shrinks (hS : SAt s t) (x : s.Ω) : resE s (t + 1) x → resE s t x :=
  fun h l hl => h l (hS x l hl)

theorem resM_grows (hS : SAt s t) (x : s.Ω) : resM s t x → resM s (t + 1) x :=
  fun ⟨l, m, hl, hm, hne⟩ => ⟨l, m, hS x l hl, hS x m hm, hne⟩

theorem resX_grows (hS : SAt s t) (x y : s.Ω) : resX s t x y → resX s (t + 1) x y :=
  fun ⟨hne, l, hx, hy⟩ => ⟨hne, l, hS x l hx, hS y l hy⟩

theorem persist_many (hS : Always (SAt s)) {t : Nat} :
    ∀ k x l, s.reg x l t → s.reg x l (t + k) := by
  intro k
  induction k with
  | zero => intro x l h; simpa using h
  | succ k ih => intro x l h; exact hS (t + k) x l (ih x l h)

theorem only_E_under_birth_persistence (hS : Always (SAt s)) (hC : Eventually (CAt s))
    (hR : Eventually (RAt s)) (t : Nat) :
    (∀ x, ¬ resM s t x) ∧ (∀ x y, ¬ resX s t x y) := by
  obtain ⟨N, hN⟩ := hC
  obtain ⟨M, hM⟩ := hR
  refine ⟨fun x ⟨l, m, hl, hm, hne⟩ => ?_, fun x y ⟨hne, l, hx, hy⟩ => ?_⟩
  · have := hN (t + N) (Nat.le_add_left N t)
    exact hne (this x l m (persist_many s hS N x l hl) (persist_many s hS N x m hm))
  · have := hM (t + M) (Nat.le_add_left M t)
    exact hne (this x y l (persist_many s hS M x l hx) (persist_many s hS M y l hy))

/-- At replay 0, `false` carries both marks; from replay 1 on each possibility carries its own. -/
abbrev lateStart : System :=
  ⟨Bool, Bool, fun x l t => (t = 0 ∧ x = false) ∨ (1 ≤ t ∧ l = x)⟩

theorem mx_needs_late_persistence :
    resM lateStart 0 false ∧ ¬ SAt lateStart 0 ∧ (∀ t, 1 ≤ t → SAt lateStart t) ∧
      ∀ t, 1 ≤ t → ∀ x l, lateStart.reg x l t ↔ l = x := by
  refine ⟨⟨false, true, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by decide⟩, ?_, ?_, ?_⟩
  · intro h
    rcases h false true (Or.inl ⟨rfl, rfl⟩) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  · intro t ht x l h
    rcases h with ⟨h0, _⟩ | ⟨_, hl⟩
    · omega
    · exact Or.inr ⟨by omega, hl⟩
  · intro t ht x l
    constructor
    · rintro (⟨h0, _⟩ | ⟨_, hl⟩)
      · omega
      · exact hl
    · intro hl; exact Or.inr ⟨ht, hl⟩

/-- Both possibilities register at replay 1. -/
abbrev lateBoth : System := ⟨Bool, Bool, fun x l t => l = x ∧ 1 ≤ t⟩
/-- `false` registers at replay 0, `true` at replay 1. -/
abbrev earlyOne : System := ⟨Bool, Bool, fun x l t => l = x ∧ (x = false ∨ 1 ≤ t)⟩

theorem same_kappa_different_burden :
    (∀ t, 1 ≤ t → ∀ x l, lateBoth.reg x l t ↔ earlyOne.reg x l t) ∧
    resE lateBoth 0 false ∧ ¬ resE earlyOne 0 false := by
  refine ⟨fun t ht x l => ⟨fun ⟨h1, _⟩ => ⟨h1, Or.inr ht⟩, fun ⟨h1, _⟩ => ⟨h1, ht⟩⟩,
    fun l ⟨_, h⟩ => absurd h (by decide), fun h => h false ⟨rfl, Or.inl rfl⟩⟩

end ToE.BurdenFamily
