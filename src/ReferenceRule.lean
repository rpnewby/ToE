import Mathlib

/-!
# NA-H1 candidate C6: which reference rule for σ? (OPS-3)

Protocol: rpnewby/GRA `docs/NA_H1_PROTOCOL.md` (PR #179), Part B, candidate C6 ("closure as the
first replay at which the record is invariant"), target OPS-3. `NativeSigma` takes as the
reference for σ the earliest replay at which the record is complete onto the settled marks, and
records that this rule is stipulated: other history-only rules, such as the latest complete
pre-settling replay, can give a different σ. This module asks what singles the earliest rule out.

Abstraction. A history is read here only through which replays are complete: `c : ℕ → Prop`
(decidable). A reference rule assigns to each history with some complete replay a replay. A rule is
*causal* when the choice of `t` can be made from the record up to `t`: any history agreeing with
`c` up to `t` gets the same choice.

* `first_causal`: the earliest-complete rule is causal.
* `latest_not_causal`: no causal rule picks, on every history, the latest complete replay before
  the first replay from which every replay is complete (settling): two histories agree up to
  replay 0, yet their latest pre-settling complete replays are 0 and 2.
* `second_causal`: the second complete replay is also a causal rule, and it differs from the first
  on a history with two complete replays (`second_ne_first`). So causality does not single out
  the earliest rule.
* `first_least`: the earliest rule is the least of all rules that return a complete replay.

Reading. The causality requirement (the reference must be fixed by the record available when it
is chosen) rules out the "latest" rule the earlier review raised, but not every alternative;
what selects the earliest rule is minimality (choose as soon as the record allows). So C6
relocates the OPS-3 stipulation to "the reference is fixed causally and as early as possible".
That is a principle, not a theorem of the six.

Classification: relocation (C6, OPS-3) with a no-go for the latest rule.
-/

namespace ToE.ReferenceRule

open Classical

/-- A rule is causal: agreement with `c` up to the chosen replay preserves the choice. -/
def Causal (R : (ℕ → Prop) → ℕ) (D : (ℕ → Prop) → Prop) : Prop :=
  ∀ c, D c → ∀ c', D c' → (∀ s ≤ R c, (c s ↔ c' s)) → R c' = R c

/-- Histories with some complete replay. -/
def HasComplete (c : ℕ → Prop) : Prop := ∃ t, c t

/-- The earliest complete replay (0 if none). -/
noncomputable def first (c : ℕ → Prop) : ℕ := if h : ∃ t, c t then Nat.find h else 0

theorem first_spec {c : ℕ → Prop} (h : ∃ t, c t) : c (first c) := by
  rw [first, dif_pos h]; exact Nat.find_spec h

theorem first_min {c : ℕ → Prop} (h : ∃ t, c t) {t : ℕ} (ht : c t) : first c ≤ t := by
  rw [first, dif_pos h]; exact Nat.find_min' h ht

/-- **The earliest rule is causal.** -/
theorem first_causal : Causal first HasComplete := by
  intro c hc c' hc' hag
  have h1 : c' (first c) := (hag _ le_rfl).1 (first_spec hc)
  apply le_antisymm (first_min hc' h1)
  by_contra hlt
  push Not at hlt
  have h2 : c (first c') := (hag _ hlt.le).2 (first_spec hc')
  exact absurd (first_min hc h2) (not_le.2 hlt)

/-- **The earliest rule is the least rule returning a complete replay.** -/
theorem first_least (R : (ℕ → Prop) → ℕ) (hR : ∀ c, HasComplete c → c (R c)) (c : ℕ → Prop)
    (hc : HasComplete c) : first c ≤ R c :=
  first_min hc (hR c hc)

/-- Two histories: complete at 0 only before settling at 2, and complete at 0 and 2 before
settling at 4. -/
def h1 (t : ℕ) : Prop := t = 0 ∨ 2 ≤ t
def h2 (t : ℕ) : Prop := t = 0 ∨ t = 2 ∨ 4 ≤ t

/-- "Latest complete replay before settling", stated as a property of a chosen replay. -/
def IsLatestBefore (c : ℕ → Prop) (N t : ℕ) : Prop :=
  t < N ∧ c t ∧ (∀ s, N ≤ s → c s) ∧ ¬ c (N - 1) ∧ ∀ s, t < s → s < N → ¬ c s

theorem h1_latest : IsLatestBefore h1 2 0 := by
  refine ⟨by norm_num, Or.inl rfl, fun s hs => Or.inr hs, ?_, ?_⟩
  · simp [h1]
  · intro s hs hs2; simp only [h1]; omega

theorem h2_latest : IsLatestBefore h2 4 2 := by
  refine ⟨by norm_num, Or.inr (Or.inl rfl), fun s hs => Or.inr (Or.inr hs), ?_, ?_⟩
  · simp [h2]
  · intro s hs hs2; simp only [h2]; omega

/-- **No causal rule picks the latest pre-settling complete replay.** The two histories agree at
replay 0, where a causal choice of 0 for the first forces 0 for the second, whose latest is 2. -/
theorem latest_not_causal (R : (ℕ → Prop) → ℕ) (hR : Causal R HasComplete)
    (hpick : R h1 = 0) : R h2 = 0 ∧ ¬ IsLatestBefore h2 4 0 := by
  refine ⟨?_, ?_⟩
  · rw [← hpick]
    refine hR h1 ⟨0, Or.inl rfl⟩ h2 ⟨0, Or.inl rfl⟩ (fun s hs => ?_)
    rw [hpick] at hs
    have : s = 0 := by omega
    subst this; simp [h1, h2]
  · rintro ⟨-, -, -, -, h⟩
    exact h 2 (by norm_num) (by norm_num) (Or.inr (Or.inl rfl))

/-- The second complete replay (0 if none). -/
noncomputable def second (c : ℕ → Prop) : ℕ :=
  if h : ∃ t, first c < t ∧ c t then Nat.find h else 0

/-- **The second rule is causal too.** -/
theorem second_causal :
    Causal second (fun c => HasComplete c ∧ ∃ t, first c < t ∧ c t) := by
  rintro c ⟨hc, hc2⟩ c' ⟨hc', hc2'⟩ hag
  have hs := Nat.find_spec hc2
  have hsec : second c = Nat.find hc2 := by rw [second, dif_pos hc2]
  have hsec' : second c' = Nat.find hc2' := by rw [second, dif_pos hc2']
  have hfirst : first c' = first c := by
    apply first_causal c hc c' hc'
    intro s hs'
    exact hag s (le_trans hs' (by rw [hsec]; exact hs.1.le))
  rw [hsec', hsec]
  apply le_antisymm
  · apply Nat.find_min' hc2'
    refine ⟨by rw [hfirst]; exact hs.1, (hag _ (by rw [hsec])).1 hs.2⟩
  · by_contra hlt
    push Not at hlt
    have hs' := Nat.find_spec hc2'
    have : c (Nat.find hc2') := (hag _ (by rw [hsec]; exact hlt.le)).2 hs'.2
    exact absurd (Nat.find_min' hc2 ⟨by rw [← hfirst]; exact hs'.1, this⟩) (not_le.2 hlt)

theorem second_ne_first : second h2 ≠ first h2 := by
  have hf : first h2 = 0 := by
    have := first_min (c := h2) ⟨0, Or.inl rfl⟩ (Or.inl rfl)
    omega
  have hex : ∃ t, first h2 < t ∧ h2 t := ⟨2, by rw [hf]; norm_num, Or.inr (Or.inl rfl)⟩
  have hs := Nat.find_spec hex
  rw [second, dif_pos hex]
  intro h
  rw [h] at hs
  exact lt_irrefl _ hs.1

end ToE.ReferenceRule
