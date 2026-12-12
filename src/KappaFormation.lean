import Closure
import RoleSplit

/-!
# Δ₀ to κ: accumulation until a distinct countable entity registers (RTP_UPPER_LINKS, first link)

Owner definitions (20 Oct and 7 Dec 2026, EKOS gm:owner-instruction:delta0-small-change:20261020-v1):
Δ₀ acts on itself by adding a further small change until it registers as κ; registration means a
distinct countable entity; the same κ may come from different Δ₀s. Read on the registration relation
of `SixConditions.lean`, a history is the replay-indexed registration, each replay may add marks
(persistence S keeps what was added), and κ is what the history settles to.

* `kappa_formation`: if R, C and S hold at every replay and the record completes at replay N, there
  is one injective map κ with `reg x l t ↔ κ x = l` at every replay t ≥ N. The history stops changing
  at completion (`complete_absorbing`) and what it stops at is an injective map
  (`structure_iff_embedding`).
* `kappa_countable`: with A at N and O, κ takes its values in a finite list and takes at least two
  values: a distinct, countable entity.
* `same_kappa_different_origins`: two histories that differ before completion register the same κ
  after it. So κ does not determine its Δ₀, as the owner definition allows.

What stays a reading: that Δ₀ is the pre-completion registration history and its "small changes" are
the marks added at each replay. What this does not cover: the burden family and τ as κ self-action
(the later links of RTP_UPPER_LINKS).
-/

namespace ToE.KappaFormation

open ToE.SixConditions

variable (s : System)

theorem kappa_formation (hR : Always (RAt s)) (hC : Always (CAt s)) (hS : Always (SAt s))
    {N : Nat} (hF : FAt s N) :
    ∃ κ : s.Ω → s.Λ, (∀ a b, κ a = κ b → a = b) ∧ ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ κ x = l := by
  obtain ⟨κ, hinj, hκ⟩ := (ToE.RoleSplit.structure_iff_embedding s N).1 ⟨hR N, hC N, hF⟩
  exact ⟨κ, hinj, fun t ht x l => (ToE.Closure.complete_absorbing s hS hC hF t ht x l).trans (hκ x l)⟩

theorem kappa_countable (hR : Always (RAt s)) (hC : Always (CAt s)) (hS : Always (SAt s))
    {N : Nat} (hF : FAt s N) (hA : AAt s N) (hO : CondO s) :
    ∃ κ : s.Ω → s.Λ, (∀ a b, κ a = κ b → a = b) ∧ (∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ κ x = l) ∧
      (∃ L : List s.Λ, ∀ x, κ x ∈ L) ∧ ∃ a b, κ a ≠ κ b := by
  obtain ⟨κ, hinj, hκ⟩ := kappa_formation s hR hC hS hF
  obtain ⟨L, hL⟩ := hA
  obtain ⟨a, b, hab⟩ := hO
  refine ⟨κ, hinj, hκ, ⟨L, fun x => hL x (κ x) ((hκ N (Nat.le_refl N) x (κ x)).2 rfl)⟩, a, b, ?_⟩
  exact fun h => hab (hinj a b h)

/-- `false` registers first, `true` one replay later. -/
abbrev earlyFalse : System := ⟨Bool, Bool, fun x l t => l = x ∧ (x = false ∨ 1 ≤ t)⟩
/-- `true` registers first, `false` one replay later. -/
abbrev earlyTrue : System := ⟨Bool, Bool, fun x l t => l = x ∧ (x = true ∨ 1 ≤ t)⟩

theorem same_kappa_different_origins :
    Always (SAt earlyFalse) ∧ Always (SAt earlyTrue) ∧ FAt earlyFalse 1 ∧ FAt earlyTrue 1 ∧
    (∀ t, 1 ≤ t → ∀ x l, earlyFalse.reg x l t ↔ earlyTrue.reg x l t) ∧
    earlyFalse.reg false false 0 ∧ ¬ earlyTrue.reg false false 0 := by
  refine ⟨?_, ?_, fun x => ⟨x, rfl, Or.inr (Nat.le_refl 1)⟩, fun x => ⟨x, rfl, Or.inr (Nat.le_refl 1)⟩,
    ?_, ⟨rfl, Or.inl rfl⟩, ?_⟩
  · rintro t x l ⟨h1, h2⟩; exact ⟨h1, h2.imp_right (fun h => Nat.le_succ_of_le h)⟩
  · rintro t x l ⟨h1, h2⟩; exact ⟨h1, h2.imp_right (fun h => Nat.le_succ_of_le h)⟩
  · intro t ht x l
    exact ⟨fun ⟨h1, _⟩ => ⟨h1, Or.inr ht⟩, fun ⟨h1, _⟩ => ⟨h1, Or.inr ht⟩⟩
  · rintro ⟨_, h⟩
    rcases h with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)

end ToE.KappaFormation
