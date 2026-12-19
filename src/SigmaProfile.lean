import Mathlib
import NativeSigma
import ConditionLattice

/-!
# The settling permutation and the temporal profile of the six (NA-G1)

Protocol: rpnewby/GRA `docs/NA_G1_PROTOCOL.md`, committed before this file. Properties tested:
the settling permutation's cycle type, under relationships between the six.

* `sigma_not_eventual`: for every permutation `π` of `n ≥ 2` possibilities, the model `refSys π`
  (native σ = `π`) is eventually equivalent to `refSys 1` (native σ = 1). So σ, and its cycle
  type, are not invariants of eventual behaviour: σ is a quantity of the transient history.
* `refSys_profile`: when `π ≠ 1`, R, A, C and F hold at every replay of `refSys π`, and S holds at
  exactly the replays after the first.
* `same_profile`: so all models `refSys π` with `π ≠ 1` on the same possibilities have the same
  temporal profile: at every replay the same conditions of the six hold.
* `profile_blind`: within this family, any property that depends only on the temporal profile of
  the six (which of the six hold at each replay; least onsets, orders and ties are determined by
  it) takes the same value on every `refSys π` with `π ≠ 1`. For `n ≥ 3` the family contains a
  transposition and a three-cycle (an involution and a non-involution) with the same profile, so no
  profile property accepts one of these while rejecting the other.

Reading (prose, corrected after independent review, 19 December 2026). Timing relationships among
the six cannot recover the settling permutation: indistinguishability holds within the exhibited
family, and the reviewer gives an argument (not formalised) that every profile realised by a model
of the six also occurs with σ = 1, so no satisfiable profile restriction forces a non-identity
cycle type or lasting motion (a non-involutive σ). An earlier reading here claimed that any
relationship beyond the profile is "itself a generative condition", so that relationship and
seventh condition do not separate; the review found that claim unjustified: isomorphism-invariant
structural rules (for example, counting how many possibilities lose a mark at a transition) do
distinguish cycle types, and calling such a rule a seventh predicate says nothing about whether it
follows from existing laws. That question is open.
-/

namespace ToE.SigmaProfile

open ToE.SixConditions ToE.ConditionNeighbourhood ToE.NativeSigma ToE.ConditionLattice

/-- **σ is not an invariant of eventual behaviour.** -/
theorem sigma_not_eventual {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    EvEquiv (refSys π) (refSys (1 : Equiv.Perm (Fin n))) ∧
      nativeSigma (refSys_first π).2 Function.injective_id = π ∧
      nativeSigma (refSys_first (1 : Equiv.Perm (Fin n))).2 Function.injective_id = 1 := by
  have h1 := nativeSigma_any hn π
  have h2 := nativeSigma_any hn (1 : Equiv.Perm (Fin n))
  exact ⟨(six_evEquiv_iff h1.1 h2.1).2 rfl, h1.2, h2.2⟩

/-- The temporal profile of `refSys π` for `π ≠ 1`. -/
theorem refSys_profile {n : ℕ} (π : Equiv.Perm (Fin n)) (hπ : π ≠ 1) (t : ℕ) :
    RAt (refSys π) t ∧ AAt (refSys π) t ∧ CAt (refSys π) t ∧ FAt (refSys π) t ∧
      (SAt (refSys π) t ↔ t ≠ 0) := by
  refine ⟨fun x y l hx hy => ?_, ⟨List.finRange n, fun _ l _ => List.mem_finRange l⟩,
    fun x l m hl hm => ?_, fun x => ?_, ?_⟩
  · change (if t = 0 then l = π x else l = x) at hx
    change (if t = 0 then l = π y else l = y) at hy
    split_ifs at hx hy
    · exact π.injective (hx.symm.trans hy)
    · exact hx.symm.trans hy
  · change (if t = 0 then l = π x else l = x) at hl
    change (if t = 0 then m = π x else m = x) at hm
    split_ifs at hl hm <;> rw [hl, hm]
  · by_cases h : t = 0
    · exact ⟨π x, by change (if t = 0 then π x = π x else π x = x); simp [h]⟩
    · exact ⟨x, by change (if t = 0 then x = π x else x = x); simp [h]⟩
  · constructor
    · intro hS h0
      subst h0
      obtain ⟨x, hx⟩ : ∃ x, π x ≠ x := by
        by_contra hne
        push Not at hne
        exact hπ (Equiv.ext hne)
      have h1 := hS x (π x) (by change (if (0 : ℕ) = 0 then π x = π x else π x = x); simp)
      change (if (0 + 1 : ℕ) = 0 then π x = π x else π x = x) at h1
      simp at h1
      exact hx h1
    · intro ht x l hl
      change (if t = 0 then l = π x else l = x) at hl
      change (if t + 1 = 0 then l = π x else l = x)
      simp only [ht, if_false] at hl
      simpa using hl

/-- Two systems have the same temporal profile of the six. -/
def SameProfile (s s' : System) : Prop :=
  (CondO s ↔ CondO s') ∧ ∀ t, (RAt s t ↔ RAt s' t) ∧ (AAt s t ↔ AAt s' t) ∧
    (CAt s t ↔ CAt s' t) ∧ (FAt s t ↔ FAt s' t) ∧ (SAt s t ↔ SAt s' t)

theorem same_profile {n : ℕ} (π π' : Equiv.Perm (Fin n)) (hπ : π ≠ 1) (hπ' : π' ≠ 1) :
    SameProfile (refSys π) (refSys π') := by
  refine ⟨Iff.rfl, fun t => ?_⟩
  obtain ⟨r, a, c, f, s⟩ := refSys_profile π hπ t
  obtain ⟨r', a', c', f', s'⟩ := refSys_profile π' hπ' t
  exact ⟨⟨fun _ => r', fun _ => r⟩, ⟨fun _ => a', fun _ => a⟩, ⟨fun _ => c', fun _ => c⟩,
    ⟨fun _ => f', fun _ => f⟩, s.trans s'.symm⟩

/-- **Profile relations are blind to the cycle type.** -/
theorem profile_blind (Ψ : System → Prop)
    (hΨ : ∀ s s', SameProfile s s' → (Ψ s ↔ Ψ s')) {n : ℕ} (π π' : Equiv.Perm (Fin n))
    (hπ : π ≠ 1) (hπ' : π' ≠ 1) : Ψ (refSys π) ↔ Ψ (refSys π') :=
  hΨ _ _ (same_profile π π' hπ hπ')

end ToE.SigmaProfile
