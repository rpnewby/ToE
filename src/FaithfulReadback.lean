import SixConditions

/-!
# What a readable record forces: five of the six, and not C (FND-1)

`SixConditions.P_iff_Q` characterises the six by Q, a retained finite count. Q mirrors the
six clause by clause, so it confirms nothing independently. Here the prior is weaker and
stated without κ: a record that from some replay on stays the same, registers every
possibility, uses finitely many marks, holds at least two possibilities, and can be read back
without error by one reader D : Λ → Ω.

* `readback_five`: a readable record gives O and, from some replay on, R, A, F and S. R is the
  one derived step: a faithful reader cannot give one mark two readings, so no two
  possibilities share a mark.
* `readback_not_C`: it does not give C. The independence countermodel for C, where each of two
  possibilities carries two marks, is a readable record.
* `Q_iff_readback_C`: Q holds exactly when the record is readable and C holds from some
  replay on.

Reading. Given the Readback prior, O holds and R, A, F and S hold from some replay on; C alone
among the six can fail, even eventually. Q is equivalent to Readback together with eventual C.
C says the record is a function; with persistence and totality it prevents further additions
while it holds (`Closure.absorbing_needs_C`). The prior is stated, not derived, and is stronger
than the five it yields taken together: its uniform list of marks and its stabilisation of the
whole record do not follow from O, R, A, F and S. Classification: decomposition. O and F are
direct clauses of the prior; A follows from the uniform list and S from stabilisation; R is
derived; C is shown independent of it.
-/

namespace ToE.FaithfulReadback

open ToE.SixConditions

/-- A lasting, complete, finite record of at least two possibilities, read back without error. -/
def Readback (s : System) : Prop :=
  CondO s ∧ ∃ (N : Nat) (D : s.Λ → s.Ω) (L : List s.Λ), ∀ t, N ≤ t →
    (∀ x l, s.reg x l t ↔ s.reg x l N) ∧ (∀ x, ∃ l, s.reg x l t) ∧
    (∀ x l, s.reg x l t → D l = x) ∧ (∀ x l, s.reg x l t → l ∈ L)

theorem readback_five (s : System) (h : Readback s) :
    CondO s ∧ Eventually (RAt s) ∧ Eventually (AAt s) ∧ Eventually (FAt s) ∧
      Eventually (SAt s) := by
  obtain ⟨hO, N, D, L, hr⟩ := h
  refine ⟨hO, ⟨N, ?_⟩, ⟨N, ?_⟩, ⟨N, ?_⟩, ⟨N, ?_⟩⟩
  · intro t ht x y l hx hy
    exact ((hr t ht).2.2.1 x l hx).symm.trans ((hr t ht).2.2.1 y l hy)
  · intro t ht
    exact ⟨L, (hr t ht).2.2.2⟩
  · intro t ht
    exact (hr t ht).2.1
  · intro t ht x l hx
    exact ((hr (t + 1) (Nat.le_succ_of_le ht)).1 x l).2 (((hr t ht).1 x l).1 hx)

theorem readback_not_C : Readback mC ∧ ¬ Eventually (CAt mC) := by
  refine ⟨⟨⟨false, true, by decide⟩, 0, fun l => decide (2 ≤ l), [0, 1, 2, 3], ?_⟩,
    independence_C.2.2.2.1⟩
  intro t _
  refine ⟨fun _ _ => Iff.rfl, fun x => ⟨if x then 2 else 0, Or.inl rfl⟩, ?_, ?_⟩
  · intro x l h
    cases x <;> simp at h <;> rcases h with rfl | rfl <;> decide
  · intro x l h
    cases x <;> simp at h <;> rcases h with rfl | rfl <;> simp

theorem Q_iff_readback_C (s : System) : Q s ↔ Readback s ∧ Eventually (CAt s) := by
  classical
  constructor
  · intro hQ
    have hC : Eventually (CAt s) := (Q_imp_P s hQ).2.2.2.1
    obtain ⟨N, κ, hg, hinj, ⟨L, hL⟩, ⟨a, b, hab⟩⟩ := hQ
    let D : s.Λ → s.Ω := fun l => if h : ∃ x, κ x = l then Classical.choose h else a
    have hD : ∀ x, D (κ x) = x := by
      intro x
      have h : ∃ y, κ y = κ x := ⟨x, rfl⟩
      show (if h' : ∃ y, κ y = κ x then Classical.choose h' else a) = x
      rw [dif_pos h]
      exact hinj _ _ (Classical.choose_spec h)
    refine ⟨⟨⟨a, b, fun h => hab (h ▸ rfl)⟩, N, D, L, fun t ht => ⟨?_, ?_, ?_, ?_⟩⟩, hC⟩
    · intro x l
      rw [hg t ht x l, hg N (Nat.le_refl N) x l]
    · intro x
      exact ⟨κ x, (hg t ht x (κ x)).2 rfl⟩
    · intro x l h
      rw [(hg t ht x l).1 h]
      exact hD x
    · intro x l h
      rw [(hg t ht x l).1 h]
      exact hL x
  · rintro ⟨h, hC⟩
    obtain ⟨hO, hR, hA, hF, hS⟩ := readback_five s h
    exact P_imp_Q s ⟨hO, hR, hA, hC, hF, hS⟩

end ToE.FaithfulReadback
