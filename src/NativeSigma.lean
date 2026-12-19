import Mathlib
import ConditionNeighbourhood

/-!
# σ from the history: the first completed registration (OPS-3)

The chain κ, τ, σ, ω needs a permutation σ. `SpineInterface` shows σ is a relative
permutation between two registrations, and that after settling every relative permutation is
the identity (`P_relPerm_eventually_one`). `ChainClosure.any_superset_leaves_sigma_free`
shows no condition set containing the six fixes it. The open question for OPS-3 was where the
reference registration comes from. Here it is taken from Δ₀, the history before settling, by
one rule that needs no choice: the first replay at which the record is already a complete
injective registration onto the settled marks.

* `SettledBy s N κ`: from replay N on the registration is the graph of κ.
  `settled_unique`: the settled κ does not depend on N.
* `FirstComplete s κ t k`: at replay t the registration is an injective k onto the same marks
  as κ, and at no earlier replay is it one. `first_exists`: in every model of the six such a
  replay exists, at or before settling. `first_unique`: it and its registration are unique.
* `nativeSigma`: the relative permutation from the settled κ to the first complete
  registration, κ ∘ σ = k. `nativeSigma_eq`: it is the same for every choice of witnesses, so
  it is a function of the history alone.
* `nativeSigma_one_of_complete_from_settling`: if the record is first complete only at
  settling, σ = 1 and there is no motion below the registration.
* `nativeSigma_any`: every permutation of every n ≥ 2 possibilities is the native σ of some
  model of the six.

Reading. We stipulate the earliest complete registration onto the settled marks as the
reference. Under this rule each history satisfying the six determines one σ. Across those
histories every permutation of n ≥ 2 possibilities occurs, and any condition admitting all
these models leaves that range open, so σ records how the history settled, not a law. Other
history-only reference rules (for example the latest complete pre-settling registration) can
give a different σ on the same history. Classification: construction under a stated rule, and
separation.
-/

namespace ToE.NativeSigma

open Function ToE.SixConditions ToE.SpineInterface ToE.ConditionNeighbourhood

/-- From replay N on the registration is the graph of κ. -/
def SettledBy (s : System) (N : ℕ) (κ : s.Ω → s.Λ) : Prop := ∀ t, N ≤ t → Registers s t κ

/-- A complete injective registration at replay t onto the marks of κ. -/
def CompleteOnto (s : System) (κ : s.Ω → s.Λ) (t : ℕ) (k : s.Ω → s.Λ) : Prop :=
  Registers s t k ∧ Injective k ∧ Set.range k = Set.range κ

/-- The first replay at which the record is complete onto the marks of κ. -/
def FirstComplete (s : System) (κ : s.Ω → s.Λ) (t : ℕ) (k : s.Ω → s.Λ) : Prop :=
  CompleteOnto s κ t k ∧ ∀ t' < t, ∀ k', ¬ CompleteOnto s κ t' k'

theorem settled_unique {s : System} {N N' : ℕ} {κ κ' : s.Ω → s.Λ} (h : SettledBy s N κ)
    (h' : SettledBy s N' κ') : κ = κ' :=
  registers_unique (h (max N N') (le_max_left _ _)) (h' (max N N') (le_max_right _ _))

theorem settled_of_P (s : System) (hP : P s) : ∃ N κ, SettledBy s N κ ∧ Injective κ := by
  obtain ⟨N, κ, hg, hinj, -⟩ := P_imp_Q s hP
  exact ⟨N, κ, fun t ht x l => hg t ht x l, fun x y h => hinj x y h⟩

theorem first_exists {s : System} {N : ℕ} {κ : s.Ω → s.Λ} (h : SettledBy s N κ)
    (hκ : Injective κ) : ∃ t k, FirstComplete s κ t k ∧ t ≤ N := by
  classical
  have ex : ∃ t, ∃ k, CompleteOnto s κ t k := ⟨N, κ, h N le_rfl, hκ, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, k, ⟨hk, fun t' ht' k' hk' => Nat.find_min ex ht' ⟨k', hk'⟩⟩, ?_⟩
  exact Nat.find_min' ex ⟨κ, h N le_rfl, hκ, rfl⟩

theorem first_unique {s : System} {κ : s.Ω → s.Λ} {t t' : ℕ} {k k' : s.Ω → s.Λ}
    (h : FirstComplete s κ t k) (h' : FirstComplete s κ t' k') : t = t' ∧ k = k' := by
  have e : t = t' := by
    rcases lt_trichotomy t t' with lt | eq | gt
    · exact absurd h.1 (h'.2 t lt k)
    · exact eq
    · exact absurd h'.1 (h.2 t' gt k')
  subst e
  exact ⟨rfl, registers_unique h.1.1 h'.1.1⟩

/-- The native σ: κ ∘ σ = k, for k the first complete registration and κ the settled one. -/
noncomputable def nativeSigma {s : System} {κ k : s.Ω → s.Λ} {t : ℕ}
    (hk : FirstComplete s κ t k) (hκ : Injective κ) : Equiv.Perm s.Ω :=
  relPerm k κ hk.1.2.1 hκ hk.1.2.2

theorem nativeSigma_spec {s : System} {κ k : s.Ω → s.Λ} {t : ℕ}
    (hk : FirstComplete s κ t k) (hκ : Injective κ) (x : s.Ω) :
    κ (nativeSigma hk hκ x) = k x :=
  relPerm_spec _ _ _ _ _ x

/-- **σ is a function of the history.** Any two settled registrations and any two first
complete registrations give the same σ. -/
theorem nativeSigma_eq {s : System} {N N' t t' : ℕ} {κ κ' k k' : s.Ω → s.Λ}
    (hs : SettledBy s N κ) (hs' : SettledBy s N' κ') (hk : FirstComplete s κ t k)
    (hk' : FirstComplete s κ' t' k') (hκ : Injective κ) (hκ' : Injective κ') :
    nativeSigma hk hκ = nativeSigma hk' hκ' := by
  have e := settled_unique hs hs'
  subst e
  obtain ⟨-, e⟩ := first_unique hk hk'
  subst e
  rfl

/-- If the record first becomes complete only once it has settled, σ = 1. -/
theorem nativeSigma_one_of_complete_from_settling {s : System} {N t : ℕ} {κ k : s.Ω → s.Λ}
    (hs : SettledBy s N κ) (hk : FirstComplete s κ t k) (hκ : Injective κ) (ht : N ≤ t) :
    nativeSigma hk hκ = 1 := by
  have e : k = κ := registers_unique hk.1.1 (hs t ht)
  refine Equiv.ext fun x => hκ ?_
  rw [nativeSigma_spec hk hκ x, e]
  rfl

/-- In every model of the six, σ exists and is unique. -/
theorem nativeSigma_exists (s : System) (hP : P s) :
    ∃ (N t : ℕ) (κ k : s.Ω → s.Λ) (hκ : Injective κ) (hk : FirstComplete s κ t k),
      SettledBy s N κ ∧ t ≤ N ∧
      ∀ (N' t' : ℕ) (κ' k' : s.Ω → s.Λ) (hκ' : Injective κ') (hk' : FirstComplete s κ' t' k'),
        SettledBy s N' κ' → nativeSigma hk' hκ' = nativeSigma hk hκ := by
  obtain ⟨N, κ, hs, hκ⟩ := settled_of_P s hP
  obtain ⟨t, k, hk, htN⟩ := first_exists hs hκ
  exact ⟨N, t, κ, k, hκ, hk, hs, htN, fun N' t' κ' k' hκ' hk' hs' =>
    nativeSigma_eq hs' hs hk' hk hκ' hκ⟩

theorem refSys_first {n : ℕ} (π : Equiv.Perm (Fin n)) :
    SettledBy (refSys π) 1 id ∧ FirstComplete (refSys π) id 0 ⇑π := by
  refine ⟨fun t ht x l => ?_, ⟨fun x l => ?_, π.injective, (refSys_range π).symm⟩,
    fun t' ht' => absurd ht' (Nat.not_lt_zero _)⟩
  · show (if t = 0 then l = π x else l = x) ↔ l = id x
    simp [show t ≠ 0 by omega]
  · show (if (0 : ℕ) = 0 then l = π x else l = x) ↔ _
    simp

/-- **The six do not fix σ.** Every permutation of n ≥ 2 possibilities is the native σ of a
model of the six. -/
theorem nativeSigma_any {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    P (refSys π) ∧ nativeSigma (refSys_first π).2 injective_id = π := by
  refine ⟨(six_reference_any π hn).1, Equiv.ext fun x => ?_⟩
  have := nativeSigma_spec (refSys_first π).2 injective_id x
  simpa using this

end ToE.NativeSigma
