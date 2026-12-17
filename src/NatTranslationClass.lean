import NatTranslations
import Mathlib.NumberTheory.FrobeniusNumber

/-!
# Which translation dynamics on ℕ have a finite robust presentation (G11)

G11, in the scope the owner set on 17 December 2026 (finitely generated monoids on a countable
state space). `NatTranslations` showed that the translations of ℕ by 2 and 3 have no finite
robust presentation by translations. This module classifies every translation dynamics on ℕ.

* `reach_eq_of_closure_eq`, `presentation`: two translation families reach the same
  transformations exactly when their amounts generate the same additive monoid, and every
  presentation of a translation family, of any shape, is a translation family.
* `cyclic_of_multiples`: if every element of a submonoid of ℕ is a multiple of one of finitely
  many of its members, the submonoid is cyclic: all multiples of one number. The proof combines
  the Frobenius coin theorem for two coprime numbers (Mathlib's `frobeniusNumber_pair`) with a
  large prime.
* `finite_robust_iff_cyclic`: translations by any amounts have a finite robust presentation
  exactly when the amounts generate a cyclic monoid, and then one operation suffices.
* `two_three_not_cyclic`: so the translations by 2 and 3 have none, of any shape, recovering the
  earlier example.

Classification for G11 on translation dynamics of ℕ: exact characterisation. Least robust size
is 1 when the amounts generate a cyclic monoid, and otherwise no finite family is robust.
-/

namespace ToE.NatTranslationClass

open ToE.Composition ToE.LayerRobustness ToE.NatTranslations Function

universe u

/-- **Same generated amounts, same reach.** -/
theorem reach_eq_of_closure_eq {ι κ : Type*} (s : ι → ℕ) (t : κ → ℕ)
    (h : AddSubmonoid.closure (Set.range s) = AddSubmonoid.closure (Set.range t)) :
    Set.range (run (trN s)) = Set.range (run (trN t)) := by
  ext f
  constructor
  · rintro ⟨v, rfl⟩
    have hv : (v.map s).sum ∈ AddSubmonoid.closure (Set.range t) := by
      rw [← h]; exact (reach_iff s _).1 ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := (reach_iff t _).2 hv
    exact ⟨w, funext fun z => by rw [run_trN, run_trN, hw]⟩
  · rintro ⟨v, rfl⟩
    have hv : (v.map t).sum ∈ AddSubmonoid.closure (Set.range s) := by
      rw [h]; exact (reach_iff t _).1 ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := (reach_iff s _).2 hv
    exact ⟨w, funext fun z => by rw [run_trN, run_trN, hw]⟩

/-- **Every presentation of a translation family is a translation family with the same
generated amounts.** -/
theorem presentation {ι κ : Type*} (s : ι → ℕ) (G : κ → ℕ → ℕ)
    (hG : Set.range (run G) = Set.range (run (trN s))) :
    ∃ s' : κ → ℕ, G = trN s' ∧
      AddSubmonoid.closure (Set.range s') = AddSubmonoid.closure (Set.range s) := by
  have hmem : ∀ i, ∃ w : List ι, run (trN s) w = G i := fun i => by
    have : G i ∈ Set.range (run G) := ⟨[i], rfl⟩
    rw [hG] at this
    exact this
  choose w hw using hmem
  let s' : κ → ℕ := fun i => ((w i).map s).sum
  have hGs : G = trN s' := by
    funext i z
    rw [← hw i]
    exact run_trN _ _ _
  refine ⟨s', hGs, ?_⟩
  ext g
  rw [← reach_iff, ← reach_iff]
  constructor
  · rintro ⟨v, rfl⟩
    have : run G v ∈ Set.range (run (trN s)) := hG ▸ ⟨v, rfl⟩
    obtain ⟨v', hv'⟩ := this
    refine ⟨v', ?_⟩
    have h0 := congrFun hv' 0
    rw [hGs, run_trN, run_trN] at h0
    simpa using h0
  · rintro ⟨v, rfl⟩
    have : run (trN s) v ∈ Set.range (run G) := hG.symm ▸ ⟨v, rfl⟩
    obtain ⟨v', hv'⟩ := this
    refine ⟨v', ?_⟩
    have h0 := congrFun hv' 0
    rw [hGs, run_trN, run_trN] at h0
    simpa using h0

/-- **Finitely many members dividing everything force a cyclic submonoid.** -/
theorem cyclic_of_multiples {κ : Type*} [Finite κ] (S : AddSubmonoid ℕ) (s' : κ → ℕ)
    (hmem : ∀ i, s' i ∈ S) (h : ∀ g ∈ S, ∃ i, ∃ n : ℕ, g = n * s' i) :
    ∃ c, S = AddSubmonoid.closure {c} := by
  classical
  by_cases hS : ∃ g, g ∈ S ∧ 0 < g
  · obtain ⟨a, ⟨haS, ha0⟩, hmin⟩ : ∃ a, (a ∈ S ∧ 0 < a) ∧ ∀ g, g ∈ S → 0 < g → a ≤ g :=
      ⟨Nat.find hS, Nat.find_spec hS, fun g hg hg0 => Nat.find_min' hS ⟨hg, hg0⟩⟩
    have hdvd : ∀ b ∈ S, a ∣ b := by
      intro b hb
      by_contra hab
      have hb0 : 0 < b := Nat.pos_of_ne_zero fun h0 => hab (h0 ▸ dvd_zero a)
      have hab' : a ≤ b := hmin b hb hb0
      have hd0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha0
      have cop := Nat.coprime_div_gcd_div_gcd hd0
      have hda : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
      have hdb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
      generalize Nat.gcd a b = d at hd0 cop hda hdb
      have hdlt : d < a := by
        rcases (Nat.le_of_dvd ha0 hda).lt_or_eq with h' | h'
        · exact h'
        · exact absurd (h' ▸ hdb) hab
      have haeq : d * (a / d) = a := Nat.mul_div_cancel' hda
      have hbeq : d * (b / d) = b := Nat.mul_div_cancel' hdb
      have ha1 : 1 < a / d := by
        have h1 : a / d ≠ 0 := fun h' => by rw [h', mul_zero] at haeq; omega
        have h2 : a / d ≠ 1 := fun h' => by rw [h', mul_one] at haeq; omega
        exact Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨h1, h2⟩
      have hb1 : 1 < b / d := by
        have h1 : b / d ≠ 0 := fun h' => by rw [h', mul_zero] at hbeq; omega
        have h2 : b / d ≠ 1 := fun h' => by rw [h', mul_one] at hbeq; omega
        exact Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨h1, h2⟩
      have hF := (frobeniusNumber_iff.1 (frobeniusNumber_pair cop ha1 hb1)).2
      generalize a / d = a' at haeq ha1 hF
      generalize b / d = b' at hbeq hb1 hF
      have hlarge : ∀ k, a' * b' < k → d * k ∈ S := by
        intro k hk
        obtain ⟨x, y, hxy⟩ := (AddSubmonoid.mem_closure_pair _ _ _).1 (hF k (by omega))
        have e : d * k = x * a + y * b := by
          rw [← hxy, ← haeq, ← hbeq]; simp only [smul_eq_mul]; ring
        rw [e]
        exact S.add_mem (by simpa using S.nsmul_mem haS x) (by simpa using S.nsmul_mem hb y)
      obtain ⟨M, hM⟩ := (Set.finite_range s').bddAbove
      obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (M + a' * b' + 1)
      obtain ⟨i, n, hn⟩ := h _ (hlarge p (by omega))
      have hsi : 0 < s' i := by
        rcases Nat.eq_zero_or_pos (s' i) with h0 | h0
        · rw [h0, mul_zero] at hn
          have := Nat.mul_pos hd0 hp.pos
          omega
        · exact h0
      have hai : a ≤ s' i := hmin _ (hmem i) hsi
      have hle : s' i ≤ M := hM ⟨i, rfl⟩
      have hdvd' : s' i ∣ d * p := ⟨n, by rw [hn, mul_comm]⟩
      have hcop : Nat.Coprime (s' i) p :=
        Nat.coprime_comm.1 ((Nat.coprime_or_dvd_of_prime hp (s' i)).resolve_right
          fun hps => by have := Nat.le_of_dvd hsi hps; omega)
      have := Nat.le_of_dvd hd0 (hcop.dvd_of_dvd_mul_right hdvd')
      omega
    refine ⟨a, ?_⟩
    ext g
    rw [AddSubmonoid.mem_closure_singleton]
    constructor
    · intro hg
      obtain ⟨n, rfl⟩ := hdvd g hg
      exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
    · rintro ⟨n, rfl⟩
      exact S.nsmul_mem haS n
  · refine ⟨0, ?_⟩
    ext g
    rw [AddSubmonoid.mem_closure_singleton]
    constructor
    · intro hg
      have : g = 0 := by
        by_contra h0
        exact hS ⟨g, hg, Nat.pos_of_ne_zero h0⟩
      exact ⟨0, by simp [this]⟩
    · rintro ⟨n, rfl⟩
      simp

/-- **Translations of ℕ have a finite robust presentation exactly when their amounts generate a
cyclic monoid; then one operation suffices.** -/
theorem finite_robust_iff_cyclic {ι : Type*} (s : ι → ℕ) :
    (∃ (κ : Type) (G : κ → ℕ → ℕ), Finite κ ∧ Set.range (run G) = Set.range (run (trN s)) ∧
      Robust.{u} G) ↔
    ∃ c, AddSubmonoid.closure (Set.range s) = AddSubmonoid.closure {c} := by
  constructor
  · rintro ⟨κ, G, hκ, hG, hR⟩
    obtain ⟨s', rfl, hs'⟩ := presentation s G hG
    rw [← hs']
    exact cyclic_of_multiples _ s' (fun i => AddSubmonoid.subset_closure ⟨i, rfl⟩)
      ((robust_iff s').1 hR)
  · rintro ⟨c, hc⟩
    refine ⟨Unit, trN (fun _ => c), inferInstance, ?_, robust_of_single _⟩
    exact reach_eq_of_closure_eq _ s (by rw [Set.range_const, hc])

/-- **The amounts 2 and 3 do not generate a cyclic monoid.** -/
theorem two_three_not_cyclic (c : ℕ) :
    AddSubmonoid.closure ({2, 3} : Set ℕ) ≠ AddSubmonoid.closure {c} := by
  intro h
  have h2 : (2 : ℕ) ∈ AddSubmonoid.closure {c} := h ▸ AddSubmonoid.subset_closure (by simp)
  have h3 : (3 : ℕ) ∈ AddSubmonoid.closure {c} := h ▸ AddSubmonoid.subset_closure (by simp)
  have hc : c ∈ AddSubmonoid.closure ({2, 3} : Set ℕ) := h ▸ AddSubmonoid.subset_closure rfl
  rw [AddSubmonoid.mem_closure_singleton] at h2 h3
  obtain ⟨m, hm⟩ := h2
  obtain ⟨n, hn⟩ := h3
  simp only [smul_eq_mul] at hm hn
  have hc1 : c ∣ 1 := by
    have : c ∣ 3 - 2 := Nat.dvd_sub ⟨n, by rw [← hn, mul_comm]⟩ ⟨m, by rw [← hm, mul_comm]⟩
    simpa using this
  rw [Nat.dvd_one] at hc1
  subst hc1
  exact one_not_mem hc

end ToE.NatTranslationClass
