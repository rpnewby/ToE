import ConditionMultiplicity
import ConditionLattice
import ConditionNeighbourhood

/-!
# The eventual universes of the C-multiplicity alternatives (G03, GCPU-09)

Companion to `MultiplicityClasses`, which classified the eventual universes when R is replaced
by "exactly `k` possibilities per used mark". Here C is replaced by "exactly `k` marks per
possibility" (`PCk k`, `ConditionMultiplicity`).

* `CTail`, `ctail_of_PCk`: from some replay on, a `PCk k` model gives each possibility a fixed
  set of exactly `k` marks, different possibilities have disjoint sets, and finitely many marks
  are in use. Persistence (S) and the exact count make the set fixed.
* `psi`, `mem_psi`, `psi_bijective`: the marks in use are the possibilities times `k`, each mark
  belonging to its possibility.
* `ctail_finite`: with `k > 0`, finitely many possibilities.
* `evEquiv_of_card`: two such tails with the same number of possibilities have identical
  eventual behaviour.
* `PCk_eventual_classes`: a `PCk k` model needs `k > 0`; two `PCk k` models have identical
  eventual behaviour exactly when they have the same number of possibilities, which is at least
  2; and for `k > 0` every `n ≥ 2` occurs.

Classification for G03: exact characterisation. For every `k > 0` the eventual universes of
`PCk k` are indexed by `n ≥ 2`, one universe each, as for the six (`k = 1`); `k` itself is read
off as the number of marks per possibility.
-/

namespace ToE.CMultiplicityClasses

open ToE.SixConditions ToE.ConditionLattice ToE.ConditionMultiplicity

variable {k : ℕ}

/-- A tail of a C-multiplicity model from replay `N` on. -/
structure CTail (s : System) (k N : ℕ) where
  M : s.Ω → Finset s.Λ
  card : ∀ x, (M x).card = k
  reg : ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l ∈ M x
  disj : ∀ x y l, l ∈ M x → l ∈ M y → x = y
  fin : ∃ L : List s.Λ, ∀ x, ∀ l ∈ M x, l ∈ L

/-- **Every `PCk k` model has a tail.** -/
theorem ctail_of_PCk {s : System} (h : PCk k s) : ∃ N, Nonempty (CTail s k N) := by
  obtain ⟨-, ⟨N1, hR⟩, ⟨N2, hA⟩, ⟨N3, hC⟩, -, ⟨N4, hS⟩⟩ := h
  obtain ⟨N, h1, h2, h3, h4⟩ : ∃ N, N1 ≤ N ∧ N2 ≤ N ∧ N3 ≤ N ∧ N4 ≤ N :=
    ⟨N1 + N2 + N3 + N4, by omega, by omega, by omega, by omega⟩
  choose M hM hx using hC N h3
  have hreg : ∀ t, N ≤ t → ∀ x l, s.reg x l t ↔ l ∈ M x := by
    intro t ht x l
    obtain ⟨L', hL', hx'⟩ := hC t (by omega) x
    have hsub : M x ⊆ L' := fun m hm =>
      (hx' m).1 (ToE.ConditionNeighbourhood.persist hS h4 ht ((hx x m).2 hm))
    have heq : M x = L' := Finset.eq_of_subset_of_card_le hsub (hL'.trans (hM x).symm).le
    rw [hx' l, heq]
  refine ⟨N, ⟨M, hM, hreg, fun x y l hlx hly =>
    hR N h1 x y l ((hx x l).2 hlx) ((hx y l).2 hly), ?_⟩⟩
  obtain ⟨L, hL⟩ := hA N h2
  exact ⟨L, fun x l hl => hL x l ((hx x l).2 hl)⟩

variable {s : System} {N : ℕ}

/-- The marks in use. -/
abbrev Used (T : CTail s k N) : Type := {l : s.Λ // ∃ x, l ∈ T.M x}

/-- An enumeration of each possibility's marks. -/
noncomputable def enum (T : CTail s k N) (x : s.Ω) : Fin k ≃ T.M x :=
  (Finset.equivFinOfCardEq (T.card x)).symm

/-- The `i`-th mark of possibility `x`. -/
noncomputable def psi (T : CTail s k N) (p : s.Ω × Fin k) : Used T :=
  ⟨(enum T p.1 p.2).1, p.1, (enum T p.1 p.2).2⟩

/-- **Each mark belongs to its possibility.** -/
theorem mem_psi (T : CTail s k N) (p : s.Ω × Fin k) (y : s.Ω) :
    (psi T p).1 ∈ T.M y ↔ p.1 = y :=
  ⟨fun h => T.disj _ _ _ (enum T p.1 p.2).2 h, fun h => h ▸ (enum T p.1 p.2).2⟩

/-- **The marks in use are the possibilities times `k`.** -/
theorem psi_bijective (T : CTail s k N) : Function.Bijective (psi T) := by
  refine ⟨fun p q hpq => ?_, fun ⟨l, x, h⟩ => ⟨(x, (enum T x).symm ⟨l, h⟩), ?_⟩⟩
  · have h1 : p.1 = q.1 := (mem_psi T p q.1).1 (by rw [hpq]; exact (enum T q.1 q.2).2)
    obtain ⟨a, i⟩ := p
    obtain ⟨b, j⟩ := q
    simp only at h1
    subst h1
    have h0 := congrArg Subtype.val hpq
    have h2 : enum T a i = enum T a j := Subtype.ext h0
    rw [(enum T a).injective h2]
  · apply Subtype.ext
    simp [psi]

/-- **With `k > 0`, finitely many possibilities.** -/
theorem ctail_finite (T : CTail s k N) (hk : 0 < k) : Finite s.Ω := by
  obtain ⟨L, hL⟩ := T.fin
  have : Finite {l // l ∈ L} := (List.finite_toSet L).to_subtype
  have : Finite (Used T) :=
    Finite.of_injective (fun u : Used T => (⟨u.1, by obtain ⟨x, h⟩ := u.2; exact hL x _ h⟩ :
      {l // l ∈ L})) fun u v h => by
      have h0 := congrArg Subtype.val h
      exact Subtype.ext h0
  have : Finite (s.Ω × Fin k) := Finite.of_injective _ (psi_bijective T).1
  exact Finite.of_injective (fun x => (x, (⟨0, hk⟩ : Fin k))) fun x y h => congrArg Prod.fst h

/-- The marks used from replay `N` on are the marks in use. -/
def usedEquiv (T : CTail s k N) : usedFrom s N ≃ Used T :=
  Equiv.subtypeEquivRight fun l =>
    ⟨fun ⟨x, t, ht, hr⟩ => ⟨x, (T.reg t ht x l).1 hr⟩,
      fun ⟨x, h⟩ => ⟨x, N, le_rfl, (T.reg N le_rfl x l).2 h⟩⟩

/-- **Same number of possibilities, identical eventual behaviour.** -/
theorem evEquiv_of_card {s' : System} {N' : ℕ} (T : CTail s k N) (T' : CTail s' k N')
    [Finite s.Ω] [Finite s'.Ω] (hc : Nat.card s.Ω = Nat.card s'.Ω) : EvEquiv s s' := by
  let eΩ : s.Ω ≃ s'.Ω := (Finite.equivFinOfCardEq hc).trans (Finite.equivFin s'.Ω).symm
  let Ψ := Equiv.ofBijective (psi T) (psi_bijective T)
  let Ψ' := Equiv.ofBijective (psi T') (psi_bijective T')
  refine ⟨N, N', ⟨eΩ, (usedEquiv T).trans (Ψ.symm.trans ((Equiv.prodCongr eΩ (Equiv.refl _)).trans
    (Ψ'.trans (usedEquiv T').symm))), fun x l t => ?_⟩⟩
  rw [T.reg (N + t) (by omega), T'.reg (N' + t) (by omega)]
  set p := Ψ.symm (usedEquiv T l) with hp
  have hl : l.1 = (psi T p).1 := by
    have := Ψ.apply_symm_apply (usedEquiv T l)
    rw [← hp] at this
    exact (congrArg Subtype.val this).symm
  change l.1 ∈ T.M x ↔ (psi T' (eΩ p.1, p.2)).1 ∈ T'.M (eΩ x)
  rw [hl, mem_psi, mem_psi, eΩ.apply_eq_iff_eq]

/-- `n` possibilities, each with `k` marks of its own. -/
abbrev fanModel (n k : ℕ) : System where
  Ω := Fin n
  Λ := Fin n × Fin k
  reg x l _ := l.1 = x

theorem fanModel_PCk {n : ℕ} (hn : 2 ≤ n) (hk : 0 < k) : PCk k (fanModel n k) := by
  refine ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩,
    ⟨0, fun t _ x y l hx hy => hx.symm.trans hy⟩,
    ⟨0, fun t _ => ⟨(Finset.univ : Finset (Fin n × Fin k)).toList,
      fun _ _ _ => Finset.mem_toList.2 (Finset.mem_univ _)⟩⟩, ⟨0, fun t _ x => ?_⟩,
    ⟨0, fun t _ x => ⟨(x, ⟨0, hk⟩), rfl⟩⟩, ⟨0, fun t _ _ _ h => h⟩⟩
  refine ⟨Finset.univ.map ⟨fun i => (x, i), fun i j h => (Prod.mk.inj h).2⟩, by simp,
    fun l => ⟨fun hl => Finset.mem_map.2 ⟨l.2, Finset.mem_univ _, ?_⟩, fun hl => ?_⟩⟩
  · exact Prod.ext hl.symm rfl
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
    rfl

/-- **The eventual universes of `PCk k`: one for each `n ≥ 2`, for every `k > 0`.** -/
theorem PCk_eventual_classes (k : ℕ) :
    (∀ s, PCk k s → 0 < k) ∧
    (∀ s s', PCk k s → PCk k s' → (EvEquiv s s' ↔ Nat.card s.Ω = Nat.card s'.Ω)) ∧
    (∀ s, PCk k s → 2 ≤ Nat.card s.Ω) ∧
    (∀ n, 2 ≤ n → 0 < k → ∃ s, PCk k s ∧ Nat.card s.Ω = n) := by
  have hpos : ∀ s, PCk k s → 0 < k := fun s h => by
    obtain ⟨N, ⟨T⟩⟩ := ctail_of_PCk h
    obtain ⟨⟨a, -, -⟩, -, -, -, ⟨K, hF⟩, -⟩ := h
    obtain ⟨l, hl⟩ := hF (N + K) (by omega) a
    rw [← T.card a]
    exact Finset.card_pos.2 ⟨l, (T.reg (N + K) (by omega) a l).1 hl⟩
  refine ⟨hpos, fun s s' h h' => ⟨fun ⟨N, N', ⟨e⟩⟩ => Nat.card_congr e.eΩ, fun hc => ?_⟩,
    fun s h => ?_, fun n hn hk => ⟨fanModel n k, fanModel_PCk hn hk, by simp⟩⟩
  · obtain ⟨N, ⟨T⟩⟩ := ctail_of_PCk h
    obtain ⟨N', ⟨T'⟩⟩ := ctail_of_PCk h'
    have := ctail_finite T (hpos s h)
    have := ctail_finite T' (hpos s' h')
    exact evEquiv_of_card T T' hc
  · obtain ⟨N, ⟨T⟩⟩ := ctail_of_PCk h
    have := ctail_finite T (hpos s h)
    obtain ⟨⟨a, b, hab⟩, -⟩ := h
    exact Finite.one_lt_card_iff_nontrivial.2 ⟨⟨a, b, hab⟩⟩

end ToE.CMultiplicityClasses
