import NatTranslationClass
import NatMultiplications

/-!
# Exponents of multipliers decide robust multiplications (G11)

G11, in the scope the owner set on 17 December 2026. `NatMultiplications` shows that a finite
robust family of multiplications needs one prime support, and leaves open whether, without zero,
it needs a cyclic monoid. This module sharpens the necessary condition and settles the case of
one prime.

* `no_finite_of_independent`, `finite_robust_parallel`: if a finite family is robust, the
  exponent vectors of a positive reached multiplier and any reached multiplier above 1 are
  parallel: for all primes q and r, the 2×2 determinant of their exponents of q and r is 0.
  Each `a * b ^ N` is `m ^ k` for a member `m`. Then `k` divides both exponents, hence the
  determinant, so it is bounded, and distinct `N` need distinct pairs `(m, k)`. Different prime
  supports are a special case.
* `six_twelve_no_finite`: multiplications by 6 and 12 have no finite robust presentation,
  although 6 and 12 have the same prime support.
* `prod_map_pow`, `mem_closure_pow`, `finite_robust_iff_cyclic_pow`: for multipliers that are
  powers of one prime, the question reduces to translations of the exponents
  (`NatTranslationClass`). A finite robust presentation exists exactly when the exponents
  generate a cyclic monoid, and then one operation suffices.
* `four_eight_no_finite`: so multiplications by 4 and 8 have none, although their exponent
  vectors are parallel. Parallel exponents are necessary but not sufficient.

* `pos_of_mem_closure`, `factorization_prod`, `mem_closure_factorization`,
  `finite_robust_iff_cyclic_pos`: for positive multipliers, a finite robust presentation exists
  exactly when the multipliers generate a cyclic monoid, as for translations. Parallel exponents
  make the exponent of one prime determine each reached multiplier, and those exponents form a
  monoid to which `cyclic_of_multiples` applies.

* `posExp`, `finite_robust_iff_pos_cyclic`: with any multipliers, 0 included, a finite robust
  presentation exists exactly when the positive reached multipliers are the powers of one reached
  multiplier; then it, with 0 if 0 is reached, is robust.

Classification for G11, multiplications of ℕ: exact. Without 0, finite exactly when cyclic, as
for translations; with 0, finite exactly when the positive part is cyclic, which is why 0 and 2
are robust (`NatMultiplications.cyclic_not_necessary`).
-/

namespace ToE.MultiplierExponents

open ToE.Composition ToE.LayerRobustness ToE.NatTranslations ToE.NatTranslationClass
  ToE.NatMultiplications Function

universe u

variable {ι : Type*}

/-- **A product of powers of `p` is `p` to the sum.** -/
theorem prod_map_pow (p : ℕ) (e : ι → ℕ) (w : List ι) :
    (w.map fun i => p ^ e i).prod = p ^ (w.map e).sum := by
  induction w with
  | nil => simp
  | cons i w ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, pow_add]

/-- **The reached multipliers are the powers of `p` with reached exponents.** -/
theorem mem_closure_pow (p : ℕ) (e : ι → ℕ) (g : ℕ) :
    g ∈ Submonoid.closure (Set.range fun i => p ^ e i) ↔
      ∃ x ∈ AddSubmonoid.closure (Set.range e), g = p ^ x := by
  rw [← reach_iff_mul]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨(w.map e).sum, (reach_iff e _).1 ⟨w, rfl⟩, prod_map_pow p e w⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, rfl⟩ := (reach_iff e x).2 hx
    exact ⟨w, prod_map_pow p e w⟩

/-! ## Independent exponents exclude a finite robust family -/

/-- **Independent exponent vectors exclude a finite robust family.** -/
theorem no_finite_of_independent {κ : Type*} [Finite κ] (s' : κ → ℕ)
    (hR : Robust.{u} (mulN s'))
    {a b : ℕ} (ha : a ∈ Submonoid.closure (Set.range s'))
    (hb : b ∈ Submonoid.closure (Set.range s')) (ha0 : 0 < a) (hb1 : 1 < b) {q r : ℕ}
    (hdet : a.factorization q * b.factorization r ≠ a.factorization r * b.factorization q) :
    False := by
  have hall := (robust_iff_mul s').1 hR
  have hmem : ∀ N : ℕ, a * b ^ N ∈ Submonoid.closure (Set.range s') := fun N =>
    Submonoid.mul_mem _ ha (Submonoid.pow_mem _ hb N)
  choose i k hk using fun N => hall _ (hmem N)
  set D : ℤ := (a.factorization q : ℤ) * b.factorization r -
    a.factorization r * b.factorization q with hD
  have hD0 : D ≠ 0 := by
    rw [hD, sub_ne_zero]
    exact_mod_cast hdet
  have hexp : ∀ N t, a.factorization t + N * b.factorization t =
      k N * (s' (i N)).factorization t := fun N t => by
    have hf := congrArg (fun m => Nat.factorization m t) (hk N)
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hf
    rw [Nat.factorization_mul ha0.ne' (pow_ne_zero N (by omega)), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hf
    exact hf
  have hkle : ∀ N, k N ≤ D.natAbs := fun N => by
    have hdvd : (k N : ℤ) ∣ D := by
      have hq := hexp N q
      have hr := hexp N r
      refine ⟨(b.factorization r : ℤ) * (s' (i N)).factorization q -
        (b.factorization q : ℤ) * (s' (i N)).factorization r, ?_⟩
      have hq' : (a.factorization q : ℤ) = k N * (s' (i N)).factorization q -
          N * b.factorization q := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast hq
      have hr' : (a.factorization r : ℤ) = k N * (s' (i N)).factorization r -
          N * b.factorization r := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast hr
      rw [hD, hq', hr']
      ring
    exact Nat.le_of_dvd (Int.natAbs_pos.2 hD0) (Int.ofNat_dvd_left.1 hdvd)
  let f : ℕ → κ × Fin (D.natAbs + 1) := fun N => (i N, ⟨k N, by have := hkle N; omega⟩)
  have hinj : Injective f := fun N₁ N₂ h => by
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    have e : a * b ^ N₁ = a * b ^ N₂ := by rw [hk N₁, hk N₂, h.1, h.2]
    exact Nat.pow_right_injective hb1 (Nat.eq_of_mul_eq_mul_left ha0 e)
  exact not_injective_infinite_finite f hinj

/-- **A finite robust presentation forces parallel exponent vectors.** -/
theorem finite_robust_parallel (s : ι → ℕ) {κ : Type*} [Finite κ] (G : κ → ℕ → ℕ)
    (hG : Set.range (run G) = Set.range (run (mulN s))) (hR : Robust.{u} G)
    {a b : ℕ} (ha : a ∈ Submonoid.closure (Set.range s))
    (hb : b ∈ Submonoid.closure (Set.range s)) (ha0 : 0 < a) (hb1 : 1 < b) (q r : ℕ) :
    a.factorization q * b.factorization r = a.factorization r * b.factorization q := by
  obtain ⟨s', rfl, hs'⟩ := presentation_mul s G hG
  by_contra hdet
  exact no_finite_of_independent s' hR (hs' ▸ ha) (hs' ▸ hb) ha0 hb1 hdet

/-- **Multiplications by 6 and 12 have no finite robust presentation.** -/
theorem six_twelve_no_finite {κ : Type*} [Finite κ] (G : κ → ℕ → ℕ)
    (hG : Set.range (run G) = Set.range (run (mulN (![6, 12] : Fin 2 → ℕ)))) :
    ¬ Robust.{u} G := by
  intro hR
  have h6 : (6 : ℕ) ∈ Submonoid.closure (Set.range (![6, 12] : Fin 2 → ℕ)) :=
    Submonoid.subset_closure ⟨0, rfl⟩
  have h12 : (12 : ℕ) ∈ Submonoid.closure (Set.range (![6, 12] : Fin 2 → ℕ)) :=
    Submonoid.subset_closure ⟨1, rfl⟩
  have hp := finite_robust_parallel _ G hG hR h6 h12 (by norm_num) (by norm_num) 2 3
  have e6 : (6 : ℕ) = 2 * 3 := rfl
  have e12 : (12 : ℕ) = 2 ^ 2 * 3 := rfl
  rw [e6, e12, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow,
    Nat.prime_two.factorization, Nat.prime_three.factorization] at hp
  simp at hp

/-! ## Powers of one prime -/

/-- **Powers of one prime: a finite robust presentation exists exactly when the exponents
generate a cyclic monoid; then one operation suffices.** -/
theorem finite_robust_iff_cyclic_pow {p : ℕ} (hp : p.Prime) (e : ι → ℕ) :
    (∃ (κ : Type) (G : κ → ℕ → ℕ), Finite κ ∧
      Set.range (run G) = Set.range (run (mulN fun i => p ^ e i)) ∧ Robust.{u} G) ↔
    ∃ c, AddSubmonoid.closure (Set.range e) = AddSubmonoid.closure {c} := by
  have hinj : Injective (p ^ · : ℕ → ℕ) := Nat.pow_right_injective hp.two_le
  constructor
  · rintro ⟨κ, G, hκ, hG, hR⟩
    obtain ⟨s', rfl, hs'⟩ := presentation_mul _ G hG
    have hall := (robust_iff_mul s').1 hR
    have hmem : ∀ i, ∃ x ∈ AddSubmonoid.closure (Set.range e), s' i = p ^ x := fun i =>
      (mem_closure_pow p e _).1 (hs' ▸ Submonoid.subset_closure ⟨i, rfl⟩)
    choose t ht hst using hmem
    refine cyclic_of_multiples _ t ht fun x hx => ?_
    have hpx : p ^ x ∈ Submonoid.closure (Set.range s') :=
      hs' ▸ (mem_closure_pow p e _).2 ⟨x, hx, rfl⟩
    obtain ⟨i, n, hn⟩ := hall _ hpx
    refine ⟨i, n, hinj ?_⟩
    simp only
    rw [hn, hst, ← pow_mul, mul_comm]
  · rintro ⟨c, hc⟩
    have hcl : Submonoid.closure (Set.range fun i => p ^ e i) = Submonoid.closure {p ^ c} := by
      ext g
      rw [mem_closure_pow, Submonoid.mem_closure_singleton, hc]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨n, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 hx
        exact ⟨n, by rw [smul_eq_mul, ← pow_mul, mul_comm]⟩
      · rintro ⟨n, rfl⟩
        exact ⟨n * c, AddSubmonoid.mem_closure_singleton.2 ⟨n, by rw [smul_eq_mul]⟩,
          by rw [← pow_mul, mul_comm]⟩
    obtain ⟨h1, h2⟩ := finite_robust_of_cyclic.{u} _ (p ^ c) hcl
    exact ⟨Unit, _, inferInstance, h1, h2⟩

theorem range_two_three_exp : Set.range (![2, 3] : Fin 2 → ℕ) = {2, 3} := by
  ext n
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h) <;> [left; right] <;> exact h.symm
  · rintro (h | h) <;> [left; right] <;> exact h.symm

/-- **Multiplications by 4 and 8 have no finite robust presentation.** -/
theorem four_eight_no_finite :
    ¬ ∃ (κ : Type) (G : κ → ℕ → ℕ), Finite κ ∧
      Set.range (run G) = Set.range (run (mulN fun i => 2 ^ (![2, 3] : Fin 2 → ℕ) i)) ∧
      Robust.{u} G := by
  rw [finite_robust_iff_cyclic_pow Nat.prime_two]
  rintro ⟨c, hc⟩
  rw [range_two_three_exp] at hc
  exact two_three_not_cyclic c hc

/-! ## Positive multipliers: finite exactly when cyclic -/

/-- **A product of positive numbers is positive.** -/
theorem pos_of_mem_closure {s : ι → ℕ} (hs : ∀ i, 0 < s i) {g : ℕ}
    (hg : g ∈ Submonoid.closure (Set.range s)) : 0 < g := by
  induction hg using Submonoid.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hs i
  | one => exact Nat.one_pos
  | mul x y _ _ hx hy => exact Nat.mul_pos hx hy

/-- **The exponent of `p` of a product of positive numbers is the sum of the exponents.** -/
theorem factorization_prod {s : ι → ℕ} (hs : ∀ i, 0 < s i) (p : ℕ) (w : List ι) :
    (w.map s).prod.factorization p = (w.map fun i => (s i).factorization p).sum := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hw : (w.map s).prod ≠ 0 := by
      rw [Ne, List.prod_eq_zero_iff]
      intro h
      obtain ⟨j, -, hj⟩ := List.mem_map.1 h
      exact (hs j).ne' hj
    rw [List.map_cons, List.prod_cons, Nat.factorization_mul (hs i).ne' hw, Finsupp.add_apply, ih,
      List.map_cons, List.sum_cons]

/-- **The reached exponents of `p` are the exponents of `p` of the reached multipliers.** -/
theorem mem_closure_factorization {s : ι → ℕ} (hs : ∀ i, 0 < s i) (p e : ℕ) :
    e ∈ AddSubmonoid.closure (Set.range fun i => (s i).factorization p) ↔
      ∃ g ∈ Submonoid.closure (Set.range s), g.factorization p = e := by
  rw [← reach_iff]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨(w.map s).prod, (reach_iff_mul s _).1 ⟨w, rfl⟩, factorization_prod hs p w⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨w, rfl⟩ := (reach_iff_mul s g).2 hg
    exact ⟨w, (factorization_prod hs p w).symm⟩

/-- **Positive multipliers: a finite robust presentation exists exactly when the multipliers
generate a cyclic monoid; then one operation suffices.** Parallel exponents
(`finite_robust_parallel`) make every reached `g` satisfy `g ^ x = a ^ (exponent of p in g)` for
a fixed reached `a > 1`, its prime factor `p` and `x` the exponent of `p` in `a`. So the
exponent of `p` determines `g`, and the exponents of `p` form a monoid in which every element is
a multiple of a member's exponent, which is cyclic (`cyclic_of_multiples`). -/
theorem finite_robust_iff_cyclic_pos (s : ι → ℕ) (hs : ∀ i, 0 < s i) :
    (∃ (κ : Type) (G : κ → ℕ → ℕ), Finite κ ∧
      Set.range (run G) = Set.range (run (mulN s)) ∧ Robust.{u} G) ↔
    ∃ c, Submonoid.closure (Set.range s) = Submonoid.closure {c} := by
  constructor
  · rintro ⟨κ, G, hκ, hG, hR⟩
    set S := Submonoid.closure (Set.range s) with hS
    have hpos : ∀ g ∈ S, 0 < g := fun g hg => pos_of_mem_closure hs hg
    by_cases hone : ∀ g ∈ S, g = 1
    · refine ⟨1, ?_⟩
      ext g
      rw [Submonoid.mem_closure_singleton]
      exact ⟨fun hg => ⟨0, by rw [hone g hg, pow_zero]⟩, fun ⟨n, hn⟩ => by
        rw [← hn, one_pow]; exact S.one_mem⟩
    push Not at hone
    obtain ⟨a, haS, ha1⟩ := hone
    have ha0 := hpos a haS
    obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
    have hx : a.factorization p ≠ 0 := (hp.factorization_pos_of_dvd ha0.ne' hpa).ne'
    -- every reached `g` is fixed by its exponent of `p`
    have hpow : ∀ g ∈ S, g ^ a.factorization p = a ^ g.factorization p := by
      intro g hg
      by_cases hg1 : g = 1
      · subst hg1; simp
      have hg1' : 1 < g := by have := hpos g hg; omega
      refine Nat.eq_of_factorization_eq (pow_ne_zero _ (hpos g hg).ne')
        (pow_ne_zero _ ha0.ne') fun q => ?_
      have h := finite_robust_parallel s G hG hR haS hg ha0 hg1' q p
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact h.symm.trans (mul_comm _ _)
    have hinj : ∀ g ∈ S, ∀ h ∈ S, g.factorization p = h.factorization p → g = h := by
      intro g hg h hh e
      apply Nat.pow_left_injective hx
      simp only
      rw [hpow g hg, hpow h hh, e]
    -- the exponents of `p` form a cyclic monoid
    obtain ⟨s', rfl, hs'⟩ := presentation_mul s G hG
    have hall := (robust_iff_mul s').1 hR
    rw [hs'] at hall
    have hs'pos : ∀ i, 0 < s' i := fun i =>
      hpos _ (by rw [hS, ← hs']; exact Submonoid.subset_closure ⟨i, rfl⟩)
    set E := AddSubmonoid.closure (Set.range fun i => (s' i).factorization p) with hE
    have hmult : ∀ e ∈ E, ∃ i, ∃ n : ℕ, e = n * (s' i).factorization p := by
      intro e he
      obtain ⟨g, hg, rfl⟩ := (mem_closure_factorization hs'pos p e).1 he
      rw [hs'] at hg
      obtain ⟨i, n, hn⟩ := hall g hg
      exact ⟨i, n, by rw [hn, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]⟩
    obtain ⟨c, hc⟩ :=
      cyclic_of_multiples E _ (fun i => AddSubmonoid.subset_closure ⟨i, rfl⟩) hmult
    have hcE : c ∈ E := hc ▸ AddSubmonoid.subset_closure rfl
    obtain ⟨r, hrS', hr⟩ := (mem_closure_factorization hs'pos p c).1 hcE
    have hrS : r ∈ S := by rw [hS, ← hs']; exact hrS'
    refine ⟨r, ?_⟩
    ext g
    rw [Submonoid.mem_closure_singleton]
    constructor
    · intro hg
      have hgE : g.factorization p ∈ E :=
        (mem_closure_factorization hs'pos p _).2 ⟨g, hs' ▸ hg, rfl⟩
      rw [hc, AddSubmonoid.mem_closure_singleton] at hgE
      obtain ⟨n, hn⟩ := hgE
      refine ⟨n, hinj _ (S.pow_mem hrS n) _ hg ?_⟩
      rw [Nat.factorization_pow, Finsupp.smul_apply, hr, ← hn]
    · rintro ⟨n, rfl⟩
      exact S.pow_mem hrS n
  · rintro ⟨c, hc⟩
    obtain ⟨h1, h2⟩ := finite_robust_of_cyclic.{u} s c hc
    exact ⟨Unit, _, inferInstance, h1, h2⟩

/-! ## With zero: the positive part decides -/

/-- The exponents of `p` of the positive members of `S`. -/
def posExp (S : Submonoid ℕ) (p : ℕ) : AddSubmonoid ℕ where
  carrier := {e | ∃ g ∈ S, 0 < g ∧ g.factorization p = e}
  zero_mem' := ⟨1, S.one_mem, Nat.one_pos, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, hg0, rfl⟩ ⟨h, hh, hh0, rfl⟩
    exact ⟨g * h, S.mul_mem hg hh, Nat.mul_pos hg0 hh0,
      by rw [Nat.factorization_mul hg0.ne' hh0.ne', Finsupp.add_apply]⟩

/-- **Any multipliers, 0 included: a finite robust presentation exists exactly when the positive
reached multipliers are the powers of one reached multiplier.** Then that multiplier, with 0 if
0 is reached, is a robust presentation. Without 0 this is `finite_robust_iff_cyclic_pos`; with 0
it covers `NatMultiplications.cyclic_not_necessary`. -/
theorem finite_robust_iff_pos_cyclic (s : ι → ℕ) :
    (∃ (κ : Type) (G : κ → ℕ → ℕ), Finite κ ∧
      Set.range (run G) = Set.range (run (mulN s)) ∧ Robust.{u} G) ↔
    ∃ c ∈ Submonoid.closure (Set.range s),
      ∀ g ∈ Submonoid.closure (Set.range s), 0 < g → ∃ n : ℕ, g = c ^ n := by
  set S := Submonoid.closure (Set.range s) with hS
  constructor
  · rintro ⟨κ, G, hκ, hG, hR⟩
    by_cases hone : ∀ g ∈ S, 0 < g → g = 1
    · exact ⟨1, S.one_mem, fun g hg hg0 => ⟨0, by rw [hone g hg hg0, pow_zero]⟩⟩
    push Not at hone
    obtain ⟨a, haS, ha0, ha1⟩ := hone
    obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
    have hx : a.factorization p ≠ 0 := (hp.factorization_pos_of_dvd ha0.ne' hpa).ne'
    have hpow : ∀ g ∈ S, 0 < g → g ^ a.factorization p = a ^ g.factorization p := by
      intro g hg hg0
      by_cases hg1 : g = 1
      · subst hg1; simp
      have hg1' : 1 < g := by omega
      refine Nat.eq_of_factorization_eq (pow_ne_zero _ hg0.ne') (pow_ne_zero _ ha0.ne')
        fun q => ?_
      have h := finite_robust_parallel s G hG hR haS hg ha0 hg1' q p
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact h.symm.trans (mul_comm _ _)
    have hinj : ∀ g ∈ S, 0 < g → ∀ h ∈ S, 0 < h →
        g.factorization p = h.factorization p → g = h := by
      intro g hg hg0 h hh hh0 e
      apply Nat.pow_left_injective hx
      simp only
      rw [hpow g hg hg0, hpow h hh hh0, e]
    obtain ⟨s', rfl, hs'⟩ := presentation_mul s G hG
    have hall := (robust_iff_mul s').1 hR
    rw [hs'] at hall
    obtain ⟨i0, -⟩ := hall a haS
    have ht : ∀ i, (s' i).factorization p ∈ posExp S p := by
      intro i
      have hi : s' i ∈ S := by rw [hS, ← hs']; exact Submonoid.subset_closure ⟨i, rfl⟩
      rcases Nat.eq_zero_or_pos (s' i) with h0 | h0
      · exact ⟨1, S.one_mem, Nat.one_pos, by rw [h0]; simp⟩
      · exact ⟨s' i, hi, h0, rfl⟩
    have hmult : ∀ e ∈ posExp S p, ∃ i, ∃ n : ℕ, e = n * (s' i).factorization p := by
      rintro e ⟨g, hg, hg0, rfl⟩
      obtain ⟨i, n, hn⟩ := hall g hg
      rcases Nat.eq_zero_or_pos (s' i) with h0 | h0
      · have hn0 : n = 0 := by
          by_contra hn0
          rw [hn, h0, zero_pow hn0] at hg0
          exact lt_irrefl 0 hg0
        exact ⟨i0, 0, by rw [hn, hn0, pow_zero]; simp⟩
      · exact ⟨i, n, by rw [hn, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]⟩
    obtain ⟨c, hc⟩ := cyclic_of_multiples (posExp S p) _ ht hmult
    have hcE : c ∈ posExp S p := by rw [hc]; exact AddSubmonoid.subset_closure rfl
    obtain ⟨r, hrS, hr0, hr⟩ := hcE
    refine ⟨r, hrS, fun g hg hg0 => ?_⟩
    have hgE : g.factorization p ∈ posExp S p := ⟨g, hg, hg0, rfl⟩
    rw [hc, AddSubmonoid.mem_closure_singleton] at hgE
    obtain ⟨n, hn⟩ := hgE
    refine ⟨n, hinj g hg hg0 _ (S.pow_mem hrS n) (pow_pos hr0 n) ?_⟩
    rw [Nat.factorization_pow, Finsupp.smul_apply, hr, ← hn]
  · rintro ⟨c, hcS, hpow⟩
    by_cases hz : (0 : ℕ) ∈ S
    · let t : Fin 2 → ℕ := ![c, 0]
      have hcl : Submonoid.closure (Set.range t) = S := by
        apply le_antisymm
        · rw [Submonoid.closure_le]
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · simpa [t] using hcS
          · simpa [t] using hz
        · intro g hg
          rcases Nat.eq_zero_or_pos g with rfl | hg0
          · exact Submonoid.subset_closure ⟨1, rfl⟩
          · obtain ⟨n, rfl⟩ := hpow g hg hg0
            exact Submonoid.pow_mem _
              (Submonoid.subset_closure (show c ∈ Set.range t from ⟨0, rfl⟩)) n
      refine ⟨Fin 2, mulN t, inferInstance, reach_eq_of_closure_eq t s hcl, ?_⟩
      rw [robust_iff_mul, hcl]
      intro g hg
      rcases Nat.eq_zero_or_pos g with rfl | hg0
      · exact ⟨1, 1, by simp [t]⟩
      · obtain ⟨n, rfl⟩ := hpow g hg hg0
        exact ⟨0, n, by simp [t]⟩
    · let t : Unit → ℕ := fun _ => c
      have hcl : Submonoid.closure (Set.range t) = S := by
        apply le_antisymm
        · rw [Submonoid.closure_le]
          rintro _ ⟨_, rfl⟩
          exact hcS
        · intro g hg
          have hg0 : 0 < g := Nat.pos_of_ne_zero fun h => hz (h ▸ hg)
          obtain ⟨n, rfl⟩ := hpow g hg hg0
          exact Submonoid.pow_mem _
            (Submonoid.subset_closure (show c ∈ Set.range t from ⟨(), rfl⟩)) n
      exact ⟨Unit, mulN t, inferInstance, reach_eq_of_closure_eq t s hcl,
        robust_of_single (fun z => z * c)⟩

end ToE.MultiplierExponents
