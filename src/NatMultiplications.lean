import NatTranslations
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Robust presentations of multiplications on ℕ (G11)

G11, in the scope the owner set on 17 December 2026 (finitely generated monoids on a countable
state space). `NatTranslationClass` classifies translations of ℕ: a finite robust presentation
exists exactly when the amounts generate a cyclic monoid. This module asks the same of
multiplications `z ↦ z * k`.

* `iterate_mulN`, `run_mulN`, `reach_iff_mul`: a word multiplies by the product of its members,
  and the reached multipliers are the multiplicative closure of the members.
* `robust_iff_mul`: a multiplication family is robust exactly when every reached multiplier is a
  power of one member. The readout "equals g" separates the states 1 and 0 otherwise.
* `presentation_mul`: every presentation of a multiplication family, of any shape, is a
  multiplication family whose multipliers generate the same monoid.
* `finite_robust_of_cyclic`: if the multipliers generate the powers of one number, one operation
  is a robust presentation.
* `two_three_mul_no_finite`: multiplications by 2 and 3 have no finite robust presentation.
  Every `2 * 3 ^ N` must itself be a member, since its exponent of 2 is 1.
* `zero_two_robust`, `zero_two_not_cyclic`, `cyclic_not_necessary`: unlike translations, cyclic
  is not necessary. Multiplications by 0 and 2 generate a monoid that is not cyclic, yet the
  pair is robust: every reached multiplier is 0 or a power of 2.

* `no_finite_of_support`, `finite_robust_same_support`: a necessary condition. If a finite family
  is robust, every reached multiplier above 1 has the same prime factors as every positive reached
  multiplier. This covers 2 and 3 and every case with mismatched prime factors.

Classification for G11 on multiplications of ℕ: an exact robustness criterion, a necessary
condition for finiteness (one prime support), and two classified examples. The translation
pattern "finite exactly when cyclic" fails, and zero is the reason. Open: whether, without zero and with one prime support, finite robust presentations
need a cyclic monoid.
-/

namespace ToE.NatMultiplications

open ToE.Composition ToE.FutureQuotient ToE.LayerRobustness ToE.RobustCover Function

universe u

variable {ι : Type*}

/-- Multiplications of ℕ by the members of `s`. -/
def mulN (s : ι → ℕ) : ι → ℕ → ℕ := fun i z => z * s i

/-- **Iterating a multiplication multiplies by a power.** -/
theorem iterate_mulN (c n z : ℕ) : (fun x => x * c)^[n] z = z * c ^ n := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply, ih]; ring

/-- **A word multiplies by its product.** -/
theorem run_mulN (s : ι → ℕ) (w : List ι) (z : ℕ) : run (mulN s) w z = z * (w.map s).prod := by
  induction w generalizing z with
  | nil => simp [run]
  | cons i w ih =>
    rw [run_cons, ih, List.map_cons, List.prod_cons]
    simp only [mulN]
    ring

/-- **The reached multipliers are the multiplicative closure of the members.** -/
theorem reach_iff_mul (s : ι → ℕ) (g : ℕ) :
    (∃ w : List ι, (w.map s).prod = g) ↔ g ∈ Submonoid.closure (Set.range s) := by
  constructor
  · rintro ⟨w, rfl⟩
    apply Submonoid.list_prod_mem
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact Submonoid.subset_closure ⟨i, rfl⟩
  · intro hg
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨[i], by simp⟩
    | one => exact ⟨[], by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u ++ v, by simp⟩

/-- **Multiplications of ℕ: robust exactly when every reached multiplier is a power of one
member.** -/
theorem robust_iff_mul (s : ι → ℕ) :
    Robust.{u} (mulN s) ↔
      ∀ g ∈ Submonoid.closure (Set.range s), ∃ i, ∃ n : ℕ, g = s i ^ n := by
  constructor
  · intro hR g hg
    classical
    by_contra hno
    push Not at hno
    obtain ⟨w, hw⟩ := (reach_iff_mul s g).2 hg
    have hg0 : g ≠ 0 := by
      intro h0
      rw [h0] at hw
      obtain ⟨x, hx, hx0⟩ : ∃ x ∈ w.map s, x = 0 := ⟨0, List.prod_eq_zero_iff.1 hw, rfl⟩
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact hno i 1 (by rw [pow_one, hx0, h0])
    let r : ℕ → ULift.{u} Bool := fun z => ULift.up (decide (z = g))
    have hm : meetEquiv (mulN s) r 1 0 := fun i n => by
      show r ((fun z => z * s i)^[n] 1) = r ((fun z => z * s i)^[n] 0)
      rw [iterate_mulN, iterate_mulN, one_mul, zero_mul]
      refine congrArg ULift.up (decide_eq_decide.2 ?_)
      exact ⟨fun h => absurd h.symm (hno i n), fun h => absurd h.symm hg0⟩
    have hj := congrArg ULift.down (hR _ r 1 0 hm w)
    rw [run_mulN, run_mulN, hw] at hj
    change decide (1 * g = g) = decide (0 * g = g) at hj
    have h1 : 1 * g = g := one_mul g
    have h2 : ¬ (0 * g = g) := by rw [zero_mul]; exact fun h => hg0 h.symm
    rw [decide_eq_true h1, decide_eq_false h2] at hj
    exact Bool.noConfusion hj
  · intro h
    apply robust_of_cover
    intro w
    obtain ⟨i, n, hn⟩ := h _ ((reach_iff_mul s _).1 ⟨w, rfl⟩)
    exact ⟨i, n, funext fun z => by rw [run_mulN, hn]; exact (iterate_mulN (s i) n z).symm⟩

/-- **Same generated multipliers, same reach.** -/
theorem reach_eq_of_closure_eq {κ : Type*} (s : ι → ℕ) (t : κ → ℕ)
    (h : Submonoid.closure (Set.range s) = Submonoid.closure (Set.range t)) :
    Set.range (run (mulN s)) = Set.range (run (mulN t)) := by
  ext f
  constructor
  · rintro ⟨v, rfl⟩
    have hv : (v.map s).prod ∈ Submonoid.closure (Set.range t) := by
      rw [← h]; exact (reach_iff_mul s _).1 ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := (reach_iff_mul t _).2 hv
    exact ⟨w, funext fun z => by rw [run_mulN, run_mulN, hw]⟩
  · rintro ⟨v, rfl⟩
    have hv : (v.map t).prod ∈ Submonoid.closure (Set.range s) := by
      rw [h]; exact (reach_iff_mul t _).1 ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := (reach_iff_mul s _).2 hv
    exact ⟨w, funext fun z => by rw [run_mulN, run_mulN, hw]⟩

/-- **Every presentation of a multiplication family is a multiplication family with the same
generated multipliers.** -/
theorem presentation_mul {κ : Type*} (s : ι → ℕ) (G : κ → ℕ → ℕ)
    (hG : Set.range (run G) = Set.range (run (mulN s))) :
    ∃ s' : κ → ℕ, G = mulN s' ∧
      Submonoid.closure (Set.range s') = Submonoid.closure (Set.range s) := by
  have hmem : ∀ i, ∃ w : List ι, run (mulN s) w = G i := fun i => by
    have : G i ∈ Set.range (run G) := ⟨[i], rfl⟩
    rw [hG] at this
    exact this
  choose w hw using hmem
  let s' : κ → ℕ := fun i => ((w i).map s).prod
  have hGs : G = mulN s' := by
    funext i z
    rw [← hw i]
    exact run_mulN _ _ _
  refine ⟨s', hGs, ?_⟩
  ext g
  rw [← reach_iff_mul, ← reach_iff_mul]
  constructor
  · rintro ⟨v, rfl⟩
    have : run G v ∈ Set.range (run (mulN s)) := hG ▸ ⟨v, rfl⟩
    obtain ⟨v', hv'⟩ := this
    refine ⟨v', ?_⟩
    have h0 := congrFun hv' 1
    rw [hGs, run_mulN, run_mulN] at h0
    simpa using h0
  · rintro ⟨v, rfl⟩
    have : run (mulN s) v ∈ Set.range (run G) := hG.symm ▸ ⟨v, rfl⟩
    obtain ⟨v', hv'⟩ := this
    refine ⟨v', ?_⟩
    have h0 := congrFun hv' 1
    rw [hGs, run_mulN, run_mulN] at h0
    simpa using h0

/-- **A cyclic monoid of multipliers has a one-operation robust presentation.** -/
theorem finite_robust_of_cyclic (s : ι → ℕ) (c : ℕ)
    (hc : Submonoid.closure (Set.range s) = Submonoid.closure {c}) :
    Set.range (run (mulN (fun _ : Unit => c))) = Set.range (run (mulN s)) ∧
      Robust.{u} (mulN (fun _ : Unit => c)) :=
  ⟨reach_eq_of_closure_eq _ s (by rw [Set.range_const, hc]), robust_of_single (· * c)⟩

/-! ## Multiplications by 2 and 3 -/

/-- Multiplications of ℕ by 2 and 3. -/
def twoThreeMul : Fin 2 → ℕ → ℕ := mulN ![2, 3]

theorem factorization_two_mul (N : ℕ) : (2 * 3 ^ N).factorization 2 = 1 := by
  rw [Nat.factorization_mul (by norm_num) (by positivity), Nat.factorization_pow,
    Nat.prime_two.factorization, Nat.prime_three.factorization]
  simp

/-- **No finite family presents the multiplications by 2 and 3 robustly.** -/
theorem two_three_mul_no_finite {κ : Type*} (G : κ → ℕ → ℕ)
    (hG : Set.range (run G) = Set.range (run twoThreeMul)) (hR : Robust.{u} G) : Infinite κ := by
  obtain ⟨s', rfl, hs'⟩ := presentation_mul ![2, 3] G hG
  have hall := (robust_iff_mul s').1 hR
  have hmemN : ∀ N : ℕ, 2 * 3 ^ N ∈ Set.range s' := by
    intro N
    have hin : 2 * 3 ^ N ∈ Submonoid.closure (Set.range s') := by
      rw [hs']
      exact Submonoid.mul_mem _
        (Submonoid.subset_closure (show (2 : ℕ) ∈ Set.range (![2, 3] : Fin 2 → ℕ) from ⟨0, rfl⟩))
        (Submonoid.pow_mem _
          (Submonoid.subset_closure (show (3 : ℕ) ∈ Set.range (![2, 3] : Fin 2 → ℕ) from ⟨1, rfl⟩))
          N)
    obtain ⟨i, k, hk⟩ := hall _ hin
    have hf := congrArg (fun m => Nat.factorization m 2) hk
    simp only [Nat.factorization_pow, factorization_two_mul, Finsupp.smul_apply,
      smul_eq_mul] at hf
    have hk1 : k = 1 := Nat.eq_one_of_mul_eq_one_right hf.symm
    exact ⟨i, by rw [hk, hk1, pow_one]⟩
  refine Infinite.of_not_fintype fun _ => ?_
  have hinf : (Set.range s').Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun N : ℕ => 2 * 3 ^ N)
      (fun a b h => Nat.pow_right_injective (by norm_num : 2 ≤ 3)
        (Nat.eq_of_mul_eq_mul_left (by norm_num) h)) hmemN
  exact hinf (Set.finite_range s')

/-! ## Multiplications by 0 and 2: robust but not cyclic -/

theorem range_zero_two : Set.range (![0, 2] : Fin 2 → ℕ) = {0, 2} := by
  ext n
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h) <;> [left; right] <;> exact h.symm
  · rintro (h | h) <;> [left; right] <;> exact h.symm

/-- **Multiplications by 0 and 2 are robust.** -/
theorem zero_two_robust : Robust.{u} (mulN ![0, 2]) := by
  rw [robust_iff_mul]
  intro g hg
  rw [range_zero_two, Submonoid.mem_closure_pair] at hg
  obtain ⟨m, n, rfl⟩ := hg
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, n, by simp⟩
  · exact ⟨0, 1, by simp [zero_pow hm.ne']⟩

/-- **… but 0 and 2 do not generate a cyclic monoid.** -/
theorem zero_two_not_cyclic (c : ℕ) :
    Submonoid.closure ({0, 2} : Set ℕ) ≠ Submonoid.closure {c} := by
  intro h
  have h0 : (0 : ℕ) ∈ Submonoid.closure {c} := h ▸ Submonoid.subset_closure (by simp)
  have h2 : (2 : ℕ) ∈ Submonoid.closure {c} := h ▸ Submonoid.subset_closure (by simp)
  rw [Submonoid.mem_closure_singleton] at h0 h2
  obtain ⟨n, hn⟩ := h0
  obtain ⟨m, hm⟩ := h2
  have hc : c = 0 := by
    by_contra hc
    exact pow_ne_zero n hc hn
  subst hc
  rcases m with _ | m
  · simp at hm
  · simp at hm

/-- **Unlike translations, a finite robust presentation does not need a cyclic monoid.** -/
theorem cyclic_not_necessary :
    Robust.{u} (mulN ![0, 2]) ∧
      ∀ c, Submonoid.closure (Set.range (![0, 2] : Fin 2 → ℕ)) ≠ Submonoid.closure {c} :=
  ⟨zero_two_robust, fun c => by rw [range_zero_two]; exact zero_two_not_cyclic c⟩

/-! ## A necessary condition: one prime support -/

/-- **Different prime supports exclude a finite robust family.** If a positive reached multiplier
`a` has a prime factor `p` that a reached multiplier `b > 1` lacks, no finite multiplication
family with those multipliers is robust. Each `a * b ^ N` is `m ^ k` for a member `m`; the
exponent of `p` bounds `k`, and distinct `N` need distinct pairs `(m, k)`. -/
theorem no_finite_of_support {κ : Type*} [Finite κ] (s' : κ → ℕ) (hR : Robust.{u} (mulN s'))
    {a b : ℕ} (ha : a ∈ Submonoid.closure (Set.range s'))
    (hb : b ∈ Submonoid.closure (Set.range s')) (ha0 : 0 < a) (hb1 : 1 < b)
    {p : ℕ} (hp : p.Prime) (hpa : p ∣ a) (hpb : ¬ p ∣ b) : False := by
  have hall := (robust_iff_mul s').1 hR
  have hmem : ∀ N : ℕ, a * b ^ N ∈ Submonoid.closure (Set.range s') := fun N =>
    Submonoid.mul_mem _ ha (Submonoid.pow_mem _ hb N)
  choose i k hk using fun N => hall _ (hmem N)
  have hva : 0 < a.factorization p := hp.factorization_pos_of_dvd ha0.ne' hpa
  have hbN : ∀ N, (b ^ N).factorization p = 0 := fun N => by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hpb, mul_zero]
  have hkle : ∀ N, k N ≤ a.factorization p := fun N => by
    have hf := congrArg (fun m => Nat.factorization m p) (hk N)
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hf
    rw [Nat.factorization_mul ha0.ne' (pow_ne_zero N (by omega)), Finsupp.add_apply, hbN,
      add_zero] at hf
    have hpos : 0 < (s' (i N)).factorization p := by
      rcases Nat.eq_zero_or_pos ((s' (i N)).factorization p) with h0 | h0
      · rw [h0, mul_zero] at hf; omega
      · exact h0
    calc k N = k N * 1 := (mul_one _).symm
      _ ≤ k N * (s' (i N)).factorization p := Nat.mul_le_mul_left _ hpos
      _ = a.factorization p := hf.symm
  let f : ℕ → κ × Fin (a.factorization p + 1) := fun N => (i N, ⟨k N, by have := hkle N; omega⟩)
  have hinj : Injective f := fun N₁ N₂ h => by
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    have e : a * b ^ N₁ = a * b ^ N₂ := by rw [hk N₁, hk N₂, h.1, h.2]
    exact Nat.pow_right_injective hb1 (Nat.eq_of_mul_eq_mul_left ha0 e)
  exact not_injective_infinite_finite f hinj

/-- **A finite robust presentation forces one prime support.** If some family with the reach of
`mulN s` and finitely many operations is robust, then every prime factor of a positive reached
multiplier divides every reached multiplier above 1. -/
theorem finite_robust_same_support {ι : Type*} (s : ι → ℕ) {κ : Type*} [Finite κ]
    (G : κ → ℕ → ℕ) (hG : Set.range (run G) = Set.range (run (mulN s))) (hR : Robust.{u} G)
    {a b : ℕ} (ha : a ∈ Submonoid.closure (Set.range s))
    (hb : b ∈ Submonoid.closure (Set.range s)) (ha0 : 0 < a) (hb1 : 1 < b)
    {p : ℕ} (hp : p.Prime) (hpa : p ∣ a) : p ∣ b := by
  obtain ⟨s', rfl, hs'⟩ := presentation_mul s G hG
  by_contra hpb
  exact no_finite_of_support s' hR (hs' ▸ ha) (hs' ▸ hb) ha0 hb1 hp hpa hpb

end ToE.NatMultiplications
