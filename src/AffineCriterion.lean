import AffineMaps

/-!
# Robust affine maps on ℕ without translations (G11)

G11, in the scope the owner set on 17 December 2026 (finitely generated monoids on a countable
state space). `AffineMaps` showed that for affine maps `z ↦ a * z + b` of ℕ robust is weaker than
covered: doubling with the successor is robust but not covered. This module shows that
translations are the only source of the gap. When every member of a finite family is the
identity or has slope at least 2, the family is robust exactly when it is covered.

* `iterate_affine`: an iterate of `z ↦ a * z + b` is `z ↦ a ^ n * z + c` with `c` its value at 0.
* `chain_ends`: two different states joined by a chain of links of `(x, y)` are both endpoints of
  links, that is, images of `x` or `y` under an iterate of one member.
* `robust_iff_covered`: the criterion. For a reached map `g z = A * z + B`, take `d` above every
  value at 0 of an iterate with slope at most `A`, and `x` far above `A * d + B`. If `x` and
  `x + d` are joined, then `g (x + d)` is an image of `x` or `x + d` under some iterate `f`, and
  comparing sizes forces `f` to have slope `A` and value `B` at 0, so `g = f`.
* `oddPair_robust`: `z ↦ 2 * z + 1` with `z ↦ 4 * z + 3` is robust and covered: every word is an
  iterate of the first. `binary_not_covered`: the binary digit maps are not covered, which the
  criterion turns into `AffineMaps.binary_not_robust`.

Classification for G11, affine maps of ℕ: for finite families whose members are the identity or
have slope at least 2, an exact criterion (robust exactly when covered). With translations
(slope 1, offset at least 1) robust can exceed covered (`AffineMaps.double_succ_robust`). An exact
criterion for families with translations other than the successor stays open.
-/

namespace ToE.AffineCriterion

open ToE.Composition ToE.LayerRobustness ToE.RobustCover ToE.RobustCriterion ToE.AffineMaps
open Function

universe u

variable {ι X : Type*}

/-- **An iterate of an affine map is affine.** -/
theorem iterate_affine (a b n z : ℕ) :
    (fun z : ℕ => a * z + b)^[n] z = a ^ n * z + (fun z : ℕ => a * z + b)^[n] 0 := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih z]
    ring

/-- `z` is an image of `x` or `y` under an iterate of one member. -/
def End (F : ι → X → X) (x y z : X) : Prop :=
  ∃ i n, z = (F i)^[n] x ∨ z = (F i)^[n] y

/-- **The ends of a chain of links are equal or both endpoints of links.** -/
theorem chain_ends {F : ι → X → X} {x y u v : X} (h : Relation.EqvGen (Link F x y) u v) :
    u = v ∨ (End F x y u ∧ End F x y v) := by
  induction h with
  | rel a b hab =>
    obtain ⟨i, n, ha, hb⟩ := hab
    exact Or.inr ⟨⟨i, n, Or.inl ha⟩, ⟨i, n, Or.inr hb⟩⟩
  | refl => exact Or.inl rfl
  | symm a b _ ih =>
    rcases ih with h | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨h2, h1⟩
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨h1, _⟩ <;> rcases ih2 with rfl | ⟨_, h4⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨‹_›, h4⟩
    · exact Or.inr ⟨h1, ‹_›⟩
    · exact Or.inr ⟨h1, h4⟩

/-- **Without translations, robust affine families are covered.** Every member is the identity
or has slope at least 2. -/
theorem covered_of_robust [Fintype ι] {a b : ι → ℕ}
    (hab : ∀ i, (a i = 1 ∧ b i = 0) ∨ 2 ≤ a i) (hR : Robust.{u} (affN a b)) :
    Covered (affN a b) := by
  have ha : ∀ i, 1 ≤ a i := fun i => by rcases hab i with h | h <;> omega
  intro w
  obtain ⟨A, B, hA, hw⟩ := run_affine (b := b) ha w
  set M := ∑ i, ∑ n ∈ Finset.range (A + 1), (affN a b i)^[n] 0 with hM
  set d := M + 1 with hd
  set x := A * d + B + M + 1 with hx
  have hc := connected_of_robust hR x (x + d) w
  rw [hw, hw] at hc
  have hAy : A * (x + d) = A * x + A * d := by ring
  have hAd : d ≤ A * d := Nat.le_mul_of_pos_left d hA
  rcases chain_ends hc with heq | ⟨_, i, n, hv⟩
  · have : A * x < A * (x + d) := Nat.mul_lt_mul_of_pos_left (by omega) hA
    omega
  set p := a i ^ n with hp
  set c := (affN a b i)^[n] 0 with hcdef
  have hit : ∀ z, (affN a b i)^[n] z = p * z + c := fun z => iterate_affine (a i) (b i) n z
  -- a slope at most `A` has its value at 0 at most `M`
  have hcM : p ≤ A → c ≤ M := by
    intro hpA
    rcases hab i with ⟨h1, h0⟩ | h2
    · have : c = 0 := by
        rw [hcdef]
        exact iterate_fixed (by simp [affN, h1, h0]) n
      omega
    · have hn : n ≤ A := by
        have h2n : 2 ^ n ≤ a i ^ n := Nat.pow_le_pow_left h2 n
        have : n < 2 ^ n := Nat.lt_two_pow_self
        omega
      calc c ≤ ∑ m ∈ Finset.range (A + 1), (affN a b i)^[m] 0 :=
            Finset.single_le_sum (f := fun m => (affN a b i)^[m] 0) (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.2 (by omega))
        _ ≤ M := Finset.single_le_sum (f := fun j => ∑ m ∈ Finset.range (A + 1),
              (affN a b j)^[m] 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rcases hv with hv | hv
  · -- `g (x + d)` is an image of `x`: impossible
    rw [hit] at hv
    exfalso
    rcases Nat.lt_or_ge A p with hpA | hpA
    · have : (A + 1) * x ≤ p * x := Nat.mul_le_mul_right x hpA
      nlinarith
    · have hcm := hcM hpA
      rcases Nat.lt_or_ge p A with hpA' | hpA'
      · have : (p + 1) * x ≤ A * x := Nat.mul_le_mul_right x hpA'
        nlinarith
      · have hpe : p = A := le_antisymm hpA hpA'
        rw [hpe] at hv
        omega
  · -- `g (x + d)` is an image of `x + d`: then `g` is that iterate
    rw [hit] at hv
    rcases Nat.lt_or_ge A p with hpA | hpA
    · have : (A + 1) * (x + d) ≤ p * (x + d) := Nat.mul_le_mul_right _ hpA
      nlinarith
    · have hcm := hcM hpA
      rcases Nat.lt_or_ge p A with hpA' | hpA'
      · have : (p + 1) * (x + d) ≤ A * (x + d) := Nat.mul_le_mul_right _ hpA'
        nlinarith
      · have hpe : p = A := le_antisymm hpA hpA'
        rw [hpe] at hv
        have hcB : c = B := by omega
        refine ⟨i, n, funext fun z => ?_⟩
        rw [hw, hit, hpe, hcB]

/-- **Robust exactly when covered, for finite affine families without translations.** -/
theorem robust_iff_covered [Fintype ι] {a b : ι → ℕ}
    (hab : ∀ i, (a i = 1 ∧ b i = 0) ∨ 2 ≤ a i) :
    Robust.{u} (affN a b) ↔ Covered (affN a b) :=
  ⟨covered_of_robust hab, robust_of_cover⟩

/-- `z ↦ 2 * z + 1` and `z ↦ 4 * z + 3`. The second is the first applied twice. -/
def oddPair : Fin 2 → ℕ → ℕ := affN ![2, 4] ![1, 3]

/-- **Every word of `oddPair` is an iterate of its first member.** -/
theorem run_oddPair (w : List (Fin 2)) (z : ℕ) :
    run oddPair w z = (oddPair 0)^[(w.map ![1, 2]).sum] z := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih =>
    rw [run_cons, ih, List.map_cons, List.sum_cons, add_comm, iterate_add_apply]
    congr 1
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp
    · simp [oddPair, affN]
      ring

/-- **`oddPair` is robust and covered, though neither a translation nor a multiplication.** -/
theorem oddPair_robust : Robust.{u} oddPair ∧ Covered oddPair := by
  have hC : Covered oddPair := fun w => ⟨0, _, funext (run_oddPair w)⟩
  exact ⟨robust_of_cover hC, hC⟩

/-- **The binary digit maps are not covered, read through the criterion.** -/
theorem binary_not_covered : ¬ Covered (affN ![2, 2] ![0, 1]) := fun h =>
  binary_not_robust.{0} ((robust_iff_covered.{0} (ι := Fin 2) (fun i => by fin_cases i <;> simp)).2 h)

end ToE.AffineCriterion
