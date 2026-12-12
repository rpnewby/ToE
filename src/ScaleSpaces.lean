import Mathlib
import ContinuumBarrier

/-!
# Scale registration of ℝ⁴ and of quantum state spaces

`ScaleRegistration` registered U(1) as a limit of finite registrations. This file does the
same for every space the laws need, by one construction.

`ScaleData X Λ` is a registration of X by scale: at each replay t a mark `m t x` with finitely
many values, each scale's mark determined by the next (`refine`), and points separated by their
whole history (`sep`).
* `toSystem_A`, `toSystem_C`, `toSystem_F`, `toSystem_history`: it satisfies A, C and F at every
  replay and separates by history.
* `toSystem_not_R`, `toSystem_not_S`: on an infinite space, R fails at every replay and literal S
  fails (the continuum barrier). R and S hold in their scale forms only.
* `dyadic`: any injective u : X → [0, 1] gives scale data (dyadic marks ⌊2^t u⌋).
* `real`: ℝ, through u = (arctan x + π/2)/π.
* `pi`, `comap`: scale data passes to finite products and along injective maps.
* `spacetime`: ℝ⁴. `complex`: ℂ. `states n`: the unit vectors of ℂⁿ, the pure state space.

So every continuum the laws use (the U(1) of L0, the state spaces of L5, the ℝ⁴ of L10 and L18)
is a limit of finite registrations satisfying A, C and F at each scale.
-/

namespace ToE.ScaleSpaces

open ToE.SixConditions ToE.ContinuumBarrier Real

structure ScaleData (X Λ : Type) where
  m : ℕ → X → Λ
  fin : ∀ t, (Set.range (m t)).Finite
  r : ℕ → Λ → Λ
  refine : ∀ t x, m t x = r t (m (t + 1) x)
  sep : ∀ x y, (∀ t, m t x = m t y) → x = y

variable {X Λ : Type}

abbrev ScaleData.toSystem (D : ScaleData X Λ) : System where
  Ω := X
  Λ := Λ
  reg x l t := l = D.m t x

theorem toSystem_A (D : ScaleData X Λ) (t : ℕ) : AAt D.toSystem t := by
  classical
  refine ⟨(D.fin t).toFinset.toList, fun x l hl => ?_⟩
  have hl' : l = D.m t x := hl
  rw [Finset.mem_toList, Set.Finite.mem_toFinset, hl']
  exact ⟨x, rfl⟩

theorem toSystem_C (D : ScaleData X Λ) (t : ℕ) : CAt D.toSystem t := by
  intro _ l k hl hk
  have hl' : l = D.m t _ := hl
  have hk' : k = D.m t _ := hk
  rw [hl', hk']

theorem toSystem_F (D : ScaleData X Λ) (t : ℕ) : FAt D.toSystem t :=
  fun x => ⟨D.m t x, rfl⟩

theorem toSystem_history (D : ScaleData X Λ) : HistorySeparates D.toSystem := by
  intro x y h
  apply D.sep
  intro t
  have := (h t (D.m t x)).1 rfl
  exact this

theorem toSystem_not_R (D : ScaleData X Λ) [Infinite X] (t : ℕ) : ¬ RAt D.toSystem t := by
  intro hR
  have := finite_of_RAF D.toSystem t hR (toSystem_A D t) (toSystem_F D t)
  exact not_finite X

theorem toSystem_not_S (D : ScaleData X Λ) [Infinite X] : ¬ Always (SAt D.toSystem) := by
  intro hS
  have := finite_of_history D.toSystem hS (toSystem_C D) 0 (toSystem_F D 0) (toSystem_A D 0)
    (toSystem_history D)
  exact not_finite X

/-- Dyadic scale data from an injective map into [0, 1]. -/
noncomputable def dyadic (u : X → ℝ) (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1)
    (hinj : Function.Injective u) : ScaleData X ℕ where
  m t x := ⌊(2 : ℝ) ^ t * u x⌋₊
  fin t := by
    apply (Set.finite_Iic (2 ^ t)).subset
    rintro _ ⟨x, rfl⟩
    apply Nat.floor_le_of_le
    calc (2 : ℝ) ^ t * u x ≤ 2 ^ t * 1 := mul_le_mul_of_nonneg_left (h1 x) (by positivity)
      _ = ((2 ^ t : ℕ) : ℝ) := by push_cast; ring
  r _ n := n / 2
  refine t x := by
    rw [← Nat.floor_div_ofNat]
    congr 1
    rw [pow_succ]
    field_simp
  sep x y h := by
    apply hinj
    by_contra hne
    have key : ∀ a b : X, u a < u b → (∀ t, ⌊(2 : ℝ) ^ t * u a⌋₊ = ⌊(2 : ℝ) ^ t * u b⌋₊) →
        False := by
      intro a b hlt hm
      obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1 / (u b - u a)) (by norm_num : (1 : ℝ) < 2)
      have hd : 0 < u b - u a := by linarith
      have hstep : (2 : ℝ) ^ t * u a + 1 ≤ 2 ^ t * u b := by
        rw [div_lt_iff₀ hd] at ht
        nlinarith
      have hfl : ⌊(2 : ℝ) ^ t * u a⌋₊ + 1 ≤ ⌊(2 : ℝ) ^ t * u b⌋₊ := by
        rw [← Nat.floor_add_one (by have := h0 a; positivity)]
        exact Nat.floor_le_floor hstep
      rw [hm t] at hfl
      omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key x y hlt h
    · exact key y x hlt (fun t => (h t).symm)

noncomputable def realU (x : ℝ) : ℝ := (arctan x + π / 2) / π

/-- ℝ by scale. -/
noncomputable def real : ScaleData ℝ ℕ :=
  dyadic realU
    (fun x => by
      unfold realU
      have := neg_pi_div_two_lt_arctan x
      apply div_nonneg <;> linarith [pi_pos])
    (fun x => by
      unfold realU
      rw [div_le_one pi_pos]
      have := arctan_lt_pi_div_two x
      linarith)
    (fun x y h => by
      unfold realU at h
      have hπ : π ≠ 0 := pi_ne_zero
      have : arctan x = arctan y := by
        field_simp at h
        linarith
      exact arctan_injective this)

/-- Finite products. -/
def pi {ι : Type} [Fintype ι] (D : ScaleData X Λ) : ScaleData (ι → X) (ι → Λ) where
  m t x i := D.m t (x i)
  fin t := by
    apply (Set.Finite.pi (t := fun _ : ι => Set.range (D.m t)) (fun _ => D.fin t)).subset
    rintro _ ⟨x, rfl⟩ i _
    exact ⟨x i, rfl⟩
  r t l i := D.r t (l i)
  refine t x := by funext i; exact D.refine t (x i)
  sep x y h := by
    funext i
    exact D.sep (x i) (y i) (fun t => congrFun (h t) i)

/-- Along an injective map. -/
def comap {Y : Type} (f : Y → X) (hf : Function.Injective f) (D : ScaleData X Λ) :
    ScaleData Y Λ where
  m t y := D.m t (f y)
  fin t := (D.fin t).subset (by rintro _ ⟨y, rfl⟩; exact ⟨f y, rfl⟩)
  r := D.r
  refine t y := D.refine t (f y)
  sep x y h := hf (D.sep (f x) (f y) h)

/-- Spacetime ℝ⁴. -/
noncomputable def spacetime : ScaleData (Fin 4 → ℝ) (Fin 4 → ℕ) := pi real

/-- ℂ, through its real and imaginary parts. -/
noncomputable def complex : ScaleData ℂ (Fin 2 → ℕ) :=
  comap (fun z : ℂ => ![z.re, z.im])
    (fun z w h => Complex.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1))
    (pi real)

/-- The pure states of an n-level system: unit vectors of ℂⁿ. -/
noncomputable def states (n : ℕ) :
    ScaleData {ψ : EuclideanSpace ℂ (Fin n) // ‖ψ‖ = 1} (Fin n → Fin 2 → ℕ) :=
  comap (fun ψ i => (ψ.1 : EuclideanSpace ℂ (Fin n)) i)
    (fun ψ φ h => Subtype.ext (by ext i; exact congrFun h i))
    (pi complex)

end ToE.ScaleSpaces
