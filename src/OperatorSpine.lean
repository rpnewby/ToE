import Mathlib

/-!
# The operator spine κ, τ, σ → ω (EKOS `toe:operator:*`)

Source definitions (EKOS ToE authority, `CURRENT_OPERATOR_SPINE`):
* κ: "normal cone or feasibility operator"; admits lawful support.
* τ: "linear coupling or transport through A and A*"; routes continuation.
* σ: "load or forcing through a subgradient ∂Φ"; selection and magnitude.
* ω: "J_{λ𝒯}, the resolvent of the maximal-monotone combined operator"; "returns an admissible
  closed image or typed failure; it is not a free selector".

Set-valued operators on a real inner product space E are maps E → Set E.

* `normalCone_monotone`: κ, the normal cone of any set K, is monotone.
* `subdiff_monotone`: σ, the subdifferential of any function Φ, is monotone.
* `skew_monotone`: τ, a linear coupling with ⟪L x, x⟫ = 0 (the A / −A* block form), is monotone.
* `add_monotone`: so the combined operator 𝒯 = κ + τ + σ is monotone.
* `resolvent_firm`: for λ > 0 the resolvent J_{λ𝒯} is firmly nonexpansive. Hence
  `resolvent_single_valued` (ω returns at most one image: it is not a free selector) and
  `resolvent_nonexpansive` (ω never increases distances).
* `resolvent_fixed_iff_zero`: the images ω fixes are exactly the zeros of 𝒯, the balance points
  of κ + τ + σ.

Cited, not formalised: existence of an image for every input (Minty's theorem, which needs
maximality). Where no image exists, ω returns the source's typed failure. Stays a reading: that the
registration-level κ of `KappaFormation` is the feasibility operator here (the link between the
counting layer and the operator layer). R_ω and re-entry have no source definition.
-/

namespace ToE.OperatorSpine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- Monotone set-valued operator. -/
def Mono (T : E → Set E) : Prop :=
  ∀ x y u v, u ∈ T x → v ∈ T y → 0 ≤ ⟪u - v, x - y⟫

/-- κ: the normal cone of K. -/
def normalCone (K : Set E) (x : E) : Set E := {u | x ∈ K ∧ ∀ y ∈ K, ⟪u, y - x⟫ ≤ 0}

/-- σ: the subdifferential of Φ. -/
def subdiff (Φ : E → ℝ) (x : E) : Set E := {g | ∀ y, Φ x + ⟪g, y - x⟫ ≤ Φ y}

/-- τ: a linear coupling as a single-valued operator. -/
def linOp (L : E →L[ℝ] E) (x : E) : Set E := {L x}

/-- Sum of set-valued operators. -/
def addOp (T S : E → Set E) (x : E) : Set E := {w | ∃ u ∈ T x, ∃ v ∈ S x, w = u + v}

/-- ω: the resolvent J_{λT}. -/
def resolvent (T : E → Set E) (lam : ℝ) (z : E) : Set E := {x | ∃ u ∈ T x, x + lam • u = z}

lemma inner_swap_sub (u x y : E) : ⟪u, x - y⟫ = -⟪u, y - x⟫ := by
  rw [← inner_neg_right, neg_sub]

theorem normalCone_monotone (K : Set E) : Mono (normalCone K) := by
  rintro x y u v ⟨hx, hu⟩ ⟨hy, hv⟩
  have h1 := hu y hy
  have h2 := hv x hx
  rw [inner_sub_left, inner_swap_sub u x y]
  linarith

theorem subdiff_monotone (Φ : E → ℝ) : Mono (subdiff Φ) := by
  intro x y g h hg hh
  have h1 := hg y
  have h2 := hh x
  rw [inner_sub_left, inner_swap_sub g x y]
  linarith

theorem skew_monotone (L : E →L[ℝ] E) (hL : ∀ x, ⟪L x, x⟫ = 0) : Mono (linOp L) := by
  rintro x y u v rfl rfl
  rw [← map_sub, hL]

theorem add_monotone {T S : E → Set E} (hT : Mono T) (hS : Mono S) : Mono (addOp T S) := by
  rintro x y _ _ ⟨u1, hu1, v1, hv1, rfl⟩ ⟨u2, hu2, v2, hv2, rfl⟩
  have e : u1 + v1 - (u2 + v2) = (u1 - u2) + (v1 - v2) := by abel
  rw [e, inner_add_left]
  have := hT x y u1 u2 hu1 hu2
  have := hS x y v1 v2 hv1 hv2
  linarith

theorem resolvent_firm {T : E → Set E} (hT : Mono T) {lam : ℝ} (hl : 0 < lam) {z w x y : E}
    (hx : x ∈ resolvent T lam z) (hy : y ∈ resolvent T lam w) :
    ‖x - y‖ ^ 2 ≤ ⟪x - y, z - w⟫ := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  have e : x + lam • u - (y + lam • v) = (x - y) + lam • (u - v) := by
    rw [smul_sub]; abel
  rw [e, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hm := hT x y u v hu hv
  rw [real_inner_comm] at hm
  nlinarith

theorem resolvent_single_valued {T : E → Set E} (hT : Mono T) {lam : ℝ} (hl : 0 < lam)
    {z x y : E} (hx : x ∈ resolvent T lam z) (hy : y ∈ resolvent T lam z) : x = y := by
  have h := resolvent_firm hT hl hx hy
  rw [sub_self, inner_zero_right] at h
  have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

theorem resolvent_nonexpansive {T : E → Set E} (hT : Mono T) {lam : ℝ} (hl : 0 < lam)
    {z w x y : E} (hx : x ∈ resolvent T lam z) (hy : y ∈ resolvent T lam w) :
    ‖x - y‖ ≤ ‖z - w‖ := by
  have h := resolvent_firm hT hl hx hy
  have hc := real_inner_le_norm (x - y) (z - w)
  by_cases h0 : ‖x - y‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem resolvent_fixed_iff_zero (T : E → Set E) {lam : ℝ} (hl : lam ≠ 0) (x : E) :
    x ∈ resolvent T lam x ↔ (0 : E) ∈ T x := by
  constructor
  · rintro ⟨u, hu, h⟩
    have h2 : lam • u = 0 := by
      have := congrArg (fun t => t - x) h
      simpa using this
    rcases smul_eq_zero.1 h2 with h1 | h1
    · exact absurd h1 hl
    · exact h1 ▸ hu
  · intro h
    exact ⟨0, h, by simp⟩

end ToE.OperatorSpine
