import Mathlib
import NativeSigma

/-!
# A time-homogeneous transition forbids lasting motion (NA-G1 variant 2, T3)

Protocol: rpnewby/GRA `docs/NA_G1_PROTOCOL_v2.md`, committed before this file. Candidate T3: the
same relabelling of marks takes each replay's record to the next until settling. This file proves
a strengthened variant, in which the same relabelling also continues across settled-to-settled
steps (a time-homogeneous dynamics from the first complete registration on). Under the protocol's
own wording, which stops at settling, T3 does not constrain σ: with `κ = id`, `k = π` at replay 0 and
`ρ = π⁻¹`, the record reaches `id` at replay 1 and stays, for every `π` (independent review,
19 December 2026). Under that wording the relabelling's power over the transient is tied to σ,
`ρ^d ∘ κ = κ ∘ σ⁻¹` with `d` the transient length, but σ itself is free.

* `homogeneous_fixes`: if registrations from replay `t₀` on are graphs `g t` with
  `g (t + 1) = ρ ∘ g t` and they settle on `κ`, then `ρ` fixes every settled mark.
* `homogeneous_constant`: so if the registration at `t₀` uses only settled marks, it never
  changes, and it already is `κ`.
* `homogeneous_sigma_one`: in particular the native σ (`NativeSigma`) of such a history is the
  identity: a time-homogeneous relabelling dynamics forbids lasting motion.

Reading (prose, corrected after independent review). Lasting motion (σ² ≠ 1, the owner's stage
S4) is incompatible with one relabelling that keeps acting after settling: such a dynamics must
fix the settled marks, so it cannot have moved anything. A dynamics that stops at settling allows
every σ. The other candidates of the protocol, T1 (at most one possibility changes per replay)
and T2 (only settled marks are used), do not constrain σ even together: any permutation is undone
one possibility at a time through transient collisions (the reviewer's construction, checked on
46,232 permutations; not formalised here).
-/

namespace ToE.HomogeneousTransition

open ToE.SixConditions ToE.NativeSigma ToE.SpineInterface

variable {Ω Λ : Type}

theorem homogeneous_fixes (ρ : Λ → Λ) (g : ℕ → Ω → Λ) (κ : Ω → Λ) (t₀ N : ℕ)
    (hstep : ∀ t, t₀ ≤ t → g (t + 1) = ρ ∘ g t) (hset : ∀ t, N ≤ t → g t = κ) :
    ∀ y, ρ (κ y) = κ y := by
  intro y
  have h := hstep (max t₀ N) (le_max_left _ _)
  rw [hset (max t₀ N + 1) (by omega), hset (max t₀ N) (le_max_right _ _)] at h
  exact (congrFun h y).symm

theorem homogeneous_constant (ρ : Λ → Λ) (g : ℕ → Ω → Λ) (κ : Ω → Λ) (t₀ N : ℕ)
    (hstep : ∀ t, t₀ ≤ t → g (t + 1) = ρ ∘ g t) (hset : ∀ t, N ≤ t → g t = κ)
    (hrange : ∀ x, ∃ y, g t₀ x = κ y) : g t₀ = κ := by
  have hfix := homogeneous_fixes ρ g κ t₀ N hstep hset
  have hconst : ∀ j, g (t₀ + j) = g t₀ := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc, hstep (t₀ + j) (Nat.le_add_right _ _), ih]
      funext x
      obtain ⟨y, hy⟩ := hrange x
      simp only [Function.comp_apply, hy, hfix]
  have := hconst (N - t₀ + N)
  rw [hset _ (by omega)] at this
  exact this.symm

/-- **A time-homogeneous relabelling dynamics forbids lasting motion.** -/
theorem homogeneous_sigma_one {s : System} {N t₀ : ℕ} {κ k : s.Ω → s.Λ}
    (hs : SettledBy s N κ) (hk : FirstComplete s κ t₀ k) (hκ : Function.Injective κ)
    (ρ : s.Λ → s.Λ) (g : ℕ → s.Ω → s.Λ) (hg : ∀ t, t₀ ≤ t → Registers s t (g t))
    (hstep : ∀ t, t₀ ≤ t → g (t + 1) = ρ ∘ g t) : nativeSigma hk hκ = 1 := by
  have hset : ∀ t, max N t₀ ≤ t → g t = κ := fun t ht =>
    registers_unique (hg t (le_trans (le_max_right _ _) ht)) (hs t (le_trans (le_max_left _ _) ht))
  have hk0 : k = g t₀ := registers_unique hk.1.1 (hg t₀ le_rfl)
  have hrange : ∀ x, ∃ y, g t₀ x = κ y := by
    intro x
    have hx : g t₀ x ∈ Set.range κ := by
      rw [← hk0, ← hk.1.2.2]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy.symm⟩
  have hgk := homogeneous_constant ρ g κ t₀ (max N t₀) hstep hset hrange
  refine Equiv.ext fun x => hκ ?_
  rw [nativeSigma_spec hk hκ x, hk0, hgk]
  rfl

end ToE.HomogeneousTransition
