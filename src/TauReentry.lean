import Mathlib
import TauSelfAction

/-!
# Re-entry: what τ as κ self-action needs (closes the type gap in `TauSelfAction`)

`KappaFormation` gives κ as an injective map from possibilities Ω to marks Λ. `TauSelfAction`
states its results for an injective self-map Ω → Ω, so it silently identifies marks with
possibilities ("re-entry"). This file makes re-entry an explicit, named hypothesis and proves
what it costs.

* `reentry_selfmap_injective`: if re-entry is an injective map ρ : Λ → Ω, then ρ ∘ κ is an
  injective self-map of Ω, so every result of `TauSelfAction` applies to it.
* `reentry_forces_bijection`: on finite Ω, Λ, an injective κ : Ω → Λ and an injective re-entry
  ρ : Λ → Ω force both to be bijections: re-entry is possible only when marks and possibilities
  are equinumerous, and then no mark is unused.
* `no_reentry_if_spare_marks`: if some mark is outside the range of κ while Λ is finite and κ is
  injective, no injective re-entry exists. So τ needs κ to use every mark.

Stays a reading: that κ self-action is iteration of ρ ∘ κ, and which ρ is physical. The step from
the cyclic group to a continuous U(1) stays open, as in `TauSelfAction`.
-/

namespace ToE.TauReentry

variable {Ω Λ : Type}

theorem reentry_selfmap_injective (κ : Ω → Λ) (ρ : Λ → Ω)
    (hκ : Function.Injective κ) (hρ : Function.Injective ρ) :
    Function.Injective (ρ ∘ κ) :=
  hρ.comp hκ

theorem reentry_tau_abelian [Finite Ω] (κ : Ω → Λ) (ρ : Λ → Ω)
    (hκ : Function.Injective κ) (hρ : Function.Injective ρ) (a b : ℤ) :
    ToE.TauSelfAction.tau (ρ ∘ κ) (reentry_selfmap_injective κ ρ hκ hρ) ^ a *
        ToE.TauSelfAction.tau (ρ ∘ κ) (reentry_selfmap_injective κ ρ hκ hρ) ^ b =
      ToE.TauSelfAction.tau (ρ ∘ κ) (reentry_selfmap_injective κ ρ hκ hρ) ^ b *
        ToE.TauSelfAction.tau (ρ ∘ κ) (reentry_selfmap_injective κ ρ hκ hρ) ^ a :=
  ToE.TauSelfAction.tau_abelian _ _ a b

theorem reentry_forces_bijection [Finite Ω] [Finite Λ] (κ : Ω → Λ) (ρ : Λ → Ω)
    (hκ : Function.Injective κ) (hρ : Function.Injective ρ) :
    Function.Bijective κ ∧ Function.Bijective ρ := by
  have hle : Nat.card Ω ≤ Nat.card Λ := Nat.card_le_card_of_injective κ hκ
  have hge : Nat.card Λ ≤ Nat.card Ω := Nat.card_le_card_of_injective ρ hρ
  exact ⟨(Function.Injective.bijective_of_nat_card_le hκ hge),
    (Function.Injective.bijective_of_nat_card_le hρ hle)⟩

theorem no_reentry_if_spare_marks [Finite Ω] [Finite Λ] (κ : Ω → Λ)
    (hκ : Function.Injective κ) (l : Λ) (hl : ∀ x, κ x ≠ l) :
    ¬ ∃ ρ : Λ → Ω, Function.Injective ρ := by
  rintro ⟨ρ, hρ⟩
  obtain ⟨⟨_, hsurj⟩, _⟩ := reentry_forces_bijection κ ρ hκ hρ
  obtain ⟨x, hx⟩ := hsurj l
  exact hl x hx

end ToE.TauReentry
