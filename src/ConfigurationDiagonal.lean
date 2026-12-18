/-!
# No registration exhausts the configuration space

Succession registers the naturals one after another. A configuration assigns one of two states
to every position, so a configuration over ℕ is a function `ℕ → Bool`. A registration of
configurations is a function `reg : X → (X → Bool)` that assigns a configuration to each
registered position.

The diagonal configuration reverses the state of the `n`-th registered configuration at position
`n`. It differs from every registered configuration at one position at least, so no registration
reaches every configuration.

* `not_registrable`: for every type `X`, every registration `X → (X → Bool)` misses some
  configuration.
* `config_not_registrable`: the case of succession, `X = ℕ`.
* `subsets_not_registrable`: the same with configurations as predicates `X → Prop`, the
  power-set step, so repeating the construction never closes the gap.

All three use no axioms, not even `propext`: the diagonal argument is constructive.

What this does not settle: whether GM's generators form the completed function space `ℕ → Bool`
as an object. Lean's type theory takes function types as given; that formation step is the open
premise, and the cardinal hierarchy of Cantor follows from it with this result.
-/

namespace ToE.ConfigurationDiagonal

/-- Every registration of two-state configurations over `X` misses the diagonal configuration. -/
theorem not_registrable {X : Type} (reg : X → (X → Bool)) :
    ∃ c : X → Bool, ∀ n, reg n ≠ c :=
  ⟨fun n => !(reg n n), fun n h => by
    have := congrFun h n
    revert this
    cases reg n n <;> intro h' <;> cases h'⟩

/-- Succession: no list `ℕ → (ℕ → Bool)` contains every infinite two-state configuration. -/
theorem config_not_registrable (reg : Nat → (Nat → Bool)) :
    ∃ c : Nat → Bool, ∀ n, reg n ≠ c :=
  not_registrable reg

/-- The power-set step: no registration `X → (X → Prop)` reaches every predicate on `X`. -/
theorem subsets_not_registrable {X : Type} (reg : X → (X → Prop)) :
    ∃ c : X → Prop, ∀ n, reg n ≠ c :=
  ⟨fun n => ¬ reg n n, fun n h => by
    have e : reg n n = ¬ reg n n := congrFun h n
    have hn : ¬ reg n n := fun hr => (e ▸ hr) hr
    exact hn (e ▸ hn)⟩

end ToE.ConfigurationDiagonal
