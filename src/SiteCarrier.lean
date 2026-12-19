import Mathlib

/-!
# NA-H1 Part C: native permutation transport has no continuum connection (SYM-3)

Protocol: rpnewby/GRA `docs/NA_H1_PROTOCOL.md` (PR #179), Part C, question (1): on the site carrier
(finitely many sites, each with a copy of the native record, native permutation gauge on the links
between sites, `NativeGauge`), does native transport induce, as the spacing `a` goes to zero, a
connection valued in the continuous lasting symmetry, or can that be ruled out?

Native links are permutations of the `n` possibilities (`NativeGauge.regC`, `possC`, `markC`).
Read as permutation matrices, a continuum connection `A` would need links `U = 1 + a A + o(a)`,
that is, links within `C a` of the identity for small `a`.

* `perm_entry_gap`: a permutation matrix that is not the identity has a diagonal entry `0`, so it
  differs from the identity matrix by `1` in that entry.
* `close_perm_trivial`: a permutation matrix whose entries are all within `ε < 1` of the identity's
  is the identity.
* `continuum_links_trivial`: if a family of native link fields `U a x` (any sites `x`) satisfies
  `|U a x - 1| ≤ C a` entrywise for all small `a`, then every link is the identity once
  `a < 1 / C`.
* `induced_connection_zero`: so the induced connection `(U a x - 1) / a` is zero for all small
  `a`: native permutation transport induces only the trivial continuum connection.

Reading. On the pre-registered site carrier, local continuous gauge structure cannot arise from
native transport: the native gauge group is finite, its non-identity elements stay a fixed distance
from the identity, and a continuum limit of links forces them to the identity. This is the
"proof that it cannot arise" branch of SYM-3's criterion, for this carrier and for any carrier whose
links are native permutations. A continuous connection needs links valued in the continuous
lasting symmetry, which `NativeGauge` showed is not a redundancy of the record; admitting such
links is a new premise. The non-trivial native content survives only as discrete holonomy
(curvature on the pre-settling transient), not as a field.

Classification: no-go (SYM-3, native permutation transport).
-/

namespace ToE.SiteCarrier

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The permutation matrix of `σ`: entry `(i, j)` is `1` when `σ i = j`. -/
def pm (σ : Equiv.Perm n) : Matrix n n ℝ := fun i j => if σ i = j then 1 else 0

theorem pm_one : pm (1 : Equiv.Perm n) = 1 := by
  ext i j
  simp only [pm, Matrix.one_apply, Equiv.Perm.one_apply]
  split_ifs <;> simp_all

/-- **A non-identity permutation matrix differs from the identity by `1` on the diagonal.** -/
theorem perm_entry_gap {σ : Equiv.Perm n} (h : σ ≠ 1) : ∃ i, |(pm σ - 1) i i| = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra hc
    push Not at hc
    exact h (Equiv.ext hc)
  exact ⟨i, by simp [pm, hi]⟩

/-- **A permutation matrix entrywise within `ε < 1` of the identity is the identity.** -/
theorem close_perm_trivial {σ : Equiv.Perm n} {ε : ℝ} (hε : ε < 1)
    (h : ∀ i j, |(pm σ - 1) i j| ≤ ε) : σ = 1 := by
  by_contra hσ
  obtain ⟨i, hi⟩ := perm_entry_gap hσ
  have := h i i
  linarith

/-- **Continuum links are trivial.** A family of native link fields within `C a` of the identity
has every link equal to the identity once `C a < 1`. -/
theorem continuum_links_trivial {X : Type} (U : ℝ → X → Equiv.Perm n) {C a₀ : ℝ}
    (hb : ∀ a, 0 < a → a < a₀ → ∀ x i j, |(pm (U a x) - 1) i j| ≤ C * a) :
    ∀ a, 0 < a → a < a₀ → C * a < 1 → ∀ x, U a x = 1 :=
  fun a ha ha₀ hC x => close_perm_trivial hC (hb a ha ha₀ x)

/-- **The induced connection is zero.** -/
theorem induced_connection_zero {X : Type} (U : ℝ → X → Equiv.Perm n) {C a₀ : ℝ}
    (hb : ∀ a, 0 < a → a < a₀ → ∀ x i j, |(pm (U a x) - 1) i j| ≤ C * a) :
    ∀ a, 0 < a → a < a₀ → C * a < 1 → ∀ x, a⁻¹ • (pm (U a x) - 1) = 0 := by
  intro a ha ha₀ hC x
  rw [continuum_links_trivial U hb a ha ha₀ hC x, pm_one, sub_self, smul_zero]

/-- The bound is needed only for small `a`: for every `C` some spacing makes all links trivial. -/
theorem eventually_trivial {X : Type} (U : ℝ → X → Equiv.Perm n) {C a₀ : ℝ} (ha₀ : 0 < a₀)
    (hb : ∀ a, 0 < a → a < a₀ → ∀ x i j, |(pm (U a x) - 1) i j| ≤ C * a) :
    ∃ a₁, 0 < a₁ ∧ ∀ a, 0 < a → a < a₁ → ∀ x, U a x = 1 := by
  refine ⟨min a₀ (1 / (|C| + 1)), lt_min ha₀ (by positivity), fun a ha ha₁ x => ?_⟩
  have h1 : a < a₀ := lt_of_lt_of_le ha₁ (min_le_left _ _)
  have h2 : a < 1 / (|C| + 1) := lt_of_lt_of_le ha₁ (min_le_right _ _)
  have hC : C * a < 1 := by
    have hpos : 0 < |C| + 1 := by positivity
    have : a * (|C| + 1) < 1 := by rwa [lt_div_iff₀ hpos] at h2
    nlinarith [le_abs_self C, ha.le]
  exact continuum_links_trivial U hb a ha h1 hC x

end ToE.SiteCarrier
