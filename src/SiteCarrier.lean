import Mathlib

/-!
# NA-H1 Part C: direct native permutation transport has no continuum connection (SYM-3)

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

Reading. Direct native transport in a common frame cannot carry a continuous connection: links
whose difference quotient `(U - 1) / a` stays bounded are eventually the identity, so the
difference quotient is zero. This also holds along any refinement sequence `a_k → 0` with any edge
sets (apply `close_perm_trivial` edge by edge once `C a_k < 1`).

Independent review (19 Dec, Codex, review.json sha256 adb32368, SURVIVES WITH CORRECTION): the
theorems survive. The broader readings FAIL: (1) a uniform `O(a)` bound is not the only meaning of
"inducing a connection", and the result is frame-dependent (independent relabellings at the
endpoints, allowed by `NativeGauge`, turn identity transport into swaps on every edge without
changing loop data); (2) coarse-grained or statistical limits are not excluded: for a three-cycle
acting by `ω = exp(2πi/3)` on the plane orthogonal to `(1, 1, 1)`, a block of links in which a
fraction `p = λ a + o(a)` are the cycle and the rest identities has mean `1 + p(ω − 1)`, whose polar
rotation has difference quotient tending to `i λ √3 / 2`, a nonzero effective rotation at fixed fibre
size; (3) growing cyclic groups approximate `U(1)` phases. So this module is a conditional no-go for
direct local transport in a common frame; it does not close SYM-3. The reviewer's block-statistics
construction is a positive lead: an effective continuous connection can emerge from native
three-cycle links, projected onto the lasting complex structure, if common frames, block
statistics, the projection and a local gauge law are justified. No carrier adjacency, ruler or
refinement is constructed here.

Classification: conditional no-go (direct transport in a common frame); SYM-3 stays open.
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
