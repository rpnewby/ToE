import Mathlib
import Dimension
import ParitySector

/-!
# Power counting arithmetic and the one-family anomaly sums

This file closes the computational part of two physics inputs and isolates what stays cited.

## Power counting (extends `Dimension`)

In D integrated dimensions with a dimensionless action, the canonical mass dimensions are
[φ] = [A] = (D − 2)/2, [ψ] = (D − 1)/2, [∂] = 1, and the Lagrangian density has dimension D.
A monomial with `ns` scalars, `nf` fermions, `nv` gauge fields and `nd` derivatives therefore has
a coupling of dimension `cdim D ns nf nv nd = D − ns (D−2)/2 − nf (D−1)/2 − nv (D−2)/2 − nd`.
* `canonical_fits_dimension`: these dimensions satisfy the hypotheses of
  `Dimension.all_marginal_iff_four` (with the gauge coupling from the covariant derivative).
* Values: gauge (cubic vertex, ψ̄Aψ, quartic vertex), Yukawa, quartic, φ³, φ⁶, four-fermion,
  ψ̄ψφ² (`gauge_dims`, `yukawa_dim`, `quartic_dim`, `phi3_dim`, `phi6_dim`, `four_fermi_dim`,
  `yukawa_sq_dim`).
* `sm_nonneg_iff`: gauge, Yukawa and quartic couplings all have dimension ≥ 0 iff D ≤ 4;
  `sm_marginal_iff`: all exactly dimensionless iff D = 4 (also via `Dimension`:
  `sm_marginal_iff'`); `sm_marginal_unique_nat`: for natural D, D = 4 is the only value.
  `sm_nonneg_nat`: for natural D ≥ 2, nonnegativity holds exactly for D ∈ {2, 3, 4}.
* `d4_cdim`: in D = 4 the coupling dimension is 4 minus the operator dimension
  ns + 3nf/2 + nv + nd, so `d4_negative_of_dim_gt`: every operator of dimension > 4 has a
  negative-dimension coupling (four-fermion, φ⁶, ψ̄ψφ²: `d4_nonrenormalisable_examples`).
* `d4_classification`: in D = 4, the non-derivative scalar/fermion interactions (at least three
  fields, even fermion number) with a coupling of dimension ≥ 0 are exactly φ³, φ⁴ and ψ̄ψφ.
* `four_fermi_negative_iff`: the four-fermion coupling has negative dimension iff D > 2.

## Anomaly sums on one family (extends `ParitySector`)

`ParitySector` already proves, on the sixteen even states (one family with ν^c, left-handed Weyl
form): Σ Y = 0 and Σ Y³ = 0 (`anomaly_Y`, `anomaly_Yq`), Σ Y over colour (anti)triplet states and
over SU(2) doublet states = 0, triplet states = antitriplet states (6 each), and 8 doublet states
(`anomaly_mixed`). The family content itself is `even_sector_is_one_family`. Here we add:
* `even_linear_trace`, `even_cubic_trace`: for every traceless diagonal generator x of the five
  modes (any Cartan element of su(5), hence of su(3) ⊕ su(2) ⊕ u(1)_Y), Tr x = 0 and Tr x³ = 0 on
  the sixteen, with x acting as a derivation. By polarisation this contains every cubic
  anomaly between Cartan generators.
* Explicit traces with the generators as derivations (`trace_sums`): Tr(T₃² Y) = 0 (SU(2)²Y),
  Tr(t₃² Y) = Tr(t₈² Y) = 0 (SU(3)²Y), Tr(t₈³) = 0 (SU(3)³ d-symbol), Tr(T₃³) = 0,
  Tr(t₃² T₃) = 0, in integer units (2T₃, 2t₃, 2√3 t₈, 6Y).
* `witten_even`: the doublet states number 8, i.e. 4 doublets (3 colours of Q and L), an even
  number: no Witten SU(2) anomaly.

## What stays cited
(a) The power counting theorem: a local interaction is renormalisable iff its coupling has
non-negative mass dimension (plus the bridge clause that persistent couplings are marginal).
(b) Wess–Zumino consistency: gauge anomalies (perturbative, via the traces above, and the global
SU(2) anomaly, via the doublet parity) must cancel; and that Tr(T_a T_b Y) ∝ δ_ab, so the Cartan
traces represent the full invariant tensors (Schur / Chevalley restriction).
These are physical principles; all arithmetic is proved here or in the imported files.
-/

namespace ToE.CountingAndAnomalies

open Finset ToE.ParitySector

/-! ## 1. Power counting -/

/-- Mass dimension of the coupling of a monomial with `ns` scalars, `nf` fermions, `nv` gauge
fields and `nd` derivatives, in D dimensions with canonical field dimensions. -/
def cdim (D ns nf nv nd : ℚ) : ℚ :=
  D - ns * ((D - 2) / 2) - nf * ((D - 1) / 2) - nv * ((D - 2) / 2) - nd

/-- The canonical dimensions satisfy the kinetic and covariant-derivative equations used in
`Dimension`. -/
theorem canonical_fits_dimension (D : ℚ) :
    2 * ((D - 2) / 2) + 2 = D ∧ (4 - D) / 2 + (D - 2) / 2 = 1 ∧ 2 * ((D - 1) / 2) + 1 = D ∧
    cdim D 1 2 0 0 + 2 * ((D - 1) / 2) + (D - 2) / 2 = D ∧
    cdim D 4 0 0 0 + 4 * ((D - 2) / 2) = D := by
  unfold cdim; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Gauge coupling from the cubic vertex A A ∂A, the fermion vertex ψ̄Aψ, and (squared) from
the quartic vertex A⁴. -/
theorem gauge_dims (D : ℚ) :
    cdim D 0 0 3 1 = (4 - D) / 2 ∧ cdim D 0 2 1 0 = (4 - D) / 2 ∧
    cdim D 0 0 4 0 = 2 * ((4 - D) / 2) := by
  unfold cdim; refine ⟨?_, ?_, ?_⟩ <;> ring

theorem yukawa_dim (D : ℚ) : cdim D 1 2 0 0 = (4 - D) / 2 := by unfold cdim; ring
theorem quartic_dim (D : ℚ) : cdim D 4 0 0 0 = 4 - D := by unfold cdim; ring
theorem phi3_dim (D : ℚ) : cdim D 3 0 0 0 = (6 - D) / 2 := by unfold cdim; ring
theorem phi6_dim (D : ℚ) : cdim D 6 0 0 0 = 6 - 2 * D := by unfold cdim; ring
theorem four_fermi_dim (D : ℚ) : cdim D 0 4 0 0 = 2 - D := by unfold cdim; ring
theorem yukawa_sq_dim (D : ℚ) : cdim D 2 2 0 0 = 3 - D := by unfold cdim; ring

/-- Gauge, Yukawa and quartic couplings all have non-negative dimension iff D ≤ 4. -/
theorem sm_nonneg_iff (D : ℚ) :
    (0 ≤ cdim D 0 0 3 1 ∧ 0 ≤ cdim D 1 2 0 0 ∧ 0 ≤ cdim D 4 0 0 0) ↔ D ≤ 4 := by
  rw [(gauge_dims D).1, yukawa_dim, quartic_dim]
  constructor
  · rintro ⟨_, _, h⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The three Standard-Model interaction types are simultaneously marginal iff D = 4. -/
theorem sm_marginal_iff (D : ℚ) :
    (cdim D 0 0 3 1 = 0 ∧ cdim D 1 2 0 0 = 0 ∧ cdim D 4 0 0 0 = 0) ↔ D = 4 := by
  rw [(gauge_dims D).1, yukawa_dim, quartic_dim]
  constructor
  · rintro ⟨_, _, h⟩; linarith
  · intro h; refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The same, obtained from `Dimension.all_marginal_iff_four` with the canonical dimensions. -/
theorem sm_marginal_iff' (D : ℚ) :
    ((4 - D) / 2 = 0 ∧ cdim D 1 2 0 0 = 0 ∧ cdim D 4 0 0 0 = 0) ↔ D = 4 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := canonical_fits_dimension D
  exact ToE.Dimension.all_marginal_iff_four D _ _ _ _ _ _ h1 h2 h3 h1 h4 h5

/-- For natural D, D = 4 is the unique dimension where all three are marginal. -/
theorem sm_marginal_unique_nat (D : ℕ) :
    (cdim D 0 0 3 1 = 0 ∧ cdim D 1 2 0 0 = 0 ∧ cdim D 4 0 0 0 = 0) ↔ D = 4 := by
  rw [sm_marginal_iff]; norm_cast

/-- For natural D ≥ 2, the three couplings are all non-negative exactly for D ∈ {2, 3, 4}. -/
theorem sm_nonneg_nat (D : ℕ) (hD : 2 ≤ D) :
    (0 ≤ cdim D 0 0 3 1 ∧ 0 ≤ cdim D 1 2 0 0 ∧ 0 ≤ cdim D 4 0 0 0) ↔ D = 2 ∨ D = 3 ∨ D = 4 := by
  rw [sm_nonneg_iff]
  constructor
  · intro h; have : D ≤ 4 := by exact_mod_cast h
    omega
  · rintro (h | h | h) <;> subst h <;> norm_num

/-- In D = 4 the coupling dimension is 4 minus the operator dimension. -/
theorem d4_cdim (ns nf nv nd : ℚ) :
    cdim 4 ns nf nv nd = 4 - (ns + 3 / 2 * nf + nv + nd) := by unfold cdim; ring

/-- In D = 4, every operator of dimension > 4 has a negative-dimension coupling. -/
theorem d4_negative_of_dim_gt (ns nf nv nd : ℚ) (h : 4 < ns + 3 / 2 * nf + nv + nd) :
    cdim 4 ns nf nv nd < 0 := by rw [d4_cdim]; linarith

theorem d4_nonrenormalisable_examples :
    cdim 4 0 4 0 0 < 0 ∧ cdim 4 6 0 0 0 < 0 ∧ cdim 4 2 2 0 0 < 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [d4_cdim]; norm_num)

/-- In D = 4, the non-derivative interactions of scalars and fermions (at least three fields,
even fermion number) with coupling of dimension ≥ 0 are exactly φ³, φ⁴ and ψ̄ψφ. -/
theorem d4_classification (ns nf : ℕ) (h3 : 3 ≤ ns + nf) (he : Even nf) :
    0 ≤ cdim 4 ns nf 0 0 ↔ (ns = 3 ∧ nf = 0) ∨ (ns = 4 ∧ nf = 0) ∨ (ns = 1 ∧ nf = 2) := by
  rw [d4_cdim]
  have key : (0 : ℚ) ≤ 4 - ((ns : ℚ) + 3 / 2 * nf + 0 + 0) ↔ 2 * ns + 3 * nf ≤ 8 := by
    constructor
    · intro h; have : (2 * ns + 3 * nf : ℚ) ≤ 8 := by linarith
      exact_mod_cast this
    · intro h; have : (2 * ns + 3 * nf : ℚ) ≤ 8 := by exact_mod_cast h
      linarith
  rw [key]
  obtain ⟨k, rfl⟩ := he
  constructor
  · intro h
    have hk : k ≤ 1 := by omega
    have hs : ns ≤ 4 := by omega
    interval_cases k <;> interval_cases ns <;> simp_all
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> omega

/-- The four-fermion coupling has negative dimension iff D > 2. -/
theorem four_fermi_negative_iff (D : ℚ) : cdim D 0 4 0 0 < 0 ↔ 2 < D := by
  rw [four_fermi_dim]; constructor <;> intro h <;> linarith

/-! ## 2. Anomaly sums on the even sixteen -/

/-- Weight of a monomial e_S under a diagonal generator x (acting as a derivation). -/
def wt (x : Fin 5 → ℚ) (S : State) : ℚ := ∑ i ∈ S, x i

/-- The sixteen even states, listed. -/
theorem evenStates_eq : evenStates = {∅, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3},
    {1, 4}, {2, 3}, {2, 4}, {3, 4}, {1, 2, 3, 4}, {0, 2, 3, 4}, {0, 1, 3, 4}, {0, 1, 2, 4},
    {0, 1, 2, 3}} := by decide

/-- Gravitational: Tr x = 0 on the sixteen for every traceless diagonal generator. -/
theorem even_linear_trace (x : Fin 5 → ℚ) (hx : ∑ i, x i = 0) :
    ∑ S ∈ evenStates, wt x S = 0 := by
  rw [Fin.sum_univ_five] at hx
  rw [evenStates_eq]
  unfold wt
  repeat rw [Finset.sum_insert (by decide)]
  simp only [Finset.sum_singleton, Finset.sum_empty]
  repeat rw [Finset.sum_insert (by decide)]
  simp only [Finset.sum_singleton]
  linear_combination 8 * hx

/-- Cubic: Tr x³ = 0 on the sixteen for every traceless diagonal generator (all Cartan cubic
anomalies of su(5) ⊇ su(3) ⊕ su(2) ⊕ u(1)_Y, by polarisation). -/
theorem even_cubic_trace (x : Fin 5 → ℚ) (hx : ∑ i, x i = 0) :
    ∑ S ∈ evenStates, wt x S ^ 3 = 0 := by
  rw [Fin.sum_univ_five] at hx
  have h4 : x 4 = -(x 0 + x 1 + x 2 + x 3) := by linarith
  rw [evenStates_eq]
  unfold wt
  repeat rw [Finset.sum_insert (by decide)]
  simp only [Finset.sum_singleton, Finset.sum_empty]
  repeat rw [Finset.sum_insert (by decide)]
  simp only [Finset.sum_singleton]
  rw [h4]; ring

/-- Integer weight of a state under an integer diagonal generator. -/
def iw (x : Fin 5 → ℤ) (S : State) : ℤ := ∑ i ∈ S, x i

/-- 2T₃, 2t₃, 2√3 t₈ on the five modes (6Y is `ParitySector.y6`). -/
def T3 : Fin 5 → ℤ := ![0, 0, 0, 1, -1]
def t3 : Fin 5 → ℤ := ![1, -1, 0, 0, 0]
def t8 : Fin 5 → ℤ := ![1, 1, -2, 0, 0]

/-- Explicit trace anomalies on the sixteen: SU(2)²Y, SU(3)²Y (two Cartan directions),
SU(3)³, SU(2)³ and SU(3)²SU(2). -/
theorem trace_sums :
    ∑ S ∈ evenStates, iw T3 S ^ 2 * Y6 S = 0 ∧
    ∑ S ∈ evenStates, iw t3 S ^ 2 * Y6 S = 0 ∧
    ∑ S ∈ evenStates, iw t8 S ^ 2 * Y6 S = 0 ∧
    ∑ S ∈ evenStates, iw t8 S ^ 3 = 0 ∧
    ∑ S ∈ evenStates, iw T3 S ^ 3 = 0 ∧
    ∑ S ∈ evenStates, iw t3 S ^ 2 * iw T3 S = 0 := by decide

/-- Witten's SU(2) anomaly: 8 doublet states, i.e. 4 doublets (3 colours of Q and L), even. -/
theorem witten_even :
    (evenStates.filter (fun S => nb S = 1)).card = 2 * 4 ∧ Even 4 ∧
    (evenStates.filter (fun S => nb S = 1 ∧ na S = 1)).card = 2 * 3 ∧
    (evenStates.filter (fun S => nb S = 1 ∧ na S ≠ 1)).card = 2 * 1 := by
  refine ⟨(anomaly_mixed).2.2.2, by decide, by decide, by decide⟩

end ToE.CountingAndAnomalies
