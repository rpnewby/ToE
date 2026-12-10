# Premise register

Every claim the book rests on, with its exact status. A status of **Lean** means a kernel-checked theorem in `src/`, built by `scripts/check.sh`. **Not derivable** means a Lean theorem shows that the claim does not follow from what is admitted, so it needs a further law. **Cited** means the claim rests on established mathematics or physics that is not formalised here; the book must say so and must not call it proved by the programme. **Open** means neither a proof nor a no-go exists yet.

## Genesis

| Claim | Status | Where |
|---|---|---|
| The six conditions are consistent | Lean | `PBirth_canon` |
| Each condition is independent of the other five | Lean | `independence_O` … `independence_S` |
| P ⇔ Q, with every condition from some replay on | Lean (a characterisation; Q mirrors the six clause by clause) | `P_iff_Q` |
| The book's first amendment (F only at some replay) | Refuted in Lean | `PAmended_not_imp_Q` |
| The six fix the carrier's size | Not derivable: every n ≥ 2 has a model | `carrier_size_not_forced` |
| A burden law from the six conditions alone | Not derivable: two registrations with the same truth value of every condition carry 1 and 3 merged pairs. Both fail R, so both lie outside the models of P, where merged pairs are eventually zero; the result shows that the burden of a non-admissible registration needs graded inputs | `burden_not_function_of_conditions` |
| Rank law: ordered pairs (x, y) with q x = q y number \|V\|·\|ker q\| (ordered, diagonal included; unordered distinct pairs are (\|V\|·\|ker q\| − \|V\|)/2) | Lean | `card_fibrePairs` |
| The coarse-graining whose kernel pair is transport | Open: no admissibility notion for coarse-grainings is defined in the record. (A first no-go attempt was rejected in review as vacuous.) | |
| Υ unique in its admissible class | Not derivable under the stated conditions (non-negative, zero only on the zero triple): positive weightings rank burdens differently. Adding permutation symmetry and a normalisation would change this | `upsilon_admissible`, `norm_not_unique` |
| Balance, signed Σ(W) = 0, and its relation to the burden sum | Open: no formal definition of W exists in the record | |

## Matter

| Claim | Status | Where |
|---|---|---|
| Symmetries respecting the 3 + 2 split are block diagonal | Lean | `commutes_projector_iff` |
| S(U(3) × U(2)) ≅ (SU(3) × SU(2) × U(1))/Z₆, charges (−2, 3) | Lean (determinant one is an input) | `phi_mem`, `phi_surjective`, `phi_kernel`, `det_compat_primitive` |
| Λ²F ⊕ F* anomaly-free for every traceless charge | Lean | `cubic_anomaly_free`, `linear_anomaly_free` |
| One-family charges from (−2, 3); inventory from anomaly equations | Lean | `split_charges`, `inventory_unique` |
| One Λ²F and one F* force dim F = 5 with blocks 3 + 2 | Lean (given two non-abelian blocks, one of size ≥ 3) | `dim_forced` |
| Λ²F ⊕ (N − 4)F* anomaly-free for every N | Lean | `general_family_anomaly_free` |
| Minimal chiral anomaly-free content in the Λ² / F* family is one Λ²F and one F* at N = 5 | Lean (cubic SU(N) anomaly only; matter restricted to Λ² and F*; chirality entered as N ≠ 4; minimality measured by dimension) | `minimal_family` |
| For SU(5), the minimal chiral anomaly-free content built from exterior powers ΛᵏF is Λ²F ⊕ F* or its conjugate (dimension 15) | Lean (anomaly coefficients (1, 1, −1, −1) proved; conjugation ΛᵏF* = Λ⁵⁻ᵏF cited; minimality by dimension) | `su5_lambda2`, `su5_lambda3`, `su5_lambda4`, `su5_minimal_chiral` |
| SU(3) and SU(4) admit no chiral anomaly-free exterior content | Lean for the anomaly coefficients; the self-conjugacy step is cited | `su3_lambda2`, `su4_lambda2`, `su4_lambda3` |
| SU(N), N ≥ 6, needs more than 15 dimensions of chiral anomaly-free exterior content | Open (not formalised) | |
| sin²θ = 3/8 from the single trace | Lean (the trace normalisation is premise P3) | `weak_angle_three_eighths` |
| Higgs charge 3 from neutral Yukawa couplings | Lean (the coupling pattern is premise C5) | `higgs_charge_forced` |
| Matter is built from exterior powers of F | Open: the subsets-of-roles reading (T-B) suggests it, but no derivation exists | |
| Determinant one (Lie-algebra level): every U(1) on F must be traceless | Lean, from U(1)³ anomaly freedom of Λ²F ⊕ F*; the overall phase has anomaly 75 | `u1_anomaly_free_iff`, `block_u1_direction`, `overall_phase_anomalous` |
| F carries two non-abelian blocks (the 3 + 2 breaking of SU(5)) | Open (premise P2): SU(5) itself is anomaly-free on Λ²F ⊕ F*, so anomalies do not select the split | |
| The scalar sits in the support block | Open (premise C5) | |

## Quantum layer, families, spacetime, running

| Claim | Status | Where |
|---|---|---|
| Among real, complex and quaternionic quantum theories, only the complex one has multiplicative parameter counts (classical probability, K(d) = d, is also multiplicative) | Lean (parameter form of local tomography; state-space dimensions cited) | `local_tomography_selects_complex` |
| Local tomography itself | Not derivable from the six: the registration setting has no composite systems or probabilities. Open as a principle (P4) | |
| Exchange sign c² = 1 | Lean | `exchange_sign` |
| Two Majorana modes with sign −1 give a fermion mode: a² = 0, (a†)² = 0, aa† + a†a = 1, and a† is the adjoint of a when the modes are self-adjoint | Lean | `car`, `car_adjoint_sq`, `adjoint_eq` |
| The physical sign is −1 (Fermi statistics) | Cited: spin-statistics theorem from the Wightman axioms, not formalised (P5) | |
| CP phases (N − 1)(N − 2)/2; least N with a phase is 3 | Lean (rephasing cited) | `km_count`, `minimal_cp_family` |
| Asymptotic freedom allows N ≤ 8 | Lean (β-coefficient cited) | `asymptotic_freedom` |
| Minimality selects three families | Open (P6): minimality is a principle, not derived | |
| Dimensionless gauge coupling needs D = 4 | Lean (dimension count cited) | `coupling_dimensionless` |
| Lorentzian signature; identification with spacetime | Open (P7) | |
| Standard Model content does not unify at one loop: B_SM = 115/218 ≈ 0.53, against the empirical B ≈ 0.72 (the minimal supersymmetric value is 5/7) | Lean for the arithmetic (β-coefficients and the empirical value cited) | `sm_running_refuted` |
| Native running or the extra content that restores B = 5/7 | Open (P8) | |
| P17 Step 8 (0 of 82) | Open (P9), tracked in the programme record | |
