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
| A burden law from the six conditions alone | Not derivable: equal truth values, different burden | `burden_not_function_of_conditions` |
| Rank law for merged pairs | Lean | `card_fibrePairs` |
| The coarse-graining whose kernel pair is transport | Not derivable: the six admit several | `coarse_graining_not_selected` |
| Υ unique in its admissible class | Not derivable: admissible norms rank burdens differently | `norm_not_unique` |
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
| Minimal chiral anomaly-free content in the Λ² / F* family is one Λ²F and one F* at N = 5 | Lean (given matter built from Λ² and F*, minimality, chirality) | `minimal_family` |
| sin²θ = 3/8 from the single trace | Lean (the trace normalisation is premise P3) | `weak_angle_three_eighths` |
| Higgs charge 3 from neutral Yukawa couplings | Lean (the coupling pattern is premise C5) | `higgs_charge_forced` |
| Matter is built from Λ²F and F* | Open (premise C2) | |
| F carries two non-abelian blocks; determinant one | Open (premises P2, C1) | |
| The scalar sits in the support block | Open (premise C5) | |

## Quantum layer, families, spacetime, running

| Claim | Status | Where |
|---|---|---|
| Only complex state spaces have multiplicative parameter counts | Lean (parameter form of local tomography; state-space dimensions cited) | `local_tomography_selects_complex` |
| Local tomography itself | Not derivable from the six: the registration setting has no composite systems or probabilities. Open as a principle (P4) | |
| Exchange sign c² = 1 | Lean | `exchange_sign` |
| Two Majorana modes with sign −1 give a fermion mode (CAR) | Lean | `car` |
| The physical sign is −1 (Fermi statistics) | Cited: spin-statistics theorem from the Wightman axioms, not formalised (P5) | |
| CP phases (N − 1)(N − 2)/2; least N with a phase is 3 | Lean (rephasing cited) | `km_count`, `minimal_cp_family` |
| Asymptotic freedom allows N ≤ 8 | Lean (β-coefficient cited) | `asymptotic_freedom` |
| Minimality selects three families | Open (P6): minimality is a principle, not derived | |
| Dimensionless gauge coupling needs D = 4 | Lean (dimension count cited) | `coupling_dimensionless` |
| Lorentzian signature; identification with spacetime | Open (P7) | |
| Standard Model content does not unify at one loop: B = 115/218 ≠ 5/7 | Lean (β-coefficients cited) | `sm_running_refuted` |
| Native running or the extra content that restores B = 5/7 | Open (P8) | |
| P17 Step 8 (0 of 82) | Open (P9), tracked in the programme record | |
