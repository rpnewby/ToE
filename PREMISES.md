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
| A role register (P1): the five roles as perfectly distinguishable pure states | Open. Lean has only the independence failure matrix (the countermodels give an identity matrix, a restatement of independence); it does not bear on P1. Still needed: a complex Hilbert space of physically fixed dimension, a map from roles to pure states, the Born inner product, and a proof that five is maximal. Tested and failed: condition-failure patterns as modes (O failing forces R). Of the four objections of the 10 Dec review, one is now discharged: S is set aside by a theorem, not a choice (it is the only condition not fixed by one replay, `S_not_single_replay`), so the five roles are exactly the single-replay conditions | `failure_pattern` |
| Burden from the six truth values alone, across arbitrary registrations | Lean (no-go): two registrations with the same truth value of every condition carry 1 and 3 merged pairs. Both fail R. Inside the models of P the eventual registration is injective, so this merged-pair burden is zero there; a burden law for admissible registrations needs burden defined on a coarse-graining, which is open | `burden_not_function_of_conditions` |
| Rank law: ordered pairs (x, y) with q x = q y number \|V\|·\|ker q\| (ordered, diagonal included; unordered distinct pairs are (\|V\|·\|ker q\| − \|V\|)/2) | Lean | `card_fibrePairs` |
| The construction → transport bridge | Lean, definitional: with transport as the kernel pair of a coarse-graining and source burden as its merged pairs, both are non-injectivity of the coarse-graining. This does not show the book's two gaps are one; which coarse-graining is physical, and whether these definitions are the book's, remain open | `transport_iff_burden` |
| Υ unique in its admissible class | Not derivable within linear forms under the stated conditions (non-negative, zero only on the zero triple): positive weightings rank burdens differently. Permutation symmetry with a normalisation would fix it among linear forms | `upsilon_admissible`, `norm_not_unique` |
| Balance, signed Σ(W) = 0, and its relation to the burden sum | Postulated: W by L12 (antisymmetric transfers), related to burden by L17 (continuity), giving conservation of total burden; see New laws | `balance`, `burden_conserved` |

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
| For SU(5), the minimal chiral anomaly-free content built from exterior powers ΛᵏF is Λ²F ⊕ F* or its conjugate (dimension 15) | Lean (anomaly coefficients (1, 1, −1, −1) and a Σy³ ≠ 0 witness proved; anomaly freedom entered as n₁ + n₂ = n₃ + n₄, using the cited fact that the d-symbol is fixed by Σy³ on the Cartan; conjugation ΛᵏF* = Λ⁵⁻ᵏF cited; minimality by dimension) | `su5_lambda2`, `su5_lambda3`, `su5_lambda4`, `su5_cubic_witness`, `su5_minimal_chiral` |
| SU(3) and SU(4) admit no chiral anomaly-free exterior content | Lean for the anomaly coefficients; the self-conjugacy step is cited | `su3_lambda2`, `su4_lambda2`, `su4_lambda3` |
| SU(N), N ≥ 6: chiral anomaly-free exterior content has dimension at least 16; with N = 5 (15) and N = 3, 4 as stated above (self-conjugacy cited), N = 5 gives the least such content over all N ≥ 3 | Lean, given A(Λ¹) = 1 (normalisation), A(Λ²) = N − 4 (from `lam2_identity` via the cited Cartan reduction) and their conjugates (cited); no other coefficient is used. Scope: cubic anomaly only; exterior powers only (no Sym², adjoint or other representations); singlets Λ⁰, Λᴺ excluded; minimality by dimension | `exterior_bound` |
| sin²θ = 3/8 from the single trace | Lean for the arithmetic; the trace normalisation (premise P3) from the postulated law L14 below; the coupling-to-angle relation sin²θ = c²/(1 + c²) cited | `weak_angle_three_eighths`, `trace_ratio`, `weak_angle_L14` |
| Higgs charge 3 from neutral Yukawa couplings | Lean (the coupling pattern is premise C5) | `higgs_charge_forced` |
| Matter content from the carrier | Lean: if matter states are the occupation states of the five carrier modes and matter keeps exactly one parity sector once (the chirality and irreducibility premises), that sector is Λ⁰ ⊕ Λ²F ⊕ Λ⁴F (1 + 10 + 5; Λ⁴F ≅ F*), anomaly-free. This removes dimension-minimisation, not chirality. Fock space = exterior algebra cited. Open: that matter states are occupation states of the carrier modes | `even_sector`, `odd_sector`, `even_sector_anomaly_free` |
| Determinant one (Lie-algebra level): every U(1) on F must be traceless | Lean, from U(1)³ anomaly freedom of exactly Λ²F ⊕ F* (rational charges; reduction to diagonal charges cited; no det twist). The overall phase also has mixed U(1)·SU(5)² anomaly 5/2 (Dynkin indices cited), which added singlets cannot cancel. Group-level determinant one in the S(U(3) × U(2)) row remains an input | `u1_anomaly_free_iff`, `block_u1_direction`, `overall_phase_anomalous`, `overall_phase_mixed_anomalous` |
| Determinant one for diagonal phase groups: diag(e^{iθy₀}, …, e^{iθy₄}) has determinant 1 whenever Σy = 0 | Lean. Extending to every connected gauge group needs det exp = exp tr, which Mathlib does not yet provide | `det_diag_phase` |
| Determinant one at group level | Lean: det exp(cA) = exp(c tr A) for Hermitian A (`det_exp_smul_hermitian`), so a one-parameter unitary group with traceless generator has determinant one (`det_exp_traceless`); the anomaly result holds over ℝ (`u1_anomaly_free_iff_real`). Premises: unitary gauge action on F; anomaly freedom for each generator. Cited: the eigenbasis transfer of charges to Λ²F ⊕ F*, and that det is trivial on the identity component when its derivative tr vanishes | `det_exp_smul_hermitian`, `det_exp_traceless`, `u1_anomaly_free_iff_real` |
| F carries two non-abelian blocks (the 3 + 2 breaking of SU(5)) | Lean (no-go): the 4 + 1 split is anomaly-free too; anomaly freedom is inherited by every subgroup, so anomalies cannot select a breaking | `four_one_anomaly_free` |
| The 3 + 2 + 1 typing of the six conditions | Not derived (Lean shows the dependence): with an arena of marks in use, the typing is support {O, A}, dynamical {R, C, F}; with the symmetric arena (marks and possibilities in use) it is support {O, A, F}, dynamical {R, C}. S is the only cross-replay condition under both. The 3 + 2 split remains an owner-ruled premise (P2) | `S_not_snapshot`, `A_arena`, `R_not_arena`, `C_not_arena`, `F_not_arena`, `F_arena_symmetric`, `R_not_arena_symmetric`, `C_not_arena_symmetric` |
| The scalar sits in the support block | Open (premise C5) | |

## Quantum layer, families, spacetime, running

| Claim | Status | Where |
|---|---|---|
| Among real, complex and quaternionic quantum theories, only the complex one has multiplicative parameter counts (classical probability, K(d) = d, is also multiplicative) | Lean (parameter form of local tomography; state-space dimensions cited) | `local_tomography_selects_complex` |
| Local tomography itself | Lean: retained finite counts compose (`Q_prod`), with product ledger length the product of lengths (`ledger_length_mul`). That holds in real, complex and quaternionic theory alike, so it does not select complex; local tomography (multiplicative parameter counts) remains an open principle (P4) | `Q_prod`, `ledger_length_mul` |
| Exchange sign c² = 1 | Lean | `exchange_sign` |
| Two Majorana involutions with sign −1 give one CAR mode: a² = 0, (a†)² = 0, aa† + a†a = 1; a† is the adjoint when the involutions are self-adjoint | Lean | `car`, `car_adjoint_sq`, `adjoint_eq` |
| Two modes from four mutually anticommuting involutions anticommute: {a₁, a₂} = 0, {a₁, a₂†} = 0 (the inter-mode content of Fermi statistics) | Lean | `two_modes_anticommute` |
| The physical cross-mode sign is −1 | Cited: spin-statistics theorem from the Wightman axioms, not formalised (P5) | |
| CP phases (N − 1)(N − 2)/2; least N with a phase is 3 | Lean (rephasing cited) | `km_count`, `minimal_cp_family` |
| Asymptotic freedom allows N ≤ 8 | Lean (β-coefficient cited) | `asymptotic_freedom` |
| Minimality selects three families | Open (P6): minimality is a principle, not derived | |
| Dimensionless gauge coupling needs D = 4 | Lean (dimension count cited) | `coupling_dimensionless` |
| Lorentzian signature; identification with spacetime | Open (P7) | |
| Standard Model content does not unify at one loop: B_SM = 115/218 ≈ 0.53, against the empirical B ≈ 0.72 (the minimal supersymmetric value is 5/7) | Lean for the arithmetic (β-coefficients and the empirical value cited) | `sm_running_refuted` |
| Native running or the extra content that restores B = 5/7 | Open (P8) | |
| P17 Step 8 (0 of 82) | Open (P9), tracked in the programme record | |

## New laws

The open premises above do not follow from A0, so each needs a new law. A new law is a postulate, not a theorem. `src/NewLaws.lean` states the laws as predicates on one record (`World`: block charges, scalar charge, family count, burden weights, exchange sign) with the carrier modes indexed by the five snapshot roles, and proves: the consequences (`laws_imply`); that one record, the Standard-Model values, satisfies `Laws` (`laws_consistent`), which contains L0, L4's charges, L6, L8, L9 and L2's sign, while L1 and L4's typing enter by definition (modes indexed O, R, A, C, F with charges (b, a, b, a, a)), L3 as the summation domain of the anomaly, and L5 and L7 as free-standing results; that a nontrivial Clifford algebra carries ten anticommuting Majoranas paired into five CAR modes (`clifford_nontrivial`, `five_car_modes`), with the sign built into the algebra; and, where shown, novelty. Physical truth is not proved. Charges are in units of 1/6 of hypercharge.

Two consequences have real content: anomaly freedom of the even sector forces 3a + 2b = 0 (`even_anomaly_forces_direction`), and the three Yukawa couplings are neutral exactly when the scalar carries the support-block charge and 3a + 2b = 0 (`yukawa_iff`). Others (L1, L6, L7, L9) are bookkeeping once the law is assumed.

| Law | Statement | Consequence (Lean) | Novelty | Falsified by |
|---|---|---|---|---|
| L0 gauge consistency | Matter free of the U(1)³ anomaly (cited from quantum field theory; mixed and gravitational anomalies not checked here) | With L3, 3a + 2b = 0 (`even_anomaly_forces_direction`) | Not expressible in A0 | An anomalous light spectrum |
| L1 register | One carrier mode per snapshot role (O, R, A, C, F) | dim F = 5 (`L1_dimension`) | `carrier_size_not_forced` (size of Ω; the mode identification is L1 itself) | A family not fitting five modes |
| L2 statistics | Each mode from two Majorana involutions; distinct involutions anticommute | CAR modes (`car`, `two_modes_anticommute`); realised (`majorana_anti`) | Not expressible in A0 | A commuting matter mode |
| L3 chirality | Chiral matter is the even occupation sector, once (vector-like matter not governed; amended with L15) | One family 1 + 10 + 5̄; anomaly freedom forces 3a + 2b = 0 (`even_anomaly_forces_direction`) | Not expressible in A0 | A light chiral state outside the even sector |
| L4 typing | Support roles fixed by the marks-in-use arena (O, A); U(1) block-scalar on the typing (Schur, cited), primitive charges | Blocks 3 + 2 (`typing_by_marks_arena`); ±(−2, 3) (`laws_imply`) | The symmetric arena gives 1 + 3 + 2 (`F_arena_symmetric`) | An unbroken generator mixing the blocks |
| L5 tomography | Composite states fixed by local statistics | Complex amplitudes among ℝ, ℂ, ℍ (`local_tomography_selects_complex`) | Not expressible in A0 | An irreducibly global parameter |
| L6 minimality | Least family count with a quark-sector KM phase | Three families (`laws_imply`) | Not expressible in A0 | A fourth sequential family |
| L7 couplings | Gauge couplings dimensionless, [g] = (4 − D)/2 (cited) | D = 4 (`coupling_dimensionless`) | Not expressible in A0 | Power-law running of a gauge coupling |
| L8 Yukawa | Chiral charged-fermion masses from renormalisable Q ū h, Q d̄ h̄, L ē h̄ of one scalar (vector-like fermions have bare masses; amended with L15), formalised as U(1) neutrality only | Family charges from the modes (`family_charges`); scalar charge = support-block charge, and 3a + 2b = 0 (`yukawa_iff`) | Not expressible in A0 | Chiral charged-fermion masses not tracking one doublet's couplings |
| L9 burden symmetry | Υ linear, symmetric in (ΔM, ΔX, ΔE), unit-normalised | Υ = ΔM + ΔX + ΔE (`laws_imply`) | `norm_not_unique` | A burden law weighting components unequally |
| L10 arrow | Timelike directions exist and admit a time orientation (continuous past/future choice swapping v and −v) | p = 0: no timelike vectors (`no_timelike_p0`); p ≥ 2: no orientation (`no_orientation`); p = 1: orientation exists (`orientation_p1`); with L7, signature (1, 3) (`signature_one_three`, Sylvester cited). Pointwise only: global orientability not settled; the link to A0's replay order is not formalised | A0 has formal order but no geometry | A second time direction or a non-time-orientable region |
| L11 unification | The gauge couplings meet at one scale | SM content fails (B = 115/218, `sm_running_refuted`), so new light content exists; minimal supersymmetric content gives 5/7 (`mssm_B_value`, arithmetic). Uses the 3/5 normalisation (P3). No canon-consistent witness: Canon P1279 records native supersymmetric pairing as absent. P8 stays open | Not expressible in A0 | Weakly: couplings that fail to meet once all light content is known |
| L12 balance | Stipulated definition: transfers are antisymmetric, W(x → y) = −W(y → x) | Σ(W) = 0 identically (trivial), with non-zero individual transfers possible (`balance`, `balance_local_nonzero`). W is linked to nothing else; the relation to the burden sum stays open | W is not defined in A0 | Physical transfers that are not antisymmetric |
| L13 readout coarse-graining | Registrations are identified exactly when the readout cannot tell them apart | Transport is observational equivalence by definition; for a linear readout the count is the existing rank law (`readout_pairs` reuses `card_fibrePairs`). What the readout is stays open | Not expressible in A0 (A0 has no readout) | Transport between registrations the readout distinguishes |
| L14 one coupling metric | The gauge kinetic terms use one bilinear form on the unified algebra, invariant under conjugation by the unified group SU(5) (`src/TraceNormalisation.lean`) | Signed permutation matrices are orthogonal with determinant 1 (`signed_perm_in_SO5`; SO(5) ⊂ SU(5) cited), so the form is permutation invariant and on traceless diagonal generators equals κ Σ xᵢyᵢ (`perm_invariant_cartan`): the equal-trace normalisation; the trace form satisfies the hypothesis with κ = 1 (`trB_invariant`, `trB_cartan`). With the Higgs charge h = b from L8, T₃ + μ m annihilates the Higgs vacuum component exactly when μ = 1/(2b), fixing Y = m/(2b) (`hypercharge_from_higgs`, `hyper_annihilates_higgs`). For every world satisfying the laws Σ T₃² / Σ Y² = 3/5 (`trace_ratio`), the same on the 16 (`even_ratio_eq`), and c²/(1 + c²) = 3/8 (`weak_angle_L14`). Consistent: the trace form and `smWorld` (`law14_consistent`). Cited: Q = T₃ + Y as the definition of θ, sin²θ = c²/(1 + c²) from one kinetic metric, the T₃ placement on the support modes. Shown on rational Cartan elements; the same argument applies over ℝ (not formalised) | The split group S(U3 × U2) leaves the normalisation wholly free (independent constants per factor): the block-Weyl-invariant form with weight 2 on the support modes, the Cartan restriction of the Ad-invariant 2 tr₂ + tr₃ (cited), gives 3/7 (`split_form_invariant`, `split_form_angle`); anomaly freedom is homogeneous in the scale (`anomaly_scale`) | sin²θ ≠ 3/8 where the couplings unify. Testing it needs the running, which depends on P8, so it is as testable as L11; if the couplings never meet, L14 is untested rather than refuted; 3/8 is shared by SO(10) and E6, so a confirmation would not single out SU(5) |
| L15 running content | Below unification the light content is the Standard Model plus vector-like family pieces (of 5 and 10, as complex scalars or vector-like Dirac fermions) for which the couplings meet above a proton-decay cut (`src/NewLaws3.lean`) | Certified non-identifiable at one loop: with new states at M_Z, B in [0.70, 0.74] and the chosen cut b₁ − b₂ ≤ 57/10 (≈ 1.1 × 10¹⁶ GeV), the unique fewest-pieces set is a second Higgs doublet with vector-like D(3, 1, −1/3) and Q(3, 2, 1/6), B = 5/7 (`unique_minimal_content`, `target_b`, `target_B`); at 58/10 a second set passes (`two_at_looser_cut`); with new states at 1.5 TeV, the lowest the LHC allows for vector-like quarks (cited), the unique set is two colour-triplet scalars D with a vector-like Q (`unique_at_TeV`), and the M_Z witness fails (`not_identified`). Cuts are chosen; inputs and coefficients cited; "fewest" counts catalogue pieces. Not supersymmetric, so no conflict with Canon P1279 (the only canon check made); L3 and L8 amended to chiral matter | Not expressible in A0; L11 alone does not fix the content | No vector-like family content unifying above the proton bound once two-loop and threshold effects are included |
| L16 readout | The readout is the construction's coarse-graining q = g ∘ κ (a definition) | Generic facts true of every readout, not consequences of L16: invariant observables factor through it uniquely on its range (`readout_universal`), and it is determined by its identifications up to relabelling (`readout_determined_by_identifications`). With q = g ∘ κ, L13's identifications are nontrivial exactly when the eventual registration loses information (`readout_burden`, the definitional `transport_iff_burden` restated) | A0 has no readout | An observable that distinguishes registrations q identifies |
| L17 burden transfer | Burden changes only by transfer: Υ₁(x) − Υ₀(x) = Σ_y W(y → x) | With L12, total burden is conserved (`burden_conserved`); under continuity, conservation holds exactly when the total transfer vanishes (`conservation_iff`) and does not force antisymmetry, even with zero self-transfers (`conservation_without_antisymmetry`) | A0 defines no transfer | A process in which total burden changes |
| L18 global time orientation | Spacetime carries a continuous timelike vector field T | Two timelike vectors are never η-orthogonal (`timelike_not_orthogonal`); so v ↦ [η(v, T x) < 0] is a continuous orientation over the whole parameter space, reversing under v ↦ −v (`global_orientation`); T = e₀ gives L10's pointwise orientation (`global_recovers_pointwise`). Proved over a trivialised bundle X × ℝ^{1,3} with constant η, which is already time-orientable, so all global content sits in the cited equivalence (time-orientable ⇔ continuous timelike field; O'Neill ch. 5, Hawking and Ellis §6.1) | L10 is pointwise and does not give a global orientation | A region in which the time direction reverses around a loop (testable only through the cited equivalence) |

Premise to law, with what remains open:
- P1 carrier: L1 (register), L2 (statistics), L5 (complex amplitudes). Open: the physical identification of modes with roles is L1 itself.
- P2 split: L4. Open: the choice of arena is the law.
- P3 trace normalisation: L14, derived from the invariance of one coupling metric under SU(5). Open: L14 rests on the unified group being SU(5) rather than the split group, which is the content of the law; its test waits on P8.
- P4 local tomography: L5.
- P5 statistics: L2 (with the spin-statistics theorem cited).
- P6 family count: L6.
- P7 spacetime: L7 (dimension), L10 (signature, pointwise), L18 (global time orientation, through the cited equivalence). Open: the identification of this geometry with physical spacetime is the content of L7, L10 and L18 together, not a derived result.
- P8 running: L11 with L15. Closed as CERTIFIED_NON_IDENTIFIABLE: one-loop running, the measured couplings and a proton cut do not identify the content; the fewest-pieces witness is a second doublet with vector-like D and Q at M_Z thresholds, but two colour-triplet scalars with a vector-like Q at 1.5 TeV, where the first fails its own cut (M_U ≈ 9 × 10¹⁵ GeV). Next object: new typed authority, a two-loop threshold analysis with the proton limit converted to a scale, or a discovery.
- P9 P17 Step 8: a numerical programme obligation, not a law; tracked in the programme record.
- Balance: L12 (stipulated), related to burden by L17: balance makes total burden conserved. Open: that physical burden obeys the continuity equation is the content of L17.
- Coarse-graining: L13 with L16: the readout is defined to be the coarse-graining q = g ∘ κ; any readout is determined by its identifications up to relabelling (generic). Open: L16 is a definition and inherits the definitional status of `transport_iff_burden`.
- C2 matter content and chirality: L3. C5 scalar placement: L8.

## Chain binding

This register is bound to the same chain as the programme's Reality Engine and overnight runs:

- EKOS ToE authority `PG-AUTH-TOE-3a7c209120a3202e-e3af3163` (11 Dec 2026 20:04; previously `PG-AUTH-TOE-c70acf61cda49203-272aa0bd`), GM authority `PG-AUTH-GM-b23f761a5b265584-e3af3163`;
- programme head `toe:gra-drive:reality-model:ruling-to-proof:20261212-v1` (12 Dec 2026; carries the 21 reconciliation-register obligations approved 11 Dec and the 15 ruling-to-proof obligations of 12 Dec; previously `rec-source-binding:20261212-v1`);
- tightened route `TIGHTENED-ROUTE-20261208-v1`;
- reconciliation record: EKOS checkpoint `toe-reconciliation-20261212-v1`.

Every proof added here should name the programme obligation or open premise it bears on. On the current register the results bear on A0 and Δ₀, and on open premises P1 (sharpened by `dim_forced` and `carrier_size_not_forced`), P2, P3, P4, P6 and P8. They close none of the programme's unclosed obligations. On 12 Dec 2026 the programme carries 35 (28 open, 7 blocked on the owner), of which 21 are reconciliation-register items (REC_C01 to REC_H05); the full list, with states, is the programme head named above.

The results added after the binding (FockMatter, Bridges, RoleTyping) bear on P1 and C2 (matter content from fermionic modes, given chirality), P2 (role typing depends on the arena; anomalies cannot select a breaking), P4 (composition does not select complex amplitudes) and the transport bridge (definitional only). They close none of the programme's unclosed obligations.

## The generator texts and the formal conditions

The six generators are described in three places: the EKOS ToE records, the GM meanings (owner note, 20 Oct 2026) and the formal conditions used here. Their letters disagree: GM calls continuation F₀ and fixed-point selection S₀, while the formal file calls persistence S and completion F. `src/GeneratorCorrespondence.lean` states each text as its own predicate, without the formal letters, and proves which condition it is.

- "Ordered lawful continuation" (GM F₀; ToE S₀ "fixation") is persistence at every replay (`continuation_iff_persistence`).
- "Terminal realised form" and "unique fixed-point selection" (ToE F₀; GM S₀; ToE S₀ "retains one survivor") are completion. With persistence and single-valuedness, completion at a replay gives a total registration that is a fixed point from then on (`terminal_form_of_completion`). A total fixed point is completion (`completion_of_terminal_form`). The fixed point is unique (`terminal_form_unique`).
- "Replay and recoverability" (ToE R₀) is separation: possibilities can be decoded from their marks exactly when registration separates (`recoverable_iff_separation`).
- "Containment and composability" (ToE C₀) is single-valuedness: single-valued registrations compose (`single_valued_compose`), and without it composition can fail (`compose_needs_single_valued`).
- "Directed difference and nontrivial admissible action" (ToE A₀) is O, not A: an asymmetric relation on the possibilities exists exactly when there are two of them (`directed_difference_iff_O`), and so does a nontrivial permutation (`nontrivial_action_iff_O`). `src/GeneratorSupport.lean`.
- "A continuing substrate or persistence domain" (ToE Ω₀) is strictly weaker than O: O gives an inhabited domain (`substrate_of_O`), and the formal setting keeps one domain across every replay, but one possibility is a substrate without O (`substrate_not_imp_O`).
- "Admissibility grain" (GM A₀) is A (`grain_iff_A`, definitional).

So under the ToE texts O is carried by A₀, Ω₀ adds only an inhabited continuing domain that the formal setting builds in, and finiteness A has no ToE generator text: it comes only from the GM text of A₀. Under the GM texts, A₀ is A. No theorem changes; only the generator name each predicate carries.

So both letterings name the same six predicates. Every theorem is about the predicates, so none changes. Only the names in `role_split` move: under the GM letters the cross-replay condition is F₀ and completion is S₀.

Not matched: the ToE Ω₀ text ("a continuing substrate") gives a non-empty continuing domain, not two possibilities. The two possibilities come from the requirement that something differs from nothing. The ToE A₀ text ("directed difference") is a theorem about persistence (`arrow_unique`), not the finite grain. The GM texts for Ω₀ (support possibility) and A₀ (admissibility grain) match O and A.

## Native roots of the laws

The laws above are postulates. The programme's aim is to derive each from the six conditions. `src/NativeLaws.lean` derives the native root of two of them, from A0 alone.

| Law | Native root, proved from A0 | Where | What stays stated |
|---|---|---|---|
| L10, L18 arrow | Persistence S is one-directional: the record only grows; persistence both ways freezes it; wherever the record gains a mark, the reversed replay order violates S, so exactly one direction of the replay order carries S. The six conditions from birth admit a record that gains, so the arrow is not vacuous. This is the link from A0's replay order to a time direction | `record_monotone`, `two_way_frozen`, `growth_breaks_reversal`, `arrow_unique`, `dawn_birth`, `dawn_arrow` | Geometry, signature (1, 3) and the spacetime orientation |
| The amendment (R, A, C, S from some replay on) | Under persistence from birth the record only grows, so separation, single-valuedness and finiteness can only be kept, never acquired: if they hold from some replay on, they held from birth. Completion F is the one condition that can arrive later | `R_hereditary`, `C_hereditary`, `A_hereditary`, `persistence_protects`, `F_not_hereditary` | Nothing: this is a theorem about A0 |
| L2 statistics (exclusion half) | At a replay, R holds exactly when no mark is carried twice; C exactly when no possibility carries two marks; with C and F the occupied marks number exactly the possibilities. Under R, C and F every mark is a two-state mode, empty or occupied once | `R_iff_exclusion`, `C_iff_single`, `total_occupancy`, `exclusion` | The exchange sign (fermionic −1 rather than hard-core +1) |

## Closure (replaces the 7 December ruling on C₀)

The role typing used C₀ as "the closure event" by owner ruling. `src/Closure.lean` proves it from A0. With persistence S and single-valuedness C at every replay, once the record is complete (F at some replay N) it never changes again (`complete_absorbing`). Both conditions are needed: without C a complete record keeps gaining marks (`absorbing_needs_C`), and without S it keeps moving (`absorbing_needs_S`). The closure event is the onset of F, the one condition that can arrive late (`F_not_hereditary`), and C is what makes it absorbing. For the P17 law this settles the no-change reading (REC_C07): after closure there is no further move, so K₀ is absorbing. Bears on: RTP_C0_CLOSURE and REC_C07. That the dynamical block is exactly R, F, C is derived below (The role split).

## The role split (replaces the 7 December typing by ruling)

The 3 + 2 + 1 typing (R, F, C dynamical; O, A support; S selector) was recorded as a definition by ruling. `src/RoleSplit.lean` derives it from two properties defined without reference to the split: whether a condition's truth at a replay is fixed by the registration at that replay alone (single-replay), and whether it is fixed by the marks in use alone (image-determined). S is the only condition that is not single-replay (`S_not_single_replay`). O and A are image-determined (`image_determined_O`, `image_determined_A`). R, C and F are single-replay but not image-determined: each witness keeps the possibilities and the marks in use fixed and changes only the pairing (`R_not_image_determined`, `C_not_image_determined`, `F_not_image_determined`). Together R, C and F say exactly that the registration is the graph of an injective map κ (`structure_iff_embedding`). The partition is `role_split`. What stays a reading: that "dynamical" means the conditions that fix the pairing (κ itself), "support" the conditions fixed by the marks in use, and "selector" the condition that relates replays. The blind typing of 7 December (2 + 2 + 2) used no such criterion. Bears on: RTP_ROLE_SPLIT and open premise P2 (the five single-replay conditions split 3 + 2). Not shown: that the three structure conditions and two support conditions become the colour and weak blocks of the carrier (P1, RTP_ROLE_REGISTER).

## Δ₀ to κ (first upper-chain link)

`src/KappaFormation.lean` proves the owner definition of the first link ("Δ₀ adds small changes to itself until it registers as κ, a distinct countable entity; the same κ may come from different Δ₀s") on the registration relation. With R, C and S at every replay and completion at replay N, the registration is one fixed injective map κ from N on (`kappa_formation`); with A and O it takes values in a finite list and at least two of them (`kappa_countable`); two histories that differ before completion can settle to the same κ (`same_kappa_different_origins`). Stays a reading: Δ₀ as the pre-completion history, its small changes as the marks added per replay. Bears on: RTP_UPPER_LINKS (first link only; the burden family, Υ and τ as κ self-action stay open).

## κ to the burden family (second upper-chain link)

`src/BurdenFamily.lean` reads the owner definition ("the burden family is the expression of residual generator identities on κ") with the source meanings of the three obligations: Δ_M (multiplicity) is the set of possibilities carrying two marks, Δ_X (distinction preservation) the pairs of possibilities sharing a mark, Δ_E (external discrimination) the possibilities carrying none. These are the residual failures of C, R and F, the three conditions that define κ. Proved: all three are empty exactly when the registration is an injective κ (`burden_zero_iff_kappa`); under persistence Δ_E can only shrink and Δ_M, Δ_X can only grow (`resE_shrinks`, `resM_grows`, `resX_grows`); with persistence from birth Δ_M and Δ_X are empty at every replay, so the whole burden is Δ_E (`only_E_under_birth_persistence`); multiplicity burden needs a pre-persistence epoch, as the amendment allows (`mx_needs_late_persistence`); and two histories with the same κ can carry different burden (`same_kappa_different_burden`), answering the owner's question "κ-equivalent but not burden-equivalent?" in the affirmative. Stays a reading: the identification of the three source obligations with these three residuals. Bears on: RTP_UPPER_LINKS and RTP_GENERATOR_PROPORTIONS (different histories, different burden, same κ). Open: Υ and τ as κ self-action.

## τ as κ self-action

`src/TauSelfAction.lean` reads the owner definition "τ is κ self-action" as κ iterated on itself, which needs κ to map possibilities to possibilities (re-entry). On a finite set an injective self-map is a bijection (`tau_bijective`), some iterate is the identity (`tau_periodic`), and all iterates commute (`tau_abelian`): κ self-action generates a cyclic, hence abelian, group. So τ alone can realise only an abelian gauge factor; of the three factors it can match only U(1), which agrees with the recorded assignment τ → U(1)_Y and excludes τ → SU(3) and τ → SU(2). Stays open: that self-action is iteration of κ as a self-map, and the passage from the cyclic Z_n to the continuous U(1). Bears on: RTP_UPPER_LINKS (τ link).

Re-entry (the type gap). κ maps possibilities to marks (Ω → Λ), while `TauSelfAction` needs a self-map of Ω, so it presupposes a re-entry map from marks back to possibilities. `src/TauReentry.lean` makes re-entry an explicit hypothesis ρ : Λ → Ω: with ρ injective, ρ ∘ κ is an injective self-map and the τ results apply (`reentry_selfmap_injective`, `reentry_tau_abelian`). On finite sets an injective κ and an injective re-entry force both to be bijections (`reentry_forces_bijection`), and if κ leaves any mark unused no injective re-entry exists (`no_reentry_if_spare_marks`). So τ as κ self-action requires κ to use every mark: marks and possibilities are equinumerous at closure. Stays open: which ρ is physical, and the definitions of σ, ω and R_ω, which no source supplies.

## Υ, the realised norm

`src/Upsilon.lean` takes Υ as the unit-normalised count |Δ_M| + |Δ_X| + |Δ_E| of the burden residuals on a finite set of possibilities. With persistence from birth and C, R from some replay on, Υ equals |Δ_E| at every replay (`upsilon_eq_E`), never increases along a history (`upsilon_antitone`), and is zero exactly when the registration is an injective κ (`upsilon_zero_iff_kappa`): a null-separating Lyapunov function that reaches zero at closure. In that regime only Δ_E is ever nonzero, so L9's linear symmetric weights are not tested there: any null-separating increasing function of the counts has the same zero set and ordering. The weights matter only in a pre-persistence epoch, where they remain the stated law L9. Bears on: RTP_UPPER_LINKS (Υ link) and L9.

## Toward one ruler (conditional)

`src/SingleRuler.lean` supplies the step to the Single Ruler law (owner statement, 10 Dec) from the bridge clause on S, conditionally. A given family of nonzero couplings all persist exactly when every one is dimensionless (`single_ruler`), and a nonzero mass-squared parameter registered this way does not persist (`no_fundamental_mass`). If (1) every dimensionful parameter of the theory is registered as a coupling in this way and (2) the replay step is a dimensionful scale ℓ₀, then ℓ₀ is the only scale and no mass, the Higgs scale included (REC_G01), can enter as a fundamental parameter. Neither premise is proved, so RTP_SINGLE_RULER stays open; what remains is a scale model establishing (1) and (2).

## Coupling dimensions

`src/Dimension.lean` removes the citation [g] = (4 − D)/2 from L7: by power counting with a dimensionless action, the gauge coupling has dimension (4 − D)/2 (`gauge_coupling_dimension`), the Yukawa coupling (4 − D)/2 (`yukawa_dimension`) and the quartic 4 − D (`quartic_dimension`); all three are dimensionless exactly when D = 4 (`all_marginal_iff_four`). With the bridge clause on S (persistent couplings are marginal) this gives D = 4. The inputs are the definitions of dimensional analysis (derivatives carry dimension 1, the action is dimensionless). Stays open under P7: that D counts spacetime dimensions, and the signature.

## The bridge law

The laws that speak of anomalies, couplings, composite systems and content cannot be derived from A0, because A0 cannot express those terms. `src/Bridge.lean` replaces their separate postulates by one bridge law built on the six conditions:

> **Bridge law.** Physical observables register physical configurations, and every such registration satisfies the six conditions at every replay, where a replay is a step of resolution (scale). Among admissible realisations, the realised one carries least burden.

Five separate laws reduce to one stated bridge law. The bridge law is itself a law of the theory (a postulate, not derived from A0): it says where the six conditions apply, and adds the least-burden clause. Each of the five then follows from one condition, or from least burden, on one physical registration. The bridge is consistent (`bridge_consistent`) and not vacuous (`anomalous_breaks_coherence`).

| Law | Registration | Condition | Theorem | Cited input |
|---|---|---|---|---|
| L0 gauge consistency | gauge orbit ↦ effective action | C | `coherence_iff_anomaly_free` | Anomalous shift of the effective action, coefficient the cubic charge sum (Wess–Zumino) |
| L7 couplings (and L8's renormalisability) | coupling ↦ value in units of the scale | S | `persistence_iff_marginal` | [g] = (4 − D)/2, giving D = 4 |
| L5 tomography | composite state ↦ local statistics | R | `separation_iff_local_tomography` | None: local tomography read as injectivity of local statistics |
| L14 one coupling metric (and L11 at the unification replay) | unified interaction ↦ normalisation of each factor | C | `coherence_iff_one_metric` | sin²θ from the metric, as in L14 |
| L6 minimality (and L15's fewest pieces) | admissible content ↦ its count | least burden | `three_families`, `least_burden_unique` | KM phase count; CP violation as an empirical input (admissible content must carry a CP-violating phase); L15's certified scan |
| L0, L5, L7 and L14 together | | | `bridge_implies` | |
| L6, given CP violation: three families | | | `three_families` | |

The bridge is no stronger than the laws it gives: on every choice of registrations it holds exactly when L0, L5, L7 and L14 hold (`bridge_iff_laws`), so any statement that yields those laws yields the bridge (`bridge_weakest`). It is the least statement, in the order of implication, from which they follow, relative to the registration readings above; those readings are its content, and A0 alone has no vocabulary for them. Bears on: RTP_BRIDGE_LAW.

Still stated after the bridge: L1 to L4 (the carrier, the exchange sign, chirality, the typing), L9, L12, L13, L16, L17 (burden and readout definitions) and the geometry of L10 and L18. Their native roots, where proved, are in `NativeLaws.lean`.
