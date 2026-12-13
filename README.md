# ToE: machine-checked results behind *Finished Enough to Hold Together*

This repository holds the Lean 4 proofs that back the formal results in Rob Newby's book *Finished Enough to Hold Together: What it takes for a universe to exist* (Version 6, December 2026). Every file here can be rebuilt from source against a pinned toolchain and a pinned Mathlib, and every result prints the axioms it depends on.

## What is proved

| Result | Lean declaration | File | Axioms | Book |
|---|---|---|---|---|
| Rank law: pairs merged by a group homomorphism number \|V\|·\|ker q\| | `GM.UpperChain.card_fibrePairs` | `src/UpperChainRankLaw.lean` | propext, Classical.choice, Quot.sound | Genesis, §3 |
| Charge direction: 3a + 2b = 0 forces (a, b) = c(−2, 3); primitive solutions ±(−2, 3) | `det_compat`, `det_compat_primitive` | `src/CanonLinkage.lean` | propext, Quot.sound | Loop 4 |
| One-family anomaly identities for (1, −4, 2, −3, 6) | `family_anomaly_free` | `src/CanonLinkage.lean` | propext, Quot.sound | Loop 4 |
| Inventory: with Q = 1 the anomaly equations leave exactly two charge assignments | `inventory_unique` | `src/CanonLinkage.lean` | propext, Classical.choice, Quot.sound | Loop 4 |
| Index sums on the carrier and on one family | `index_ratios` | `src/CanonLinkage.lean` | propext, Quot.sound | Appendix |
| Traceless-embedding charges equal the anomaly-fixed inventory | `embedding_charges` | `src/EmbeddingEquivalence.lean` | none | Loop 4 |
| Exchange sign: involutions commuting up to a central c give c² = 1 | `exchange_sign` | `src/ExchangeSign.lean` | propext | Loop 3 |
| CP-phase threshold: (N−1)(N−2)/2 is 0, 0, 1 at N = 1, 2, 3 and ≥ 1 for N ≥ 3 | `cp_phase_threshold`, `cp_phase_pos` | `src/CPPhases.lean` | none; propext, Classical.choice, Quot.sound | Loop 4 |
| Cyclic threshold: a non-real cyclic phase needs n ≥ 3 | `nonreal_character_iff` | `src/CyclicPhase.lean` | propext, Quot.sound | Loop 4 |
| Split step: p ≥ 3, s ≥ 2 and the cubic anomaly condition force (p, s) = (3, 2) | `split_forced` | `src/SplitForcing.lean` | propext, Classical.choice, Quot.sound | Loop 4 |
| Independence of the six conditions: for each, a system where the other five hold from birth and that one fails at every replay | `independence_O`, `_R`, `_A`, `_C`, `_F`, `_S` | `src/SixConditions.lean` | at most propext, Classical.choice, Quot.sound | Genesis, §1 |
| P ⇔ Q, with every replay-indexed condition required from some replay on | `P_iff_Q` | `src/SixConditions.lean` | propext, Classical.choice, Quot.sound | Genesis, §2 |
| The from-birth reading is sufficient but not necessary | `PBirth_imp_Q`, `Q_not_imp_PBirth` | `src/SixConditions.lean` | propext, Classical.choice; propext, Quot.sound | Genesis, §1 |
| The amendment as the book first wrote it (F only at some replay) is not sufficient | `PAmended_not_imp_Q` | `src/SixConditions.lean` | propext, Quot.sound | Genesis, §1 |
| The six conditions fix no carrier size: every n ≥ 2 has a model | `carrier_size_not_forced` | `src/SixConditions.lean` | propext, Classical.choice, Quot.sound | Loop 3 |
| On ℂ³ ⊕ ℂ², matrices commuting with the 3 + 2 projector are exactly the block-diagonal ones | `commutes_projector_iff` | `src/SplitSymmetry.lean` | propext, Classical.choice, Quot.sound | Loop 4 |
| (A, B, z) ↦ (z̄²A, z³B) maps SU(3) × SU(2) × U(1) onto S(U(3) × U(2)) with kernel exactly the sixth roots of unity | `phi_mem`, `phi_surjective`, `phi_kernel` | `src/SplitSymmetry.lean` | propext, Classical.choice, Quot.sound | Loop 4 |
| Λ²F ⊕ F* is free of the U(1)³ and gravitational anomalies for every traceless charge | `cubic_anomaly_free`, `linear_anomaly_free` | `src/FamilyCharges.lean` | at most propext, Quot.sound | Loop 4 |
| With charges (−2, 3) the fifteen states of Λ²F ⊕ F* carry exactly the one-family inventory | `split_charges` | `src/FamilyCharges.lean` | propext | Loop 4 |
| Single unweighted trace over F gives sin²θ = 3/8 | `weak_angle_three_eighths` | `src/FamilyCharges.lean` | propext, Classical.choice, Quot.sound | Loop 4 |
| Neutral Yukawa couplings force the scalar charge 3 | `higgs_charge_forced` | `src/FamilyCharges.lean` | propext, Classical.choice, Quot.sound | Loop 4 |
| With exactly one Λ²F and one F*, two non-abelian blocks and one block of size ≥ 3, cubic anomaly freedom forces blocks {3, 2}; Λ²F ⊕ (N − 4)F* is anomaly-free for every N, so the single F* is what selects five | `dim_forced`, `general_family_anomaly_free` | `src/AnomalyForcesFive.lean` | propext, Classical.choice, Quot.sound | Loop 4 |
| Re-entry: an injective κ : Ω → Λ and an injective re-entry Λ → Ω force both to be bijections; with a spare mark no re-entry exists | `reentry_forces_bijection`, `no_reentry_if_spare_marks` | `src/TauReentry.lean` | propext, Classical.choice, Quot.sound | Genesis, τ |
| Replay fixed point: with persistence and finite Ω, Λ the registration state stops changing and each later replay maps it to itself | `replay_state_stabilises`, `replay_fixed_point` | `src/ReplayFixed.lean` | propext, Classical.choice, Quot.sound | R_ω, re-entry |
| Finiteness A from the small change Δ₀ and completion F; with S and C the completed state is the fixed point | `finite_of_small_change`, `completion_fixed_point` | `src/ReplayFixed.lean` | propext, Classical.choice, Quot.sound | A, R_ω |
| Spine join: at closure the counting κ are exactly the settled states of κ + σ (Birkhoff–von Neumann); κ self-action is a skew τ that vanishes there, so the completed registration is a zero of κ + τ + σ and a fixed point of ω | `exists_completed_zero`, `completed_unique_zero`, `tau_skew`, `completed_zero_full` | `src/SpineJoin.lean` | propext, Classical.choice, Quot.sound | κ, τ, σ, ω |
| Re-entry derived: unused marks are invisible; at completion κ is a bijection onto issued marks, so ρ = κ⁻¹ exists and is unique | `reentry_exists`, `reentry_unique`, `restrict_R` | `src/ReentryDerived.lean` | propext, Classical.choice, Quot.sound | Re-entry, R_ω |
| τ and U(1): κ self-action's group is the m-th roots of unity; U(1) itself is never realised on a finite set | `tau_embeds_in_circle`, `circle_not_in_tau` | `src/TauCircle.lean` | propext, Classical.choice, Quot.sound | τ, U(1)_Y |
| Carrier patterns: exactly 20 of 32 truth patterns of (O, R, A, C, F) occur; each fails alone | `realisable_iff`, `card_allowed`, `each_fails_alone` | `src/CarrierPatterns.lean` | propext, Classical.choice, Quot.sound | P1, L1 |
| ω exists: at closure the resolvent has exactly one image for 0 < λ < 1/2 (no Minty) | `resolvent_exists`, `spine_resolvent_exists` | `src/OmegaExists.lean` | propext, Classical.choice, Quot.sound | ω |
| L12 from τ: transfers through the skew τ are antisymmetric and sum to zero | `transfer_antisymm`, `transfer_balance` | `src/TransferBalance.lean` | propext, Classical.choice, Quot.sound | L12, L17 |
| L17 from τ: along ẋ = τx the burden x_q² changes only by antisymmetric transfers; total burden is conserved | `burden_transfer`, `total_burden_conserved` | `src/BurdenFlow.lean` | propext, Classical.choice, Quot.sound | L17, L12 |
| L9 from τ: a conserved weighted burden has equal weights on τ-coupled components, so Υ = ΔM + ΔX + ΔE | `weights_equal_of_coupled`, `three_component_weights` | `src/BurdenSymmetry.lean` | propext, Classical.choice, Quot.sound | L9 |
| L10 from the arrow: a record growing along every timelike direction, at a linear rate, orients the cone, so p = 1 | `arrow_orientation`, `arrow_signature` | `src/ArrowSignature.lean` | propext, Classical.choice, Quot.sound | L10, L18 |
| L2's sign from τ: pair amplitudes ⟪τ e_p, e_q⟫ are antisymmetric, vanish on one mode, and admit no bosonic pair; the exchange sign is −1 | `exchange_antisymm`, `no_bosonic_pair`, `exchange_sign_unique` | `src/PairExchange.lean` | propext, Classical.choice, Quot.sound | L2, P5 |
| L3 from the grading: bilinear dynamics preserves parity, so irreducible matter fills exactly one sector; which is called even is a labelling | `bilinear_commutes`, `one_sector`, `relabel_sector` | `src/ChiralSector.lean` | propext, Classical.choice, Quot.sound | L3 |
| The identifications from the replay: τ's matrix elements are first-order transition amplitudes; a burden additive over modes and conserved by every rotation is c·Σx² with equal weights | `replay_amplitude`, `burden_quadratic` | `src/ReplayIdentifications.lean` | see receipt | L2, L9, L17 |
| L3's first premise: the lift dΓ(τ) of any one-particle generator commutes with the Majorana parity, as does everything it generates | `commute_dGamma`, `one_sector_of_dGamma`, `majorana_parity_commutes_dGamma` | `src/BilinearLift.lean` | see receipt | L3 |
| Nonlinear forcing: ω unique for convex Φ with Lipschitz gradient when λ(2+β) < 1; zeros are minimisers; when a completed state is a zero | `spine_resolvent_unique`, `zero_iff_isMinOn`, `completed_zero_full_iff` | `src/NonlinearForcing.lean` | see receipt | upper chain |
| L4's arena: the symmetric arena freezes exactly F; deleting unused marks is invisible, deleting unregistered possibilities is visible to F; 3 + 2 under the frame premise | `visibility_asymmetry`, `typing_under_frame_premise` | `src/ArenaTyping.lean` | see receipt | L4 |
| The carrier count: least chiral anomaly-free matter over all SU(N) has dimension 15, attained only at N = 5; each premise is necessary | `carrier_forced_by_least_matter`, `least_chiral_exterior`, `five_three_ways` | `src/CarrierCount.lean` | see receipt | L1, step 14 |
| Burden additivity: mode-local records give additive burden; conservation by every elementary skew flow gives c‖x‖² + d; one realised τ is not enough | `derived_burden`, `tau_independent_quadratic`, `single_tau_insufficient` | `src/BurdenAdditivity.lean` | see receipt | I3, L9, L17 |
| L4's premise sharpened to attainment: the canonical realising frame is (Ω, marks in use), so the arena is `sameMarks` | `canonical_frame`, `no_least_poss_frame`, `typing_from_attainment` | `src/FramePremise.lean` | see receipt | L4 |
| Drop-one classification: without S no settling; without R no separation; without C no count; without F an unrecorded possibility; without A a coherent infinite structure; without O a point | `drop_S`, `drop_R`, `drop_C`, `drop_F`, `drop_A`, `drop_O` | `src/GeneratorDrops.lean` | see receipt | GEN1C |
| Least record burden with separation and F is an injective count (selects C and R); without F the minimum leaves one possibility unrecorded; A is presupposed | `least_is_kappa`, `burden_ge_pred`, `unrecorded_attains` | `src/RecordBurden.lean` | see receipt | bridge least burden |
| F is separation from NULL; least burden then selects C, R and F | `separates_withNull_iff`, `least_with_null` | `src/NullSeparation.lean` | see receipt | F, starting conditions |
| The continuum barrier: the six conditions on a registration force a finite domain (also in the history reading), so U(1) cannot be registered | `finite_of_RAF`, `finite_of_history`, `circle_unregistrable` | `src/ContinuumBarrier.lean` | see receipt | bridge, τ → U(1)_Y, L5, L10 |
| The bridge's scale reading registers U(1): dyadic arcs satisfy O, A, C, F at every replay, refine across replays and separate in the limit; R and literal S fail at finite replays | `scale_refines`, `scale_history_separates`, `scale_not_R`, `scale_not_S` | `src/ScaleRegistration.lean` | see receipt | τ → U(1)_Y limit premise |
| Scale registration of ℝ, ℝ⁴, ℂ and the pure states of ℂⁿ: A, C, F at every scale, separation by history; R and literal S fail on any continuum | `dyadic`, `pi`, `comap`, `spacetime`, `states`, `toSystem_not_R` | `src/ScaleSpaces.lean` | see receipt | L5, L10, L18 |
| τ generates evolution: the resolvent replay step loses burden only at order λ², so n steps of size 1/n conserve it in the scale limit | `resolvent_burden`, `replay_loss_le`, `scale_limit_conserves` | `src/ReplayEvolution.lean` | see receipt | L17, τ identifications |
| R_ω: the future quotient is the coarsest step-compatible refinement of the readout; every first-run recipient is ℕ or finite eventually periodic; ℕ under the scale-form bridge, periodic at any closed single scale | `futureEquiv_iff_exists_congr`, `classify`, `recipient_classification`, `first_run_scale_free` | `src/FutureQuotient.lean` | see receipt | step 12b |
| NULL and O: the ¬O models are the empty system and a registered point, not NULL; NULL is closed under conservative generation; O for the world with NULL is exactly existence, which the other five cannot supply | `classify_notO_five`, `null_closed_gen`, `condO_withNull_iff`, `O3_main`, `nonempty_not_derivable` | `src/NullAndO.lean` | see receipt | step 0, O1–O3 |
| The scale bridge's structural clauses from re-entry: depth-t future readouts give A, C, F per scale, S as refinement and R in the limit; counts are unit-independent; the scale form is the strongest consistent form | `Tower.reentry_bridge`, `ratio_relabel`, `relabel_of_same_kernels`, `not_R_at_scale` | `src/BridgeFromReentry.lean` | see receipt | bridge, B1–B3 |
| The carrier count without Standard Model input: 20 single-replay statuses are realised, so two-state modes keeping them apart number at least five, and five suffice | `realised_iff_ok`, `card_realised`, `lower_bound`, `nstar_eq_five` | `src/CarrierDistinctions.lean` | see receipt | L1, step 14 |
| One parity sector of Λ•(ℂ³ ⊕ ℂ²) is exactly one family with ν^c, anomaly-free; the other is its conjugate; bilinear dynamics keeps irreducible matter in one sector; Y is unique given 3 + 2 | `even_sector_is_one_family`, `anomaly_mixed`, `matter_one_sector_dGamma`, `Y_unique` | `src/ParitySector.lean` | see receipt | L3, L14 |
| Minimal future-sufficient representation: the future quotient is terminal and unique; observables are exactly its functions; burden invariance under equivalent histories does not give τ-independence (countermodel), with the exact weakest premise; minimal sectors are cycles | `recipient_terminal`, `futureFunction_iff_factors_recipient`, `tau_gap`, `class_burdens_conserved_iff`, `minimal_iff_cycle` | `src/FutureSufficient.lean` | see receipt | bridge, L3, L4, L17 |
| Time as accumulated distinctions: the distinction count never decreases, is bounded exactly at equilibrium (periodicity) and unbounded exactly for ℕ; gauge steps add no internal time; the arrow agrees with persistence; the registered point is stable | `D_mono`, `D_bounded_iff`, `itime_eq_succ_iff`, `distinction_arrow`, `point_stable` | `src/DistinctionTime.lean` | see receipt | arrow, step 0 |
| The 20 statuses: three implications forbid the other 12; joins compose R, A, C, F by ∧ but not O, so no composition-preserving encoding of all five exists (four for R, A, C, F); trivial permutation symmetry; no 3 + 2 selected, only 4 + 1 | `forbidden_iff`, `status_not_compositional`, `no_compositional_encoding`, `compositional_count_eq_four`, `perm_stabilizer`, `signed_stabilizer` | `src/StatusStructure.lean` | see receipt | L1, L4, step 14 |
| The carrier's automorphisms: burden gives U(5); SU(5) needs the top form too (the anomalous phase); the stabiliser of 3 + 2 is the centraliser of Y, S(U(3)×U(2)); a 3 + 2 degenerate generator is what breaks SU(5) to it | `preserves_burden_iff`, `special_iff_burden_and_top`, `stabiliser_special`, `centraliser_Y_special`, `degenerate_centraliser` | `src/CarrierSymmetry.lean` | see receipt | L8, L14 |
| L3's P² = 1 discharged by the normalised Majorana parity; the τ replay step is a bijection, so its finite invariant sets decompose into minimal sectors; the κ projection is not injective but fixes completed registrations | `parity_mul_self`, `one_sector_majorana`, `replay_bijective`, `replay_decomposition`, `proj_completed` | `src/ParityAndReversibility.lean` | see receipt | L3 |
| Every relabelling-invariant condition added to the six is redundant, inconsistent or a choice of sizes; other selections give coherent, disjoint model classes | `collapse`, `collapse_eventual`, `carrier5_type_iii`, `alt_C2_disjoint` | `src/GeneratorExtensions.lean` | see receipt | generator space |
| A burden conserved along the realised history is conserved by the span of its couplings, so coverage gives c‖x‖² + d; the spine's relabelling couplings never cover, with diagonal-weighted and mass countermodels | `history_quadratic`, `spine_not_covering`, `diag_burden_counter` | `src/TauHistory.lean` | see receipt | I3, L9, L17 |
| Y is the unique traceless charge conserved by all type-preserving dynamics, with a 3 + 2 spectrum set by the L4 typing's class sizes; the symmetry of admissible dynamics in SU(5) is S(U(3)×U(2)) | `conserved_traceless_iff`, `pattern_from_typing`, `centraliser_conserved_special`, `gauge_preserves_type` | `src/DegenerateGenerator.lean` | see receipt | L4, L8, L14 |
| With existence recorded, joins compose the status; five modes arise either with O as the lossless fifth mode or with existence as a compositional fifth mode whose vacuum is non-existence; mode by mode, existence and O form one capped count | `aug_compositional_count_eq_five`, `no_modewise_encoding`, `occ_compositional`, `occ_vacuum_iff` | `src/OInCarrier.lean` | see receipt | L1 |
| On the spine, an additive burden invariant under independent relabelling of possibilities and marks and conserved along one non-involutive coupling is α Σx² + β Σx + d, so α‖M‖² + const on K; the rest of the step supplies no mixing | `iso_burden_quadratic`, `iso_burden_on_K`, `step_operator`, `fin_two_counter` | `src/BurdenCoverage.lean` | see receipt | I3, L9, L17 |
| A skew-Hermitian generator preserves role type iff the type observable is conserved iff all its exponentials preserve type; every element of S(U(3)×U(2)) is the exponential of one traceless admissible generator | `heisenberg_iff`, `typeObs_conserved_iff_admissible`, `admissible_tfae`, `special_presType_iff_exp` | `src/TypeAdmissibility.lean` | see receipt | L4, L8, L14 |
| Gauge-invariant skew dynamics is type-preserving and conserves Y when the re-presentation group fixes exactly the support modes; with a common phase on the dynamical modes Y is the unique traceless conserved charge; independent signs break uniqueness | `admissible_of_equivariant`, `equivariant_phaseGroup_iff`, `phase_conserved_traceless_iff`, `X₀_not_Y` | `src/TypeConservation.lean` | see receipt | L4, L8, L14 |
| A carrier composing mode by mode under joins cannot record O, needs exactly five modes, and is the existence reading up to relabelling and polarity; with the vacuum as the empty registration it is unique; O is a split into two existing parts | `FockCarrier.not_injective`, `fock_count_eq_five`, `fock_unique_vacuum`, `O_iff_split` | `src/CarrierComposes.lean` | see receipt | L1 |
| M1 and M2 hold exactly when the re-presentation's generator is a function of role type; M1 alone conserves Y; relabelling symmetry plus diagonality gives M2, but natively F is not interchangeable with R and C | `M1_M2_iff_typeCharge`, `M1_conserves_hypercharge`, `M2_of_M1_relabelling`, `dynamical_roles_not_interchangeable` | `src/ReprAction.lean` | see receipt | L4, L8, L14 |
| A function of spine coordinates is a quantity of the record exactly when it is invariant under independent relabelling, the 𝒢 principle; so a record-level additive burden conserved along one coupling is α‖M‖² + d on K; τ needs the extra pairing of possibilities with marks | `recordLevel_iff`, `systemLevel_iff`, `status_burden_on_K`, `tau_paired_welldefined` | `src/BurdenIsStatus.lean` | see receipt | I3, L9, L17 |
| α > 0: burden never increases along replay and NULL costs nothing; on K the burden is α Σ M², least at J/n and greatest at the completed registrations, which the forcing selects; additivity over joins gives one profile for all sizes, covering n = 2 | `replay_nonincrease_iff`, `record_burden_on_K`, `least_at_completed_forces_nonpos`, `two_from_three` | `src/BurdenSign.lean` | see receipt | I3, L9, L17 |
| Independent modes under joining are exactly a Fock carrier, which records one coordinate per mode and cannot record O; without independence a five-mode code records O; number operators cannot decide which | `dichotomy`, `independent_forgets_O`, `fock_is_local`, `number_blind` | `src/FockJoin.lean` | see receipt | L1 |
| The typing collapses to one class exactly where O fails or nothing is registered, so SU(5) is the symmetry only of regimes with no distinctions; every regime with a world, at every scale, has a 3 + 2 typing; a coarse one-mark scale gives a second 3 + 2 typing with C support | `global_collapse_iff`, `world_no_collapse`, `scale_never_collapses`, `L14_verdict` | `src/TypingErasure.lean` | see receipt | L14, L4 |
| Torus invariance fixes the Yukawa scalar: every charged mass term needs one, it is a single complex 5, the mass pairs use exactly the Y = ±1/2 doublet, the colour-invariant directions are exactly the doublet, and Y does the 24's job without a field | `ten_ten_iff`, `up_mass_doublet`, `colour_fixed_iff`, `adjoint_vacuum_is_Y` | `src/YukawaScalar.lean` | see receipt | L8 |
| A history starting at the point and reaching a world has a development step, by monotone counting; the start is consistent with but not entailed by the six; the six force no lasting dynamics, since every model's registration is eventually constant | `development_step_of_P`, `null_development`, `start_not_entailed`, `P_eventually_static` | `src/Development.lean` | see receipt | development |
| Below a settled registration the τ replay moves forever with strictly decreasing burden, converging to the projection onto ker τσ, exactly when the registration has a cycle of length at least three; involutions, including every registration on two possibilities, are static | `lasting_motion`, `replay_tendsto_projection`, `spine_lasting_iff`, `burden_blind` | `src/LastingDynamics.lean` | see receipt | development, L17 |

The exact Lean statements, with what each one does and doesn't cover, are in [STATEMENTS.md](STATEMENTS.md).

### How to read the six-condition results

The setting is the programme's formal reading of 7 December 2026: a registration relation between possibilities and marks, indexed by replay. Q, the retained finite count, matches the six conditions clause by clause, so `P_iff_Q` is a characterisation of the conditions, not independent confirmation of them. Independence is proved for this formalisation of the role texts. Given separation, single-valuedness and completion at a replay, condition A amounts to the set of possibilities being finite. `src/SixConditions.lean` uses core Lean only.

The status of every premise the book rests on (proved, refuted, not derivable, cited or open) is in [PREMISES.md](PREMISES.md).

## Rebuild it yourself

You need [elan](https://github.com/leanprover/elan). Then:

```
git clone https://github.com/rpnewby/ToE
cd ToE
./scripts/check.sh
```

The script checks the source hashes, fetches the Mathlib cache, builds everything with Lean 4.34.1 against Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, prints every axiom report and compares it with the reports recorded when the results were first compiled. The GitHub Actions workflow runs the same script on every push.

## Provenance

- **Original build.** 8 December 2026, Lean 4.34.1, kernel binary SHA-256 `e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550`. The build receipts and axiom logs are in `evidence/receipts/`.
- **Source hashes.** `evidence/SOURCE-SHA256SUMS.txt` lists the files in `src/`. They are byte-identical to the archived originals listed in `evidence/ARCHIVE-SHA256SUMS.txt`.
- **Governing record.** At the original build: EKOS ToE authority, commit `PG-AUTH-TOE-96e8b4bd39b85fb9-f6e2f600`, receipt `AUTH-RECEIPT-TOE-f6e2f600`. Current: `PG-AUTH-TOE-3a7c209120a3202e-e3af3163` (11 Dec 2026), as bound in [PREMISES.md](PREMISES.md).
- **Original receipts note.** The first compiles ran on the author's machine with the pinned toolchain, outside the programme's proof worker. This repository's build script and CI exist to make that rebuild independent.

## Still to come

- A derivation of the five-role carrier. `carrier_size_not_forced` proves the six conditions alone cannot supply it; it needs a role register (the five non-selector roles as perfectly distinguishable pure states of one system) and complex amplitudes, both open premises.
- The scripts and hashes for the book's exact computations: the projector commutant and Z₆ kernel, the Higgs-table invariance, the B − L check, and the one-loop running ratio and scan.

## Challenge it

If a statement here proves less than the book says it does, or a build fails, open an issue. That is exactly what this repository is for.

## Licence

No licence has been chosen yet, so all rights are reserved for now.
