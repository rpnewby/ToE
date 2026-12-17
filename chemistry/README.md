# Physics-to-Chemistry: reference benchmark harness

This is a proposed ToE research workstream for our universe. GM supplies
candidate generative states and operators; GRA supplies correspondence and proof
obligations; the Reality Engine should eventually test predictions against
independent computational and empirical targets.

**No GM chemistry derivation is claimed.** The first runnable lane uses imported
nonrelativistic electronic quantum mechanics (fixed nuclei, Coulomb interaction,
electrons, spin sectors and a finite orbital basis). It is a reference lane only.
The native lane is deliberately blocked until the upstream operator and observable
maps are supplied with source/proof lineage and independent review.

## Run

From the repository root, on Python 3.12:

```sh
python -m pip install -r chemistry/requirements.txt
python -m unittest discover -s chemistry/tests -v
python chemistry/reference.py --output baseline.json
```

The JSON contains exact model inputs, versions, method, units, computed values,
status and assumptions. It is not experimental evidence. No reference energies
are supplied to the solver. The H2 distances are an exploratory scan grid,
not measured equilibrium geometry. FCI is exact only within the specified
finite basis. H and He nuclei are clamped; relativistic, finite nuclear mass,
basis extrapolation and radiative corrections are not included.

## Gate sequence

| ID | Target | Initial status / acceptance |
|---|---|---|
| C00 | Physics bridge | OPEN: derive admissible states, composition, exchange, charge, effective Hamiltonian, observable and unit map. Record every imported premise, including nuclear masses/charges and electromagnetic coupling. |
| C01 | H | REFERENCE_RUNNABLE: one-electron ionisation and energy, compare to analytic clamped-nucleus Coulomb limit; later compare spectrum and isotope shift to NIST ASD. |
| C02 | He | REFERENCE_RUNNABLE: neutral/ion energies and correlation; convergence and empirical ionisation remain open. |
| C03 | Z=1..18 | PASSED, conventional reproduction with a pre-registered empirical comparison (`C03-PREREGISTRATION.md`, `results/c03/`): UHF → UCCSD(T)/def2-TZVPP, spin sector by energy, no occupations or group labels as inputs. Against NIST ASD: mean IE deviation 0.121 eV (limit 0.15), largest 0.280 eV at O (limit 0.30), shell closures {He, Ne, Ar} computed and empirical; ground-state spin multiplicities all match. C00 held; not native. |
| C04 | H2 and He2 | FAILED, conventional reproduction with a pre-registered empirical comparison (`C04-PREREGISTRATION.md`, `results/c04/`): H2 at the basis-set limit passes D₀ (+7.3 cm⁻¹), the fundamental (+3.1 cm⁻¹) and r_e (−0.00007 Å); the He2 CCSD(T) potential (well 10.44 K) binds no ⁴He₂ level, so the bound-state and binding criteria fail. A diagnostic shows the nuclear solver finds the level once the potential is deepened by 8%. Not native; C00 held. |
| C05 | LiH/HF | FAILED, conventional reproduction with a pre-registered empirical comparison (`C05-PREREGISTRATION.md`, `results/c05/`): CCSD(T)/aug-cc-pVQZ, all electrons. Dipoles (v = 0) within 0.05 D for both and HF r_e within 0.005 Å pass; LiH r_e is 0.025 Å short (fail); the HF reference sign was not established from the named sources, so the polarity criterion is not passed (computed signs Li⁺H⁻ and H⁺F⁻; LiH agrees with measurement). Not native; C00 held. |
| C06 | H2O/CO2 | FAILED (`results/c06/`): 7 of 8 pre-registered criteria pass. H2O: all 10 starts agree, true minimum, r 0.95943 Å (+0.0014), angle 103.58° (−0.90°, within 1.0°). CO2: true minimum, r 1.16629 Å (+0.0043 against an unlabelled 1.162), linear; but 1 of 8 starts ended on a non-converging CCSD trial point, so the agreement criterion fails. Not native; C00 held. |
| C07 | NH3/CH4 | PASSED (`results/c07/`): all 10 pre-registered criteria. Every one of 8 shape-free starts per molecule reaches one true minimum; NH3 is C3v and pyramidal (N 0.392 Å above the H plane), CH4 tetrahedral within 0.004°; r 1.01184 Å (−0.0002, against an unlabelled 1.012) and 1.08770 Å (+0.0007); NH3 angle 105.95° (−0.72°); the planar NH3 point is the inversion saddle (one negative eigenvalue, 25.9 kJ/mol above). Not native; C00 held. |
| C08 | Water dimer | FAILED (`results/c08/`): 2 of 4 pre-registered criteria pass. True minimum (all 12 internal eigenvalues positive, R(O–O) 2.907 Å) and a strictly rising dissociation scan pass; basis control fails (CP and uncorrected MP2/CBS differ by 0.40 kJ/mol, limit 0.3) and D₀ 12.17 kJ/mol against the measured 13.22 fails by 0.05 beyond the 1.0 kJ/mol tolerance (D_e 20.97, harmonic ΔZPE 8.80). Registered (`C08-PREREGISTRATION.md` with Amendment 1, `c08.py`): MP2/aug-cc-pVTZ minima from 3 seeded random orientations with Hessians and harmonic ZPE; counterpoise-corrected MP2 (aVDZ–aVQZ) and CCSD(T)/aVTZ interaction energies, focal-point extrapolation, monomer deformation, D_e and D₀; a CCSD(T)/aVDZ dissociation scan; criteria: a true minimum, monotone dissociation to under 5% of the well depth, decreasing BSSE and CP/uncorrected agreement at the basis limit, D₀ within 1.0 kJ/mol. Not native; C00 held. |
| C09 | Benzene | PASSED (`results/c09/`): all 7 pre-registered criteria. Every Kekulé-alternated and puckered start reaches one planar D6h minimum (C–C 1.3936 Å, C–H 1.0815 Å, within 0.0022 and 0.0013 Å of Gauss and Stanton's r_e); the structural (HOMA 0.992 vs butadiene 0.240), electronic (six equal Mayer orders vs butadiene alternation 0.80) and energetic (homodesmotic +114.6 kJ/mol) definitions agree. Registered (`C09-PREREGISTRATION.md`, `c09.py`): MP2/cc-pVDZ minima of benzene from 6 Kekulé-alternated and puckered starts, of the non-aromatic control 1,3-butadiene from equal-bond starts, and of ethylene, with Hessians; MP2/cc-pVTZ re-optimisation; criteria: agreement, true minima, six-fold symmetry and planarity, r_CC and r_CH within 0.005 Å of r_e, and three definitions of aromaticity each separating benzene from the control: structural (HOMA), electronic (Mayer bond orders) and energetic (homodesmotic stabilisation). Not native; C00 held. |
| C10 | Reaction networks | FAILED (`results/c10/`): 3 of 4 pre-registered criteria pass. Stationary points, the H + H2 barrier (39.98 kJ/mol, −0.19; saddle 0.9313 Å against a secondary-sourced 0.9298) and the D + H2 rate (within a factor 1.35) pass; reaction enthalpies fail on R1 (−4.34), R4 (−8.73) and R5 (−6.47 kJ/mol) against ATcT 1.228, all too exothermic. Registered (`C10-PREREGISTRATION.md`, `c10.py`): MP2/aug-cc-pVTZ structures and harmonic frequencies of 8 molecules; CCSD(T) at aug-cc-pVTZ and aug-cc-pVQZ extrapolated; reaction enthalpies of 5 reactions at 298.15 K under stated ideal-gas, rigid-rotor and harmonic assumptions, against ATcT; the H + H2 saddle (tested as a first-order saddle) and classical barrier with an FCI correction, against Peterson et al. 1994; the D + H2 rate constant by transition-state theory with Wigner tunnelling, against a measured Arrhenius fit. Not native; C00 held. |

## Source roles

* [PySCF](https://github.com/pyscf/pyscf): implemented reference solver (pinned package version); the custom-Hamiltonian adapter accepts real, permutation-symmetric one- and two-electron integrals from a candidate without constructing conventional integrals.
* [dftatom](https://github.com/certik/dftatom): planned independent radial atomic solver.
* [AtomDB](https://github.com/theochem/atomdb): planned atomic property comparison with per-field experimental/computational provenance.
* [Psi4](https://github.com/psi4/psi4): planned independent electronic structure cross-check.
* [NIST ASD](https://www.nist.gov/pml/atomic-spectra-database) and [CCCBDB](https://cccbdb.nist.gov/): planned empirical lane. Store original units, uncertainties, isotope/state/temperature and source version; don't feed targets to predictor.
* [GMTKN55](https://github.com/grimme-lab/GMTKN55): later benchmark for reaction energies and interactions; computational reference is not experimental truth.
* [QCElemental](https://github.com/MolSSI/QCElemental), [QCEngine](https://github.com/MolSSI/QCEngine) and [QCFractal](https://github.com/MolSSI/QCFractal): future standardisation and scaling, not required for this bounded harness.

## Native candidate contract

`python chemistry/reference.py --candidate candidate.json --output candidate-result.json`
accepts only a small real spin-independent finite-basis Hamiltonian: `h1`
(n,n), `h2` (n,n,n,n) in PySCF chemist's integral convention, `nelec`
(two nonnegative spin populations), `constant_energy_hartree` and
`source` containing nonempty `object_id`, 64-hex `sha256`, and explicit
`premises` (list, possibly empty). `units` must be `hartree`.
The result is always **candidate numerical evidence, unverified source**.
A hash string is not authority verification. The adapter neither transforms
arbitrary GM dynamics into this Hamiltonian nor establishes the physical
interpretation, fermion statistics, spin sector, unit scale, or nuclear
terms. Unsupported terms (complex, spin-dependent, higher body) must be
handled by another reviewed adapter, not silently discarded.

## Completion policy

Freeze candidate inputs, unit maps and tolerances before exposing held-out
experimental targets. Retain all failures, negative controls and convergence
results. Record comparisons separately as native derivation, conditional
derivation, conventional reproduction, or empirical comparison. Require
independent review of source binding, non-circularity, and numeric convergence
before scientific promotion. A passing harness test or an attractive plot does
not close a mathematical obligation. No automatic EKOS admission or scientific
verification is implemented here.
