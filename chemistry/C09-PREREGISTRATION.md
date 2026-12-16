# C09 pre-registration: benzene, delocalisation and three definitions of aromaticity (G10)

Registered 16 December 2026, before any C09 result was computed.

## Status

Conditional reference calculation. Classification `CONVENTIONAL_REFERENCE_ONLY`. C00 is held:
the Coulomb Hamiltonian, nuclear charges and the basis sets are imported premises, not derived.
The result says how well this conventional protocol reproduces benzene's structure, and whether
three different definitions of aromaticity agree on it. It says nothing native.

## Question

Does the protocol find benzene's six-fold delocalised structure, starting from bond-alternated
(Kekulé) and puckered geometries? Does it reproduce the measured bond lengths? Do the
structural, electronic and energetic definitions of aromaticity each separate benzene from a
non-aromatic control, 1,3-butadiene, that is optimised from equal bonds?

## Protocol (`c09.py`)

1. **cc-pVDZ minima:** MP2/cc-pVDZ with the C 1s orbitals frozen, using analytic gradients and
   SciPy BFGS on Cartesian coordinates. The gradient tolerance is 3×10⁻⁵ Eh/bohr, with at most
   150 iterations. Starts are seeded (`default_rng(9)`):
   - **Benzene, 6 starts:**
     - the two planar Kekulé hexagons, 120° angles with sides alternating 1.34 and 1.48 Å;
     - each with Gaussian noise (σ = 0.05 Å on every coordinate);
     - each puckered into a chair (carbons ±0.15 Å) with noise.
   - **s-trans 1,3-butadiene, 2 starts:** every C–C bond 1.40 Å, with noise.
   - **Ethylene, 1 start:** C–C 1.40 Å, with noise (σ = 0.03 Å).
   - Hydrogens start at 1.09 Å.
2. **Hessians:** at each molecule's lowest cc-pVDZ structure, central differences of analytic
   gradients (step 0.002 bohr), restricted to internal motions.
3. **cc-pVTZ re-optimisation:** MP2/cc-pVTZ for each molecule, starting from its lowest cc-pVDZ
   structure.
4. **At the cc-pVTZ structures:**
   - bond lengths (C–C below 1.65 Å, C–H below 1.25 Å), ring angles and planarity (the largest
     distance from the least-squares plane);
   - **structural definition:** HOMA, 1 − (257.7/n) Σ (1.388 − R)², with Krygowski's C–C
     constants;
   - **electronic definition:** Mayer bond orders of the C–C bonds from the RHF/cc-pVTZ density;
   - **energetic definition:** the homodesmotic stabilisation 3 E(butadiene) − E(benzene) −
     3 E(ethylene) at MP2/cc-pVTZ, without zero-point energy.

**Failure handling:** a failed SCF ends that start. A failure outside the starts ends the run.
Everything computed so far is kept, and criteria that need missing stages fail as unavailable.

## Criteria (`c09_compare.py`)

The reference is ingested in a separate later step and never read by `c09.py`. The named
source is the semi-experimental equilibrium structure of Gauss and Stanton, J. Phys. Chem. A
104, 2865 (2000).

1. **Agreement:** every start of every molecule converges, and the 6 benzene structures agree:
   energies within 10⁻⁶ Eh and the longest C–C bond within 0.001 Å.
2. **Minimum:** every internal cc-pVDZ Hessian eigenvalue is positive (benzene 30, butadiene 24,
   ethylene 12), and every cc-pVTZ re-optimisation converges.
3. **Symmetry (structural delocalisation):** at cc-pVTZ the six C–C bonds agree within 0.001 Å,
   as do the six C–H bonds. Benzene is planar within 0.001 Å, and every ring angle is within
   0.1° of 120°.
4. **Bond lengths:** the mean C–C and C–H lengths are each within 0.005 Å of the reference r_e.
5. **The three definitions, each against the control:**
   - **(a) structural:** HOMA ≥ 0.9 for benzene and ≤ 0.5 for butadiene;
   - **(b) electronic:** benzene's six Mayer orders agree within 0.01, and butadiene's terminal
     C–C orders exceed its central one by at least 0.3 on average;
   - **(c) energetic:** the homodesmotic stabilisation is positive.

C09 passes iff all criteria pass. Each definition of aromaticity is reported separately. A
disagreement between them is a result, not something to resolve.

## Disclosure

- **Known answers:** benzene's equilibrium C–C (about 1.39 Å) and C–H (about 1.08 Å) lengths,
  and the sign of its homodesmotic stabilisation, are known to the author. Criteria 4 and 5(c)
  are reproduction checks, not blind predictions. Butadiene's bond alternation is equally well
  known; the control is there to show that each definition can say "not aromatic".
- **Levels of theory:** the minimum check (criterion 2) is at MP2/cc-pVDZ. The cc-pVTZ
  structure is a local re-optimisation from that minimum. A cc-pVTZ Hessian of benzene
  (72 gradients of about 8 minutes each) was judged too costly. This is a limitation, not a
  check.
- **Approximations:** MP2 is not extrapolated to the basis-set limit, and core correlation is
  omitted. Both shorten or lengthen bonds by a few thousandths of an ångström, which the
  0.005 Å tolerance was set to allow.
- **HOMA constants:** they are empirical (they encode a reference aromatic bond length). They
  enter as part of the structural definition, not as a fitted parameter.
- **Lessons from C06–C08:** the failure handling (keep everything computed) and the requirement
  that every optimisation converge follow those experiences.
- **Checks before registration:** 5 logic tests, and a run of the whole pipeline with small
  basis sets.

A failure on any criterion is recorded and kept; the protocol is not changed to make it pass.

## Amendments

None.

### Amendment 1 (16 December 2026, before C09 was run)

Codex found that `c09.run()` stores a molecule's cc-pVTZ structure before its Mayer
calculation. If that calculation fails, the saved partial result has the structure but no
`mayer_cc`, and `c09_compare.py` stopped with an error instead of reporting criterion 5(b). The
comparison now decides 5(b) on its own: it is unavailable when either molecule's Mayer bond orders
are missing, and the other criteria are still reported. No calculation, quantity or criterion
changes. C09 has not been run, so it will be run from this code.

### Amendment 2 (16 December 2026, before C09 was run)

Codex found that `c09.py` wrote its result file only when the run returned. A run killed from
outside, for example by the memory limit that stopped the first C08 run, would lose every
completed optimisation and Hessian. The result file is now written atomically (a temporary
file, then a rename) after every completed start, Hessian, cc-pVTZ structure and Mayer
calculation, as well as at the end. No calculation, quantity or criterion changes. C09 has not
been run, so it will be run from this code.
