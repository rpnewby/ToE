# C07 pre-registration: NH3 and CH4 minima, stability and symmetry (G10)

Registered 16 December 2026, before any C07 geometry was computed.

## Status

Conditional reference calculation. Classification `CONVENTIONAL_REFERENCE_ONLY`. C00 is held:
the Coulomb Hamiltonian, nuclear charges and the basis are imported premises, not derived. A
result says how well this conventional protocol reproduces measured structure. It says nothing
native.

## Question

From starts that carry no target shape, do NH3 and CH4 each reach one three-dimensional minimum?
Is it a true minimum? Does it have the expected symmetry, with NH3 pyramidal and CH4
tetrahedral? Is NH3's planar form the saddle point of its inversion? Do bond lengths and the NH3
angle match measurement?

## Protocol (`c07.py`)

- **Method:**
  - CCSD/cc-pVTZ on an RHF reference, with the N or C 1s orbital frozen.
  - Analytic nuclear gradients from PySCF 2.8. In a pre-registration check on CH4/cc-pVDZ, the
    frozen-core analytic CCSD gradient agreed with a central finite difference of the energy to
    1×10⁻⁸ Eh/bohr.
  - CCSD(T) is not used: its analytic gradient failed the same check in C06.
- **Optimisation:** SciPy BFGS on all Cartesian coordinates, in bohr. The gradient tolerance is
  3×10⁻⁵ Eh/bohr, with at most 100 iterations.
- **Starts:** 8 per molecule, from `numpy.random.default_rng(7)`.
  - **Six random starts:** hydrogens in uniformly random directions at lengths drawn uniformly
    from 0.95–1.25 Å, rejecting any draw with two hydrogens closer than 1.3 Å.
  - **Two near-planar starts:** hydrogens in a plane through the centre, evenly spaced in angle,
    at 1.00, 1.02, … Å, with z noise of at most 0.02 Å.
  - No start uses a target angle, length or symmetry.
- **Failure handling:** an energy or gradient that fails to converge on a start's path ends
  that start. It is recorded as not converged, and the remaining starts still run.
- **Hessian:** central differences of analytic gradients (step 0.002 bohr), restricted to the
  internal subspace: the orthogonal complement of the three translations and three rotations.
  It is evaluated at the lowest converged point.
- **NH3 inversion:** starting from the lowest point flattened into the plane z = 0, BFGS with
  every z coordinate held at 0. The internal Hessian is then evaluated at the planar point.

## Criteria (`c07_compare.py`)

References are ingested in a separate later step and never read by `c07.py`. The named source is
the experimental geometries in the NIST CCCBDB and the primary papers it cites.

For each molecule:

1. **Agreement:** every start converges. Across runs, each sorted bond length agrees within
   0.002 Å, each sorted angle within 0.5°, and the energy within 1×10⁻⁶ Eh.
2. **Minimum:** every internal Hessian eigenvalue at the lowest point is positive.
3. **Symmetry**, at the lowest point:
   - all bond lengths agree within 0.001 Å, and all H–X–H angles within 0.2°;
   - CH4: every angle is within 0.2° of the tetrahedral angle arccos(−1/3);
   - NH3: the N atom lies more than 0.1 Å from the plane of the hydrogens.
4. **Bond length:** the mean bond length is within 0.005 Å of the reference r_e.

NH3 only:

5. **Angle:** the mean H–N–H angle is within 1.0° of the reference.
6. **Inversion saddle:** the planar optimisation converges, its internal Hessian has exactly
   one negative eigenvalue, and its energy is above the minimum.

C07 passes iff both molecules are compared and all ten criteria pass.

## Disclosure

- **Known answers:** the shapes and approximate geometries of NH3 and CH4 are textbook
  knowledge. Criteria 4 and 5 are a reproduction check, not a blind prediction. Criteria 1 to 3
  and 6 test whether the protocol finds the structure from shape-free starts.
- **Bond lengths:** CCSD without triples generally gives somewhat shorter bonds than CCSD(T).
  The author has not looked up CCSD/cc-pVTZ values for these molecules, and the 0.005 Å
  tolerance was set without them.
- **Lessons from C06:** the failure handling and the two-molecule pass rule were adopted after
  C06 needed them as amendments. They are part of the registration here.

A failure on any criterion is recorded and kept; the protocol is not changed to make it pass.

## Amendments

### Amendment 1 (16 December 2026, review of the registration; no C07 geometry was read)

- **What was missing:** PySCF 2.8's CCSD gradient solves the lambda equations but does not reject
  a failure to converge them. It records the status as `converged_lambda`, separately from the
  CCSD energy's `converged`. The registered `c07.py` could therefore accept a finite gradient
  computed from unconverged lambda amplitudes.
- **Change:** a gradient whose lambda equations did not converge is now a failed evaluation
  (`EnergyError`), handled like any other non-converging energy.
- **Runs:** the runs started from the registration commit (23ed0b6) were stopped before
  finishing, because their logs do not show whether every lambda solve converged. Their logs are
  kept (`results/c07/stopped/`), but no geometry from them is used. Both molecules were restarted
  from the amended commit. No criterion, start, tolerance or setting was changed.
