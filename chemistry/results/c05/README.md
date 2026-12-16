# C05 result: LiH and HF, polarity, dipole and bond length (G10)

Conditional reference calculation (`CONVENTIONAL_REFERENCE_ONLY`; C00 held), run exactly as
pre-registered in `../../C05-PREREGISTRATION.md` (#87; amendment 1, the explicit heavy atom,
made before any HF result). Code: `chemistry/c05.py` (LiH from 989d59b, HF from a19eba1);
comparison: `chemistry/c05_compare.py`, unchanged. Run record: `run-inputs.txt`, logs `LiH.log`,
`HF.log`, and the stopped first HF run that computed H2 (`HF-stopped-computed-H2.log`).

References (`c05-references.json`) were ingested after the computations, from the named sources,
and never read by `c05.py`.

| Criterion | Computed | Reference | Tolerance | Result |
|---|---|---|---|---|
| 1. Polarity (H end) | LiH negative, HF positive | LiH negative; HF not established | signs agree | **not passed** |
| 2. LiH dipole, v = 0 | 5.857 D | 5.882 D | 0.05 D | pass (−0.025 D) |
| 3. HF dipole, v = 0 | 1.824 D | 1.826 D | 0.05 D | pass (−0.002 D) |
| 4. LiH r_e | 1.5703 Å | 1.5957 Å | 0.005 Å | **fail** (−0.025 Å) |
| 5. HF r_e | 0.91667 Å | 0.91681 Å | 0.005 Å | pass (−0.0001 Å) |

**Outcome: FAILED** (criterion 4 fails; criterion 1 cannot pass).

- Criterion 4 is a genuine failure of the protocol. The raw grid confirms the short bond: the
  lowest energies are at 2.9 and 3.0 bohr, and a parabola through the three lowest points puts
  the minimum at 2.970 bohr, matching the spline's 2.967 bohr (1.5703 Å). A likely cause, not
  tested here, is correlating the Li 1s core in a basis without core-correlating functions
  (aug-cc-pVQZ, all electrons correlated, as registered). The failure is kept; any changed basis
  or frozen core is a new protocol with its own registration.
- Criterion 1: the computed signs give LiH as Li⁺H⁻ (H end negative) and HF as H⁺F⁻ (H end
  positive). The LiH sign agrees with the measured polarity (Lawrence, Anderson & Ramsey 1963).
  No page read for the HF reference states the direction of its dipole (the sources read are
  listed in `c05-references.json`; de Leeuw & Dymanus 1973, the likely primary source, was not
  reachable), and the registration takes signs only from the named measurement sources, so the
  HF reference sign is recorded as not established and the criterion is not passed. The
  registration also notes that both signs were seen at RHF before registration and are textbook
  knowledge, so this criterion was never an unforeseen prediction.
