# C03 result: Z = 1 to 18 (G10)

Protocol: `chemistry/C03-PREREGISTRATION.md`, registered in commit 37299f4 before any C03
energy was computed or any target ingested; comparison script `chemistry/c03_compare.py`
committed in 000b619 before any result existed.

Classification: conventional reproduction with a pre-registered empirical comparison. The
Hamiltonian, fermion statistics and unit map are imported; C00 is held. This is not a native GM
or ToE derivation.

## Run

- `c03-result.json`: output of `c03.py` (PySCF 2.8.0, UHF → UCCSD(T)/def2-TZVPP, one thread),
  run on 16 Dec 2026 00:21–00:37 UTC. `run-inputs.txt` holds the SHA-256 of `c03.py` and of the
  registration file at launch and the protocol commit; the `c03.py` digest equals that of the
  registered file.
- `nist-asd-ie-H-Ar-raw.csv`, `nist-asd-ie-K-raw.csv`: NIST Atomic Spectra Database first
  ionisation energies as downloaded (SHA-256 1a85aecb… and e3b09466…).
  `nist-asd-ie-H-K.json` is the parsed targets file; K is used only for the closure rule at
  Z = 18, as on the computed side. NIST brackets the H I value as theoretical or derived.
- `c03-comparison.json`: output of `c03_compare.py` on the two.

## Outcome (all three pre-registered criteria pass)

| Criterion | Limit | Result |
| --- | --- | --- |
| Mean absolute IE deviation, Z = 1–18 | ≤ 0.15 eV | 0.121 eV |
| Largest IE deviation | ≤ 0.30 eV | 0.280 eV (O) |
| Shell closures by IE(Z+1) < 0.5·IE(Z) | same set | {2, 10, 18} computed and empirical |

Reported, not a criterion: the ground-state 2S chosen by energy matches the NIST ground level's
multiplicity for all 18 atoms.

## Notes

- The largest deviation is close to its limit. Deviations are systematically negative and
  largest for the p-shell atoms past half filling (O, F, Ne: −0.24 to −0.28 eV; S, Cl, Ar: −0.21
  to −0.26 eV), consistent with incomplete correlation of the added p electrons in a triple-zeta
  basis. A larger basis would be a new protocol with its own registration.
- The closure threshold 0.5 was chosen by someone who knows the empirical pattern (disclosed in
  the registration). The computed drops at the closures (ratios 0.219, 0.238, 0.273) are far from
  the threshold, and the smallest ratio elsewhere (0.782, Mg → Al) is far on
  the other side.
