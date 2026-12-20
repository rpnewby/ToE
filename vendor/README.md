# Immutable upstream source snapshots

These directories are byte-exact extracts of pinned upstream GM releases, used only so the five-edge regression (`src/KTSO/FiveEdge.lean`) can import GM's own types unchanged. They are not maintained here.

- `gm-core-v1.0-20261026/`: the 17-module import closure of `IntegratedOriginalPhaseBirthSlice` from the `actual-native-model` context of GM-Core v1.0 (archive `GM-Core-v1.0-20261026.zip`, sha256 4553ef2412f3ac3af36fbef16d36d43c2828c80c4e352401af3023ebdc5d2fd9). Every file hash equals the hash in GM-Core's own `CONTEXT-SOURCE-MANIFEST.json` (sha256 3724a441...).
- `gm-strategy-completion-20261027/`: `StrategyCompletion.lean` from `GM-native-strategy-completion-20261027.zip` (sha256 398715ee...), the artifact pinned by EKOS object gm:formalization:native-strategy-completion:20261027-v1.

Rules: never edit a file here. To update, replace the whole snapshot directory from a new pinned archive and rewrite its `SNAPSHOT.json`. `scripts/verify_snapshots.py` (run by `scripts/check.sh`) fails the gate on any unlisted file or hash mismatch. Vendoring was used because GM-Core has no repository or archive that Lake can fetch; if one is published, these snapshots should be replaced by a pinned Lake dependency.

Note: `src/KTSO/GMFormalKernel/` already carried earlier copies of three GM formal-kernel files under KTSO module names (Factorization is byte-identical to the snapshot's). They predate this snapshot and are not imported by the regression.
