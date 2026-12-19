# Native replay of the NativeShape identity (19 December 2026)

This closes the correction from the independent review of `src/NativeShape.lean` (PR #201): the
shape identity had been proved for a verbatim transcription, not inside the native build.

`NativeShapeReplay.lean` imports the admitted native module `R2AllRootNativeRadialApplication`
and the ToE module `NativeShape` in one Lean environment and proves, by `rfl` checked in the
kernel, that the admitted `nativePrimitive root z links` equals
`ToE.NativeShape.nativePrimitive (Matrix.of sourceSmall) root (chartCoframe z root) links`, with
the actual native PCW matrix and coframe. It then proves `admitted_native_covariant`: the admitted
primitive is covariant under every unitary ρ on the fifteen matter states with the links
transformed. Both depend only on `propext`, `Classical.choice`, `Quot.sound`.

Environment (owner's WSL host):
* Lean 4.34.1 with the Mathlib of the ToE verify tree (`lake env printenv LEAN_PATH`).
* Native oleans: every `.olean` under
  `~/.cache/toe-native-d3-o22-20261102/section-recovery-20261102/execution/`, one per module
  (most recent first), symlinked into one directory placed first on `LEAN_PATH`.
* `R2AllRootNativeRadialApplication.olean` from `all-root-radial-R2AllRootNativeRadialApplication-build-03`,
  sha256 `7bde3edd145565f47cb34d4c9861a463e68adb96ec9b4624fa8d5725c5566ac5`; its source is the file
  `NativeShape` cites (sha256 `2221a9df…`).
* `NativeShape.olean` from the verify tree, sha256
  `146ae837082d7339788e0fab6739e25559578546a6b7e7fe6c2f282fc08f0a7c`.

Not part of the repository's `lake build` or local gate, because it needs the native oleans,
which are not in this repository. Scope as in `NativeShape`: one common unitary ρ with every link
conjugated; per-vertex actions and the physical representation are not established.

## A2 assembly replay (19 December 2026)

`A2AssemblyReplay.lean` imports the admitted native module `R2QHSourceReconstructionApplication`
and the ToE module `A2Assembly` in one environment, in the same way as above. It proves by `rfl`
that the copied `source`, `sector`, `sign` and `assemble` are the admitted ones, and that the
admitted Higgs block `reconstructedQH` is the flattening of `assemble` on the admitted principal-root
families; then that A2 on those families is fixed by D24 and keeps the admitted entries on forward
and singlet targets. Output in `A2AssemblyReplay-output.log` (standard axioms only).

Oleans: `R2QHSourceReconstructionApplication.olean` from `qh-kernel-build-74`, sha256
`0f8cd9e5e57e2218c5259c65358fe17f9187e1d09062cda4e8ef5440208ef3e6`; `R2QHTypedAssembly.olean` from
`qh-kernel-build-55`, sha256 `b7d0c9c84a842490e58f410702e3ec2f9f8940a595b105b3908ab46fea8758a4`;
`A2Assembly.olean` from the verify tree, sha256
`b5feb59824e77a7875345818a8493e262a521a1ccc5c8910714732e642504dca`.

## A2 against the chain-built corrected source (19 December 2026)

`A2RealSourceReplay.lean` checks the generic `ToE.A2RealSource` definitions against the chain-built
`GM.P17Step8CorrectedRealSource` (file `execution/DEEP/step8-native-chart-numer~771d/Step8CorrectedRealSource.lean`,
sha256 `e75f0d58b978b1dff149e98a84054899fe93e999ad42421c831529f664fcfc1f`). No olean of that file exists
and its first import, `P17OriginalDPQFamilyBinding`, is absent from the recovery tree, so the file was
compiled against the admitted native oleans with that one line replaced by
`import R2QHFullAssemblyError` and `import R2AllRootNativeRadialApplication` (resulting olean sha256
`cd020a4a1493487d4224adda5ca5d1d6b8eba9a16120d9d3eedbd72a704777c2`); the rest of the file is unchanged and
its own axiom reports are standard. By `rfl`: `flatten`, `originalMatterTable`, `correctedMatterTable`,
and `correctedRealSource root z links r` equal the generic definitions at `exactFamilies` and
`nativePrimitive root z links`. Then `admitted_amended`: the A2-amended admitted source equals the
chain-built corrected source plus `r` times the realified oriented skew Higgs term, at every root,
coframe, cotree and radius; `admitted_a2_sub`: on the admitted families A2 minus the chain-built
corrected table is the oriented skew part. Output in `A2RealSourceReplay-output.log` (standard axioms). The binding holds in this replay environment;
certifying the original import environment needs `P17OriginalDPQFamilyBinding` restored (review 4bbec38b).
`A2RealSource.olean` sha256 `69f7e10544b268d638939e6c42e3f7a339442d7d11b3086fbe26efb875124261`.

### Original import environment (19 December 2026)

The correction above is closed. `build_original_environment.py` compiles, from the unedited sources in
`execution/r2-source-application-20261112` and the DEEP Step 8 directory and against the admitted native
oleans, every module the Step 8 file needs that has no admitted olean: `P17Section8CurvedPCWSourceBridge`,
`P17ExteriorHodgeUnitBasisGenerator`, `P17ExteriorHodgeHiggsGenerator`, `P17RetainedPolarFamilyAction`,
`P17OriginalDPQFamilyBinding` (source sha256 `b666e44e…`, matching its step-1 manifest) and then
`Step8CorrectedRealSource` itself with no change to its imports (sha256 `e75f0d58…`). `A2RealSourceReplay.lean`
runs unchanged in that environment; every theorem passes with standard axioms
(`A2RealSourceReplay-original-env.log`, which records each source hash).

## The admitted families have a nonzero skew part (19 December 2026)

`A2SkewReplay.lean`, run in the original import environment above. From the admitted certified bound
`family_entry_error` (each exact principal-root entry within `11/10^15` of the stored one) and the stored
up root, whose entries `(0,1)` and `(1,0)` are read off by `rfl` and have imaginary parts
`−1278820348798809/2^54` and `639410174399405/2^53`: the exact up root has `F 0 1 ≠ F 1 0`
(`up_entry_asymmetry`); so the admitted table minus its transpose is nonzero on the up pair
(target 1, state 8) ↔ (target 9, state 0) (`admitted_skew_nonzero`); A2 differs from the chain-built
corrected table there (`admitted_a2_ne_corrected`); and for every primitive and every `r ≠ 0` the
A2-amended source differs from the chain-built corrected source (`admitted_sources_differ`). Output in
`A2SkewReplay-output.log`, standard axioms only. Independent review 19 Dec (Codex, review.json sha256
`f37bac85…`, SURVIVES): stored entries, the margin (about 0.142 against 2.2e-14) and every index rechecked.
