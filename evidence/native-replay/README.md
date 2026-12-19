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
