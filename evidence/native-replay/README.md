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
