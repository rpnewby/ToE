import Step8CorrectedRealSource
import A2RealSource

/-!
# Native replay: A2 against the chain-built corrected source (19 December 2026)

`Step8CorrectedRealSource` here is the file
`execution/DEEP/step8-native-chart-numer~771d/Step8CorrectedRealSource.lean` (sha256 `e75f0d58…`),
compiled against the admitted native oleans with one change: its first line
`import P17OriginalDPQFamilyBinding` (a module absent from the recovery tree) is replaced by
`import R2QHFullAssemblyError` and `import R2AllRootNativeRadialApplication`, which supply every name
the file uses. The rest is byte-for-byte.
-/

namespace ToE.A2RealSourceReplay

open ToE.R2AllRootNativeRadialApplication ToE.R2Root0NonradialNative

theorem flatten_eq : ToE.A2RealSource.flatten = ToE.R2QHFullAssemblyError.flatten := rfl

theorem original_eq :
    ToE.A2RealSource.originalMatterTable ToE.R2QHFullAssemblyError.exactFamilies =
      GM.P17Step8CorrectedRealSource.originalMatterTable := rfl

theorem corrected_eq :
    ToE.A2RealSource.correctedMatterTable ToE.R2QHFullAssemblyError.exactFamilies =
      GM.P17Step8CorrectedRealSource.correctedMatterTable := rfl

/-- The chain-built corrected source is the generic one at the admitted families and primitive. -/
theorem source_eq (root : Fin 5) (z : Fin 10 → ℝ) (links : Cotree) (r : ℝ) :
    GM.P17Step8CorrectedRealSource.correctedRealSource root z links r =
      ToE.A2RealSource.correctedRealSource ToE.R2QHFullAssemblyError.exactFamilies
        (nativePrimitive root z links) r := rfl

/-- **The A2-amended admitted source is the chain-built corrected source plus the explicit
oriented-skew Higgs term**, at every root, coframe, cotree of links and radius. -/
theorem admitted_amended (root : Fin 5) (z : Fin 10 → ℝ) (links : Cotree) (r : ℝ) :
    ToE.A2RealSource.amendedRealSource ToE.R2QHFullAssemblyError.exactFamilies
        (nativePrimitive root z links) r =
      GM.P17Step8CorrectedRealSource.correctedRealSource root z links r +
        r • ToE.A2RealSource.realifyAntilinear (ToE.A2RealSource.flatten (fun x y =>
          ToE.A2RealSource.spinAntisym x.1 y.1 *
            (ToE.A2RealSource.a2MatterTable ToE.R2QHFullAssemblyError.exactFamilies x.2 y.2 -
              GM.P17Step8CorrectedRealSource.correctedMatterTable x.2 y.2))) := by
  rw [source_eq]
  exact ToE.A2RealSource.amended_sub_corrected _ _ _

/-- On the admitted families, A2 minus the chain-built corrected table is the oriented skew part. -/
theorem admitted_a2_sub (f g : Fin 3) (a b : Fin 15) :
    ToE.A2RealSource.a2MatterTable ToE.R2QHFullAssemblyError.exactFamilies (f, a.succ) (g, b) -
        GM.P17Step8CorrectedRealSource.correctedMatterTable (f, a.succ) (g, b) =
      (if ToE.A2Assembly.forward a.succ then 1 else -1) *
        (GM.P17Step8CorrectedRealSource.originalMatterTable (f, a.succ) (g, b) -
          GM.P17Step8CorrectedRealSource.originalMatterTable (g, b.succ) (f, a)) / 2 :=
  ToE.A2RealSource.a2_sub_corrected _ f g a b

end ToE.A2RealSourceReplay

#print axioms ToE.A2RealSourceReplay.source_eq
#print axioms ToE.A2RealSourceReplay.admitted_amended
#print axioms ToE.A2RealSourceReplay.admitted_a2_sub
