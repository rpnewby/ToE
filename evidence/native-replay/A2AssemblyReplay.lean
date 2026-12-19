import R2QHSourceReconstructionApplication
import A2Assembly

/-!
# Native replay of the A2 assembly conventions (19 December 2026)

Checks, in one Lean environment with the admitted native oleans, that the definitions copied into
`ToE.A2Assembly` are the admitted ones, so A2 is written on the admitted Higgs assembly; and that A2
with the admitted principal-root families is fixed by D24 and agrees with the admitted block on the
forward targets.
-/

namespace ToE.A2AssemblyReplay

theorem source_eq : ToE.A2Assembly.source = ToE.R2QHTypedAssembly.source := rfl
theorem sector_eq : ToE.A2Assembly.sector = ToE.R2QHTypedAssembly.sector := rfl
theorem sign_eq : ToE.A2Assembly.sign = ToE.R2QHTypedAssembly.sign := rfl
theorem assemble_eq : ToE.A2Assembly.assemble = ToE.R2QHTypedAssembly.assemble := rfl

/-- The admitted Higgs block is the flattening of the copied assembly on the admitted families. -/
theorem admitted_qh :
    ToE.R2QHSourceReconstructionApplication.reconstructedQH =
      ToE.R2QHFullAssemblyError.flatten
        (ToE.A2Assembly.assemble ToE.R2QHSourceReconstructionApplication.reconstructedFamilies) := rfl

/-- A2 on the admitted principal-root families is fixed by D24. -/
theorem admitted_a2_fixed (s : Fin 4) :
    (ToE.A2Assembly.matterBlock
        (ToE.A2Assembly.assembleA2 ToE.R2QHSourceReconstructionApplication.reconstructedFamilies) s).transpose =
      ToE.A2Assembly.matterBlock
        (ToE.A2Assembly.assembleA2 ToE.R2QHSourceReconstructionApplication.reconstructedFamilies) s :=
  ToE.A2Assembly.a2_d24_fixed _ s

/-- A2 keeps the admitted entries on every forward and singlet target. -/
theorem admitted_a2_forward (r : ToE.A2Assembly.Row) (c : ToE.A2Assembly.Col)
    (h : ToE.A2Assembly.forward r.2.2 = true) :
    ToE.A2Assembly.assembleA2 ToE.R2QHSourceReconstructionApplication.reconstructedFamilies r c =
      ToE.R2QHTypedAssembly.assemble ToE.R2QHSourceReconstructionApplication.reconstructedFamilies r c :=
  ToE.A2Assembly.a2_forward _ r c h

end ToE.A2AssemblyReplay

#print axioms ToE.A2AssemblyReplay.assemble_eq
#print axioms ToE.A2AssemblyReplay.admitted_qh
#print axioms ToE.A2AssemblyReplay.admitted_a2_fixed
#print axioms ToE.A2AssemblyReplay.admitted_a2_forward
