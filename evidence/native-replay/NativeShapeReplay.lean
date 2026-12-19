import R2AllRootNativeRadialApplication
import NativeShape
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Matrix
open ToE.R2Root0NonradialNative ToE.R2LogCholeskyCoframeV2 ToE.R2Section8PCW ToE.R2Section8PCWFullBound

theorem native_eq (root : Fin 5) (z : Fin 10 → ℝ) (links : Cotree) :
    ToE.R2AllRootNativeRadialApplication.nativePrimitive root z links =
      ToE.NativeShape.nativePrimitive (Matrix.of sourceSmall) root (chartCoframe z root) links := by
  rfl

/-- The admitted primitive, inside the native build, is covariant under every unitary rho with the
links transformed. -/
theorem admitted_native_covariant (root : Fin 5) (z : Fin 10 → ℝ) (links : Cotree)
    {ρ : Matrix (Fin 15) (Fin 15) ℂ} (hu : ρᴴ * ρ = 1) :
    ToE.NativeShape.Grow ρ * ToE.R2AllRootNativeRadialApplication.nativePrimitive root z links =
      ToE.R2AllRootNativeRadialApplication.nativePrimitive root z (fun k => ρ * links k * ρᴴ) *
        ToE.NativeShape.Gcol ρ := by
  rw [native_eq, native_eq]
  exact ToE.NativeShape.admitted_covariant _ _ _ _ hu

#print axioms native_eq
#print axioms admitted_native_covariant

