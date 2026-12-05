import Cartan.Defs
import Cartan.Lib.FoldedChamberHessianFiber
import Cartan.Lib.FoldedZeroRayCalculus

namespace Cartan.Spec

/-- Assuming the angular area transport identity at one point, the zero-height Euler trace multiplied by the cylinder gradient length equals the explicit curvature and speed expression there. -/
def folded_zero_ray_contact_flux : Prop :=
  ∀ (points : Cartan.Field (Cartan.Vec 3)) (param : ℝ), 0 < param → Cartan.FoldedChamberHessianFiber.Regular points → ∀ (logq label : ℝ), label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → let area := Cartan.FoldedZeroRayCalculus.angularArea points; let slices := Cartan.measureSlice points param; let slice := slices logq label; Cartan.timeRate param logq * Cartan.derivAxis 0 area logq label - Cartan.derivAxis 1 (fun radial angle => (slices radial angle).drift * area radial angle) logq label = -slice.speed * area logq label * (∑ index : Fin 4, slice.curv index) → Cartan.FoldedZeroRayCalculus.traceJet points param logq label = Real.sqrt (1 + slice.speed ^ 2) * Cartan.contactTrace points param 0 logq label

end Cartan.Spec
