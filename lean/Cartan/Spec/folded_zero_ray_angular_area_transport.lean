import Cartan.Defs
import Cartan.Lib.FoldedChamberHessianFiber
import Cartan.Lib.FoldedZeroRayCalculus

namespace Cartan.Spec

/-- The cylinder-time derivative of the angular area density minus the label divergence of its tangential flux equals minus the normal speed times the area density and the angular curvature sum. -/
def folded_zero_ray_angular_area_transport : Prop :=
  ∀ (points : Cartan.Field (Cartan.Vec 3)) (param : ℝ), 0 < param → Cartan.FoldedChamberHessianFiber.Regular points → ∀ (logq label : ℝ), label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → let area := Cartan.FoldedZeroRayCalculus.angularArea points; let slices := Cartan.measureSlice points param; let slice := slices logq label; Cartan.timeRate param logq * Cartan.derivAxis 0 area logq label - Cartan.derivAxis 1 (fun radial angle => (slices radial angle).drift * area radial angle) logq label = -slice.speed * area logq label * (∑ index : Fin 4, slice.curv index)

end Cartan.Spec
