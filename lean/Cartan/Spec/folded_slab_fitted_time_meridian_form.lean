import Cartan.Defs
import Cartan.Lib.FoldedSlabDistanceFrame

namespace Cartan.Spec

/-- At zero offset the fitted Christoffel certificate gives the bound 12 on the time and unit-meridian block of the distance Hessian in the positive chamber. -/
def folded_slab_fitted_time_meridian_form : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → let points := Cartan.angularSlice moving param; let fiber := Cartan.FoldedChamberHessianFiber.dataAt points param logq label; Cartan.FoldedSlabDistanceFrame.centerBlockBound (Cartan.FoldedSlabDistanceFrame.timeEntry points param logq label) fiber.gradient (fiber.curv 0) 12

end Cartan.Spec
