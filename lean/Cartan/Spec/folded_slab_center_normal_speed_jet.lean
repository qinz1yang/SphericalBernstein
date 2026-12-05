import Cartan.Defs
import Cartan.Lib.FoldedSlabCenterJet

namespace Cartan.Spec

/-- Differentiating the normal speed of the moving meridian expresses the normal acceleration through the horizontal time derivative of speed, its unit-meridian derivative, and the meridian curvature. -/
def folded_slab_center_normal_speed_jet : Prop :=
  ∀ (points : Cartan.Field (Cartan.Vec 3)) (param logq label : ℝ), 0 < param → ContDiffAt ℝ 2 (Function.uncurry points) (logq, label) → Cartan.FoldedContactGram.Frame points param logq label → ∀ time meridian : ℝ, let fiber := Cartan.FoldedChamberHessianFiber.dataAt points param logq label; -(Cartan.FoldedSlabCenterJet.normalAcceleration points param logq label time meridian) = Cartan.FoldedSlabDistanceFrame.timeEntry points param logq label * time ^ 2 - 2 * fiber.gradient * time * meridian - fiber.curv 0 * meridian ^ 2

end Cartan.Spec
