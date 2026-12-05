import Cartan.Defs
import Cartan.Lib.FoldedSharpCenterForceCoordinates

namespace Cartan.Spec

/-- A differentiable chamber profile and an ambient continuously differentiable field with equal magnitudes on regular rays have the same differential length in the offset metric, including at zeros of the profile. -/
def folded_sharp_center_chart_gradient_length : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∀ (profile : Cartan.Field ℝ) (field : Cartan.AngularCylinder.Point 6 → ℝ), DifferentiableOn ℝ (Function.uncurry profile) (Set.univ ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 6)) → ContDiffOn ℝ 1 field graph.tube → Cartan.FoldedSharpCenterForceCoordinates.OnRegularRays param sectionMap (fun logq label _ point => |field point| = |profile logq label|) → Cartan.FoldedSharpCenterForceCoordinates.OnRegularRays param sectionMap (fun logq label offset point => Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad field point) = Cartan.FoldedSharpCenterForceCoordinates.chartSlope param sectionMap profile logq label offset)

end Cartan.Spec
