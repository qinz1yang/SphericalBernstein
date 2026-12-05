import Cartan.Defs
import Cartan.Lib.FoldedSharpCenterForceCoordinates

namespace Cartan.Spec

/-- The weighted physical center profile is differentiable on the open half chamber. The zero-ray trace transported along any regular ray has its absolute value, for both signed times and both reflected chambers. -/
def folded_sharp_center_regular_trace_profile : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → let profile := Cartan.FoldedSlabTraceCoordinates.weightedCenter dim param sectionMap; DifferentiableOn ℝ (Function.uncurry profile) (Set.univ ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 6)) ∧ ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∀ field : Cartan.AngularCylinder.Point 6 → ℝ, Cartan.FoldedSharpParallelRayLaws.CenterOnRays param sectionMap graph field → Cartan.FoldedSharpCenterForceCoordinates.OnRegularRays param sectionMap (fun logq label _ point => |field point| = |profile logq label|)

end Cartan.Spec
