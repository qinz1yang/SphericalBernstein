import Cartan.Defs
import Cartan.Lib.FoldedSharpParallelRayLaws

namespace Cartan.Spec

/-- At each signed time over a finite log radius, the parallel trace changes from the foot by the offset times the regular tube coefficient. The identity persists at the seam and focal labels for every continuously differentiable representative. -/
def folded_sharp_signed_ray_trace_increment : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; ∀ (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∀ quotient : Cartan.AngularCylinder.Point 6 → ℝ, ContDiffOn ℝ 1 quotient graph.tube → Cartan.FoldedSharpParallelRayLaws.LevelOnRegularRays param sectionMap quotient → ∀ logq label, label ∈ Cartan.SharpContinuation.labels → ∀ amplitude : ℝ, |amplitude| < 1 / 2 ^ 22 → ∀ (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (time : ℝ), |time| = Cartan.AngularCylinder.stripTime param (Real.exp logq) → let ray := fun offset => (time, Cartan.FoldedSharpLevelCoordinates.orbitRay sectionMap rotation logq label offset); let trace := Cartan.AngularCylinder.parallelTrace (Cartan.AngularCylinder.radialDrift param) graph.distance; trace (ray amplitude) = trace (ray 0) + amplitude * quotient (ray amplitude))

end Cartan.Spec
