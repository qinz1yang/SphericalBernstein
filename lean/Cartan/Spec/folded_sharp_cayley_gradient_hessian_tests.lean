import Cartan.Defs
import Cartan.Lib.FoldedSharpDistanceCharts

namespace Cartan.Spec

/-- On a regular signed ray, an inverse height entry bound and a Hessian quadratic form bound imply the gradient and bilinear Hessian tests for any presentation, rotation and time sheet. -/
def folded_sharp_cayley_gradient_hessian_tests : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ (sectionMap : Cartan.Field (Cartan.Vec 4)) (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∀ logq label amplitude : ℝ, |label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |amplitude| < 1 / 2 ^ 22 → let points := Cartan.Folded.sectionSlice sectionMap; let metric := Cartan.tubeMetric points param; let coord : Cartan.Coords 6 := ![logq, label, amplitude, 0, 0, 0]; ContDiffAt ℝ 3 (Cartan.tubeChart points) coord → (metric coord).PosDef → ∀ speed curvature : ℝ, 0 ≤ speed → 0 ≤ curvature → (metric coord)⁻¹ 2 2 ≤ speed ^ 2 → (∀ weights, |Cartan.quadratic (Cartan.FoldedSharpDistanceCharts.heightHessian metric coord) weights| ≤ curvature * Cartan.quadratic (metric coord) weights) → ∀ (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (time : ℝ), |time| = Cartan.AngularCylinder.stripTime param (Real.exp logq) → let point : Cartan.AngularCylinder.Point 6 := (time, Cartan.FoldedSharpLevelCoordinates.orbitRay sectionMap rotation logq label amplitude); Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad graph.distance point) ≤ speed ∧ Cartan.AngularCylinder.hessianBound graph.distance point curvature

end Cartan.Spec
