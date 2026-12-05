import Cartan.Defs
import Cartan.Lib.FoldedSharpDistanceCharts

namespace Cartan.Spec

/-- On a regular signed ray the third covariant derivative contraction bounds the cylinder third derivative test. The last two ambient vectors are tangent at the test point and the first vector is arbitrary. -/
def folded_sharp_cayley_third_test : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ (sectionMap : Cartan.Field (Cartan.Vec 4)) (height : Cartan.Field ℝ) (graph : Cartan.AngularCylinder.LevelGraph 6), Cartan.FoldedSharpLevelCoordinates.Presentation param sectionMap height graph → ∀ logq label amplitude : ℝ, |label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |amplitude| < 1 / 2 ^ 22 → let points := Cartan.Folded.sectionSlice sectionMap; let metric := Cartan.tubeMetric points param; let coord : Cartan.Coords 6 := ![logq, label, amplitude, 0, 0, 0]; ContDiffAt ℝ 3 (Cartan.tubeChart points) coord → (metric coord).PosDef → ∀ thirdSize : ℝ, 0 ≤ thirdSize → Cartan.FoldedSharpDistanceCharts.heightThirdSq metric coord ≤ thirdSize ^ 2 → ∀ (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (time : ℝ), |time| = Cartan.AngularCylinder.stripTime param (Real.exp logq) → Cartan.AngularCylinder.thirdBound graph.distance (time, Cartan.FoldedSharpLevelCoordinates.orbitRay sectionMap rotation logq label amplitude) thirdSize

end Cartan.Spec
