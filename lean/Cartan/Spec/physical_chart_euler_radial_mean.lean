import Cartan.Defs
import Cartan.Lib.PhysicalSchauderVariation
import Cartan.Lib.EuclidVarDivergence

namespace Cartan.Spec

/-- On a C² short graph satisfying the time-one Euler equation in each center patch, the Euclidean mean curvature vector at each image point equals minus the hypersurface dimension times that point. -/
def physical_chart_euler_radial_mean : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ height : Cartan.PhysicalDistanceHomotopy.Height k, ContDiff ℝ 2 height → Cartan.PhysicalSchauderVariation.inTube k center height → (∀ patch : Cartan.PhysicalSchauderAtlas.Patch (k + 4) (k + 6) (Cartan.PhysicalDistanceSchauder.centerSet k center), Cartan.PhysicalSchauderAtlas.ChartEquation patch.chart normal 1 (height ∘ patch.chart) (Cartan.PhysicalSchauderAtlas.ball (k + 4) 2)) → let image := Cartan.Round.inSpace (Cartan.Round.graph (Cartan.PhysicalSignedTube.surface k center) normal height); ∀ point ∈ image, Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold.meanCurvatureT image point = -((k + 4 : ℕ) : ℝ) • point

end Cartan.Spec
