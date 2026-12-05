import Cartan.Defs
import Cartan.Spec.round_stereographic_minimal_graph_smooth
import Cartan.Lib.RoundNormalTube
import Cartan.Lib.EuclidVarDivergence

namespace Cartan.Spec

/-- Given scalar stereographic regularity, a C² embedded sphere with radial Euclidean mean curvature vector equal to minus its dimension times position has smooth image patches at every point. -/
def round_c2_radial_mean_image_regularity : Prop :=
  Cartan.Spec.round_stereographic_minimal_graph_smooth → ∀ (dim : ℕ), 2 < dim → ∀ rough : Cartan.Sphere dim → Cartan.Sphere (dim + 1), Manifold.IsSmoothEmbedding (modelWithCornersSelf ℝ (Cartan.Vec dim)) (modelWithCornersSelf ℝ (Cartan.Vec (dim + 1))) 2 rough → let image := Cartan.Round.inSpace (Set.range rough); (∀ point ∈ image, Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold.meanCurvatureT image point = -(dim : ℝ) • point) → Cartan.Round.Regular dim image

end Cartan.Spec
