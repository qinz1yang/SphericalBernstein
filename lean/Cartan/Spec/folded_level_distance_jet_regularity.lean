import Cartan.Defs
import Cartan.Lib.FoldedParallelLevelJet

namespace Cartan.Spec

/-- The explicit scalar contraction of the distance derivatives is continuously differentiable throughout the open ambient tube, including at zero distance. -/
def folded_level_distance_jet_regularity : Prop :=
  ∀ (graph : Cartan.AngularCylinder.LevelGraph 6), ContDiffOn ℝ 1 (Cartan.FoldedParallelLevelJet.coefficient graph.distance) graph.tube

end Cartan.Spec
