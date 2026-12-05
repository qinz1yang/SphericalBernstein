import Cartan.Defs
import Cartan.Lib.RoundGramVariation

namespace Cartan.Spec

/-- At any regular spherical patch the reference Gram matrix is positive definite. For every time the graph density ratio equals the explicit matrix model obtained from the shape operator and the speed covector at the base point. -/
def round_patch_normal_graph_gram_model : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 1))) (normal : Cartan.Round.Space (dim + 2) → Cartan.Round.Space (dim + 2)) (speed : Cartan.Round.Space (dim + 2) → ℝ), Cartan.Round.UnitNormal dim (Cartan.Round.inSpace surface) normal → Cartan.Round.SmoothAlong dim (Cartan.Round.inSpace surface) speed → ∀ (point : Cartan.Round.Space (dim + 2)) (patch : Cartan.Round.Patch dim (dim + 2)), patch.At (Cartan.Round.inSpace surface) point → (Cartan.Round.metric patch.chart patch.base).PosDef ∧ Cartan.RoundGramVariation.patchRatio patch normal speed = Cartan.RoundGramVariation.matrixRatio (Cartan.Round.metric patch.chart patch.base) (Cartan.Round.shape patch.chart patch.base (normal point)) (speed point) (Cartan.Round.first (speed ∘ patch.chart) patch.base)

end Cartan.Spec
