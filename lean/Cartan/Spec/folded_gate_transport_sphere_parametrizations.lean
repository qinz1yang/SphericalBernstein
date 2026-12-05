import Cartan.Defs
import Cartan.Lib.FoldedGateImages

namespace Cartan.Spec

/-- A continuous path of smooth sphere images with smooth normal-graph subsequence convergence admits jointly continuous parametrizations by smooth embeddings starting at any specified parametrization of the initial image. -/
def folded_gate_transport_sphere_parametrizations : Prop :=
  ∀ (dim : ℕ) (gate : Set (unitInterval × Cartan.FoldedGateImages.Surface dim)), Cartan.FoldedGateImages.SmoothUpgrade dim gate → (∀ point : gate, ∃ map : Cartan.SharpContinuation.SphereMap dim, Cartan.Round.Embedding (dim := dim + 4) map ∧ Set.range map = (point.val.2 : Set _)) → ∀ (path : ContinuousMap unitInterval gate) (initial : Cartan.SharpContinuation.SphereMap dim), Cartan.Round.Embedding (dim := dim + 4) initial → Set.range initial = ((path 0).val.2 : Set _) → ∃ family : unitInterval → Cartan.SharpContinuation.SphereMap dim, Continuous (Function.uncurry family) ∧ family 0 = initial ∧ ∀ time, Cartan.Round.Embedding (dim := dim + 4) (family time) ∧ Set.range (family time) = ((path time).val.2 : Set _)

end Cartan.Spec
