import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- The initial velocity of a jointly smooth family of sphere diffeomorphisms starting at the identity is the tangential projection, at every point of the sphere, of some smooth Euclidean vector field. -/
def round_sphere_flow_tangent_velocity_extension : Prop :=
  ∀ (k : ℕ) (flow : ℝ → Diffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 5)))) (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 5)))) (Cartan.Sphere (k + 5)) (Cartan.Sphere (k + 5)) Cartan.Round.smoothOrder), (∀ point, flow 0 point = point) → ContMDiff ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 5))))) (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 5)))) Cartan.Round.smoothOrder (fun pair : ℝ × Cartan.Sphere (k + 5) => flow pair.1 pair.2) → ∃ field : Cartan.Round.Space (k + 6) → Cartan.Round.Space (k + 6), ContDiff ℝ Cartan.Round.smoothOrder field ∧ ∀ point : Cartan.Sphere (k + 5), HasDerivAt (fun time : ℝ => ((flow time point).val : Cartan.Round.Space (k + 6))) (field point.val - inner ℝ (field point.val) point.val • point.val) 0

end Cartan.Spec
