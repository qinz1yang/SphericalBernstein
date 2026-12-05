import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- For every smooth Euclidean vector field there is a jointly smooth family of sphere diffeomorphisms, indexed by all real times and starting at the identity, whose initial velocity at each point of the sphere is the tangential projection of the field. -/
def round_sphere_projected_field_admissible_flow : Prop :=
  ∀ (k : ℕ) (field : Cartan.Round.Space (k + 6) → Cartan.Round.Space (k + 6)), ContDiff ℝ Cartan.Round.smoothOrder field → ∃ flow : ℝ → Diffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 5)))) (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 5)))) (Cartan.Sphere (k + 5)) (Cartan.Sphere (k + 5)) Cartan.Round.smoothOrder, (∀ point, flow 0 point = point) ∧ ContMDiff ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 5))))) (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 5)))) Cartan.Round.smoothOrder (fun pair : ℝ × Cartan.Sphere (k + 5) => flow pair.1 pair.2) ∧ ∀ point : Cartan.Sphere (k + 5), HasDerivAt (fun time : ℝ => ((flow time point).val : Cartan.Round.Space (k + 6))) (field point.val - inner ℝ (field point.val) point.val • point.val) 0

end Cartan.Spec
