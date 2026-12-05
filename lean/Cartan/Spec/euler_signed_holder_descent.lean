import Cartan.Defs
import Cartan.Lib.EulerHolderTaylor

namespace Cartan.Spec

/-- An eventually signed ambient field with local order-zero Hölder Taylor bounds descends to a continuously differentiable germ in every faithful order-zero trace space. -/
def euler_signed_holder_descent : Prop :=
  ∀ (Input : Type) [NormedAddCommGroup Input] [NormedSpace ℝ Input] (k : ℕ) (center : Cartan.PhysicalCenter) (target : Cartan.PhysicalDistanceSchauder.TraceSpace k center 0) (field : Input → Cartan.PhysicalDistanceHomotopy.Height k) (base : Input), Cartan.EulerHolderTaylor.HasTaylorBounds Set.univ field base → Filter.Eventually (fun param => Cartan.PhysicalDistanceSchauder.SignedTrace k center (field param)) (nhds base) → ∃ residual : Input → target.Carrier, ContDiffAt ℝ 1 residual base ∧ Filter.Eventually (fun param => Set.EqOn (target.rep (residual param)) (field param) (Cartan.PhysicalDistanceSchauder.centerSet k center)) (nhds base)

end Cartan.Spec
