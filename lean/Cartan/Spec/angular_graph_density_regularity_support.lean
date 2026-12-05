import Cartan.Defs
import Cartan.Lib.AngularGraphAreaFactors

namespace Cartan.Spec

/-- The graph density is jointly twice continuously differentiable near each base point at zero amplitude. Off the closed support of the height it is constant in amplitude. -/
def angular_graph_density_regularity_support : Prop :=
  ∀ (dim : ℕ) (domain : Set (Cartan.Angular.Parameter dim)) (position normal : Cartan.Angular.Family dim) (height : Cartan.Angular.Parameter dim → ℝ), IsOpen domain → Cartan.Angular.RegularFamily domain position normal → ContDiff ℝ Cartan.Round.smoothOrder height → (∀ point ∈ domain, ContDiffAt ℝ 2 (fun pair : ℝ × Cartan.Angular.Parameter dim => Cartan.Angular.GraphArea.graphDensity position normal height pair.2 pair.1) (0, point)) ∧ (∀ point ∈ domain, point ∉ tsupport height → ∀ amplitude, Cartan.Angular.GraphArea.graphDensity position normal height point amplitude = Cartan.Angular.GraphArea.graphDensity position normal height point 0)

end Cartan.Spec
