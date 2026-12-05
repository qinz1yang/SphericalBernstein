import Cartan.Defs
import Cartan.Lib.AngularSlopeBochner

namespace Cartan.Spec

/-- Binding decay and closedness give an attained maximum of the penalized slope energy on a nonempty regular level graph, including the case of zero energy. -/
def angular_slope_energy_attains_maximum : Prop :=
  ∀ (size : ℕ) (graph : Cartan.AngularCylinder.LevelGraph size) (scale : ℝ), graph.carrier.Nonempty → IsClosed graph.carrier → (∀ point ∈ graph.carrier, graph.positivePairing point) → Cartan.AngularCylinder.bindingDecay graph → ∃ point ∈ graph.carrier, IsMaxOn (graph.slopeEnergy scale) graph.carrier point

end Cartan.Spec
