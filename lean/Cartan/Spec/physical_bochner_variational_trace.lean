import Cartan.Defs
import Cartan.Lib.PhysicalDistanceBochnerForms

namespace Cartan.Spec

/-- Signed first variation gives three bounds for the graph mean curvature. Its squared Euclidean norm is at most (k + 4)² + 1, its spherical component has norm at most twice the row trace cap, and its pairing with the unit ray differs from the center trace at the same foot by at most that cap. -/
def physical_bochner_variational_trace : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ (time : Set.Icc (0 : ℝ) 1) (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.Solves k center (time : ℝ) height → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → Cartan.PhysicalChordGauge.GraphFacts k center normal height → ∀ distance : Cartan.Vec (k + 6) → ℝ, Cartan.PhysicalDistanceBochnerForms.TubeCoordinate k center normal distance → Cartan.PhysicalDistanceBochnerForms.LeafBounds k center normal distance → Cartan.PhysicalDistanceBochnerForms.GraphTraceBounds k center normal height

end Cartan.Spec
