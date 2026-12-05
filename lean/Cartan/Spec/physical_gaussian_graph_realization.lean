import Cartan.Defs
import Cartan.Lib.PhysicalChordGauge

namespace Cartan.Spec

/-- For the original signed gated height, the compact embedded C² graph has continuous squared distance gauge with integral equal to distanceMass, its normalized area satisfies the row ceiling, and its pointwise squared gauge bound is equivalent to both clauses of the gate at each nonnegative radius. For every other signed C² height whose absolute value is strictly below 1/1024 everywhere on the center, its normalized graph area equals graphArea for that height. -/
def physical_gaussian_graph_realization : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (height : Cartan.PhysicalDistanceHomotopy.Height k), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → Cartan.PhysicalChordGauge.GraphFacts k center normal height

end Cartan.Spec
