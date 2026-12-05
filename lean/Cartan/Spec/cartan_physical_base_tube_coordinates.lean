import Cartan.Defs
import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.Spec

/-- For the sampled base with ordered chord support, the points E(P,t) = cos(t) P + sin(t) N(P), with P on the base and |t| < arctan(1/49), form an open region of the ambient sphere. There are foot and signed-distance functions smooth on this region satisfying foot(E(P,t)) = P and distance(E(P,t)) = t for every such P and t. -/
def cartan_physical_base_tube_coordinates : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (base : Cartan.PhysicalTubeTransfer.Parametrization k) (baseNormal : Cartan.PhysicalTubeTransfer.AmbientField k), (k = 4 ∨ k = 6) → Cartan.baseBounds k center → Cartan.PhysicalTubeTransfer.BaseFrame k center base baseNormal → Cartan.PhysicalTubeTransfer.OrderedSupport center → Cartan.Round.TubeCoordinates (Set.range base) baseNormal (Real.arctan (1 / 49))

end Cartan.Spec
