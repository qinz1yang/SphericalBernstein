import Cartan.Defs
import Cartan.Lib.PhysicalDistanceMassForms

namespace Cartan.Spec

/-- Integration of the chamber bounds converts center squared mass to potential energy and center energy to the graph integral of the squared distance gauge. -/
def cartan_physical_distance_graph_energy_comparison : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ model : Cartan.PhysicalDistanceMassForms.FiberModel k, Cartan.PhysicalDistanceMassForms.ModelAgrees model center → Cartan.PhysicalDistanceMassForms.HasFiberEstimates (k + 4) → ∀ height : Cartan.PhysicalDistanceMassForms.SignedHeight k center, Cartan.PhysicalDistanceHomotopy.Gate k center height.val (1 / 2000) → Cartan.PhysicalDistanceMassForms.potentialEnergy height ≤ 4393 * Cartan.PhysicalDistanceMassForms.massPair height height ∧ Cartan.PhysicalDistanceHomotopy.distanceMass k center height.val ≤ (33 / 32) * ((1000 / 999 : ℝ) ^ 2 * Cartan.PhysicalDistanceMassForms.gradientEnergy height + 160 ^ 2 * Cartan.PhysicalDistanceMassForms.massPair height height)

end Cartan.Spec
