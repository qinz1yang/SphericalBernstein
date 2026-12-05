import Cartan.Defs
import Cartan.Lib.PhysicalDistanceBochnerForms
import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.Spec

/-- The gate puts each graph point inside the inner tube. Use the unique graph foot to identify the frozen energy with the energy of any ambient tube coordinate. -/
def physical_bochner_tube_coordinate_energy : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.PhysicalTubeTransfer.AmbientField k) (height : Cartan.PhysicalDistanceHomotopy.Height k) (distance : Cartan.Vec (k + 6) → ℝ), Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → Cartan.PhysicalDistanceBochnerForms.TubeCoordinate k center normal distance → Set.EqOn (Cartan.PhysicalChordGauge.energy k center normal height) (Cartan.PhysicalDistanceBochnerForms.gaugeEnergy (Cartan.PhysicalChordGauge.graphSet k center normal height) distance 160) (Cartan.PhysicalChordGauge.graphSet k center normal height)

end Cartan.Spec
