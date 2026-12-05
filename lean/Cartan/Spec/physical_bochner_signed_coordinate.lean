import Cartan.Defs
import Cartan.Lib.PhysicalDistanceBochnerForms

namespace Cartan.Spec

/-- Extend the signed tube coordinate to an ambient C³ scalar with the unit ray as its gradient on the inner tube. On the gated graph its projected gradient and value give precisely the frozen energy. -/
def physical_bochner_signed_coordinate : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (height : Cartan.PhysicalDistanceHomotopy.Height k), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → ∃ distance : Cartan.Vec (k + 6) → ℝ, Cartan.PhysicalDistanceBochnerForms.TubeCoordinate k center normal distance ∧ Set.EqOn (Cartan.PhysicalChordGauge.energy k center normal height) (Cartan.PhysicalDistanceBochnerForms.gaugeEnergy (Cartan.PhysicalChordGauge.graphSet k center normal height) distance 160) (Cartan.PhysicalChordGauge.graphSet k center normal height)

end Cartan.Spec
