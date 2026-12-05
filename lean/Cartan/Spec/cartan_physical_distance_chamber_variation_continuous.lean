import Cartan.Defs
import Cartan.Lib.PhysicalDistanceChamberVariation

namespace Cartan.Spec

/-- The integral of the fiber derivative with the height component clamped to the gate strip is continuous in the compact-open topology for every continuous test jet. -/
def cartan_physical_distance_chamber_variation_continuous : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter), Cartan.PhysicalDistanceChamberVariation.RegularSection dim center → Cartan.PhysicalDistanceChamberVariation.ControlledDensity dim center → ∀ (test : Cartan.PhysicalDistanceJetFields.JetField (dim + 6)), Continuous (Cartan.PhysicalDistanceChamberVariation.variationIntegral dim center test)

end Cartan.Spec
