import Cartan.Defs
import Cartan.Lib.PhysicalDistanceChamberVariation

namespace Cartan.Spec

/-- The chamber area integral along an affine jet path has derivative given by the variation integral when the initial height lies in the closed gate strip on the chamber. Apply the mean-value bound and dominated convergence on the finite rectangle. -/
def cartan_physical_distance_chamber_integral_deriv : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter), Cartan.PhysicalDistanceChamberVariation.RegularSection dim center → Cartan.PhysicalDistanceChamberVariation.ControlledDensity dim center → ∀ (field test : Cartan.PhysicalDistanceJetFields.JetField (dim + 6)), (∀ label ∈ Cartan.PhysicalChamberForms.chamber, |(field (Cartan.PhysicalDistanceChamberVariation.foot dim center label)).1| ≤ 1 / 320000) → HasDerivAt (fun step : ℝ => Cartan.PhysicalDistanceChamberVariation.graphIntegral dim center (field + step • test)) (Cartan.PhysicalDistanceChamberVariation.variationIntegral dim center test field) 0

end Cartan.Spec
