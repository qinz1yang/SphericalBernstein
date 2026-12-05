import Cartan.Defs
import Cartan.Lib.PhysicalDistanceChamberVariation

namespace Cartan.Spec

/-- A signed tube supplies bounded continuous coefficients on the open chamber, and its section feet lie on the center. For any ambient C² height the frozen graph area equals the integral of the algebraic first-jet density. -/
def cartan_physical_distance_chamber_jet_representation : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), (dim = 4 ∨ dim = 6) → Cartan.PhysicalSignedTube.SignedTube dim center normal → Cartan.PhysicalDistanceChamberVariation.RegularSection dim center ∧ (∀ label ∈ Cartan.PhysicalChamberForms.chamber, Cartan.PhysicalDistanceChamberVariation.foot dim center label ∈ Cartan.Round.inSpace (Cartan.PhysicalSignedTube.surface dim center)) ∧ (∀ (height : Cartan.PhysicalDistanceHomotopy.Height dim) (regular : ContDiff ℝ 2 height), Cartan.PhysicalDistanceHomotopy.graphArea dim center height = Cartan.PhysicalDistanceChamberVariation.graphIntegral dim center (Cartan.PhysicalDistanceJetFields.ofHeight height regular))

end Cartan.Spec
