import Cartan.Defs
import Cartan.Lib.SheetLimitNormalCoordinates

namespace Cartan.Spec

/-- A smooth round unit normal on the embedded sphere gives smooth foot and angle coordinates on an open Euclidean neighborhood by radial projection onto the round tube. -/
def embedded_sphere_round_tube_coordinates : Prop :=
  ∀ (dim : ℕ) (limit : Cartan.FoldedGateImages.Surface dim) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedCenterPreparation.SphereImage dim (limit : Set (Cartan.Sphere (dim + 5))) → Cartan.Round.UnitNormal (dim + 4) (Cartan.SheetLimitNormalCoordinates.carrier limit) normal → Nonempty (Cartan.SheetLimitNormalCoordinates.Tube limit normal)

end Cartan.Spec
