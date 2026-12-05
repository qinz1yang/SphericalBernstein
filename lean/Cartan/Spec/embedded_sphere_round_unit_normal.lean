import Cartan.Defs
import Cartan.Lib.SheetLimitNormalCoordinates

namespace Cartan.Spec

/-- An embedded standard sphere of codimension one in the round sphere admits a smooth round unit normal in the sense of every embedded patch. -/
def embedded_sphere_round_unit_normal : Prop :=
  ∀ (dim : ℕ) (limit : Cartan.FoldedGateImages.Surface dim), Cartan.FoldedCenterPreparation.SphereImage dim (limit : Set (Cartan.Sphere (dim + 5))) → ∃ normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6), Cartan.Round.UnitNormal (dim + 4) (Cartan.SheetLimitNormalCoordinates.carrier limit) normal

end Cartan.Spec
