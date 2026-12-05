import Cartan.Defs
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- The image of a smooth embedding of the standard sphere as a spherical hypersurface is closed, regular and connected and carries a smooth spherical unit normal. -/
def cartan_embedded_sphere_image_unit_normal : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))), Cartan.FoldedCenterPreparation.SphereImage dim surface → Cartan.Round.ClosedSurface (dim + 4) surface ∧ IsConnected surface ∧ ∃ normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6), Cartan.Round.UnitNormal (dim + 4) (Cartan.Round.inSpace surface) normal

end Cartan.Spec
