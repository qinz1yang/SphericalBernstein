import Cartan.Defs
import Cartan.Lib.CartanOrbitSection

namespace Cartan.Spec

/-- On a connected regular spherical hypersurface preserved by reflection, reversal of a smooth unit normal at one point implies reversal everywhere. -/
def cartan_connected_reflection_normal_sign : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.Round.ClosedSurface (dim + 4) surface → IsConnected surface → Cartan.sigma '' surface = surface → Cartan.Round.UnitNormal (dim + 4) (Cartan.Round.inSpace surface) normal → (∃ point ∈ surface, normal (Cartan.sigma point).val = -Cartan.Polar.reflectVector dim (normal point.val)) → ∀ point ∈ surface, normal (Cartan.sigma point).val = -Cartan.Polar.reflectVector dim (normal point.val)

end Cartan.Spec
