import Cartan.Defs
import Cartan.Lib.CartanOrbitSection

namespace Cartan.Spec

/-- The complement of a connected closed cooriented hypersurface has two domains with frontier equal to the hypersurface. If the involution preserves the hypersurface and reverses its normal, it exchanges the domains. -/
def cartan_coorientation_side_exchange : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (surface : Set (Cartan.Sphere (k + 5))) normal, Cartan.Round.ClosedSurface (k + 4) surface → IsConnected surface → Cartan.sigma '' surface = surface → Cartan.Round.UnitNormal (k + 4) (Cartan.Round.inSpace surface) normal → (∀ point ∈ surface, normal (Cartan.sigma point).val = -Cartan.Polar.reflectVector k (normal point.val)) → Cartan.exchangesSides surface

end Cartan.Spec
