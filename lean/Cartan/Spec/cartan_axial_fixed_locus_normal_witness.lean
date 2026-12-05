import Cartan.Defs
import Cartan.Lib.CartanOrbitSection

namespace Cartan.Spec

/-- If a regular spherical hypersurface contains the axial fixed locus, its unit normal lies in the negative eigenspace at a point of that locus. -/
def cartan_axial_fixed_locus_normal_witness : Prop :=
  ∀ (dim : ℕ), 1 ≤ dim → ∀ (surface : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.Round.ClosedSurface (dim + 4) surface → Cartan.Round.UnitNormal (dim + 4) (Cartan.Round.inSpace surface) normal → {point : Cartan.Sphere (dim + 5) | Cartan.sigma point = point} ⊆ surface → ∃ point ∈ surface, Cartan.sigma point = point ∧ Cartan.Polar.reflectVector dim (normal point.val) = -(normal point.val)

end Cartan.Spec
