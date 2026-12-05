import Cartan.Defs
import Cartan.Lib.AxialInteriorNormalTrace

namespace Cartan.Spec

/-- At positive height the displayed lifted normal is a spherical unit normal in every target patch. Its trace equals the source force multiplied by the dilation length and divided by the normal length. -/
def axial_rotated_link_normal_trace : Prop :=
  ∀ dim : ℕ, 4 ≤ dim → ∀ (surface : Set (Cartan.Sphere 6)) normal, Cartan.Axial.Reflected surface normal → Cartan.Axial.InteriorLiftNormalTrace dim surface normal

end Cartan.Spec
