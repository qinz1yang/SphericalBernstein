import Cartan.Defs
import Cartan.Lib.AxialInteriorNormalTrace

namespace Cartan.Spec

/-- For a nonempty compact reflected double, regularity of the lift and its interior normal trace identify full ambient stationarity with vanishing of the positive-height force. -/
def axial_compact_lift_stationarity_from_trace : Prop :=
  Cartan.Round.StationarityCriterion → ∀ dim : ℕ, 4 ≤ dim → ∀ (surface : Set (Cartan.Sphere 6)) normal, Cartan.Axial.Reflected surface normal → Cartan.Round.Regular (dim + 4) (Cartan.Round.inSpace (Cartan.Axial.lift dim surface)) → Cartan.Axial.InteriorLiftNormalTrace dim surface normal → surface.Nonempty → IsCompact surface → (Cartan.stationary (Cartan.Axial.lift dim surface) ↔ ∀ point ∈ Cartan.Axial.positivePart surface, Cartan.Axial.force (Cartan.Axial.parameter dim) surface normal point = 0)

end Cartan.Spec
