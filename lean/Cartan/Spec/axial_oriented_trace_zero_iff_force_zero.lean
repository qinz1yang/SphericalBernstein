import Cartan.Defs
import Cartan.Lib.AxialInteriorNormalTrace

namespace Cartan.Spec

/-- At a positive-height lift, the prescribed lifted normal is a unit spherical normal in every target patch. Its mean is zero exactly when the selected source force is zero. -/
def axial_oriented_trace_zero_iff_force_zero : Prop :=
  ∀ (dim : ℕ), 4 ≤ dim → ∀ (surface : Set (Cartan.Sphere 6)) (normal : Cartan.Round.Space 7 → Cartan.Round.Space 7), Cartan.Axial.Reflected surface normal → Cartan.Axial.InteriorLiftNormalTrace dim surface normal → ∀ point ∈ Cartan.Axial.positivePart surface, ∀ direction : Cartan.Round.Space dim, ‖direction‖ = 1 → ∀ target : Cartan.Round.Patch (dim + 4) (dim + 6), target.At (Cartan.Round.inSpace (Cartan.Axial.lift dim surface)) (Cartan.Axial.liftPoint (Cartan.Axial.parameter dim) point direction) → let liftedNormal := Cartan.Axial.liftNormal (Cartan.Axial.parameter dim) (normal point) direction; Cartan.Round.NormalAt target liftedNormal ∧ (Cartan.Round.mean target.chart target.base liftedNormal = 0 ↔ Cartan.Axial.force (Cartan.Axial.parameter dim) surface normal point = 0)

end Cartan.Spec
