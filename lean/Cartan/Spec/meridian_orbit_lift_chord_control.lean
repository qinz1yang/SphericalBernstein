import Cartan.Defs
import Cartan.Lib.FoldedLiftChamberChords
import Cartan.Lib.FoldedOrbitLift

namespace Cartan.Spec

/-- For an arbitrary meridian lift, local meridian chord control and axial and eigenvalue gap comparisons imply local chord control on the source sphere wherever its matrix is nonzero. This includes arbitrary changes of eigenframe at a double eigenvalue. -/
def meridian_orbit_lift_chord_control : Prop :=
  ∀ (dim : ℕ) (physical : Cartan.Field (Cartan.Vec 4)), (∀ site ∈ Cartan.FoldedLiftChords.chamber, Cartan.FoldedLiftChords.LowerChordWithinAt (Function.uncurry physical) Cartan.FoldedLiftChords.chamber site) → (∀ site ∈ Cartan.FoldedLiftChords.chamber, Cartan.FoldedLiftChords.OrbitScaleAt physical site) → ∀ lift : Cartan.Sphere (dim + 4) → Cartan.Sphere (dim + 5), Cartan.FoldedOrbitLift.IsMeridianLift physical lift → ∀ point, Cartan.FoldedOrbitLift.matrixPart point ≠ 0 → Cartan.FoldedLiftChords.LowerChordWithinAt lift Set.univ point

end Cartan.Spec
