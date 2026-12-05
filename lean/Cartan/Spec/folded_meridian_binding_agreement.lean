import Cartan.Defs
import Cartan.Lib.FoldedMeridianPresentation

namespace Cartan.Spec

/-- At the binding the physical value for a fixed axial vector is independent of the label and rotation. -/
def folded_meridian_binding_agreement : Prop :=
  ∀ (data : Cartan.MovingData) (dim : ℕ) (param : ℝ), 0 < param → ∀ (rows : Cartan.Folded.BandRows) (label otherLabel : ℝ) (axis : Cartan.Vec dim) (rotation otherRotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ), let physical := Cartan.Folded.dilatedSection param (Cartan.Folded.roundSection data rows); Cartan.FoldedMeridianPresentation.image physical 0 label axis rotation = Cartan.FoldedMeridianPresentation.image physical 0 otherLabel axis otherRotation

end Cartan.Spec
