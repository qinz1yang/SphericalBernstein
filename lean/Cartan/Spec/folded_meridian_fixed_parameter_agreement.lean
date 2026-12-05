import Cartan.Defs
import Cartan.Lib.FoldedMeridianPresentation
import Cartan.Lib.PolarOrthogonalActions

namespace Cartan.Spec

/-- At a common positive latitude and chamber label, different presentations of a source point have the same physical value, including at repeated eigenvalues and where the axial factor vanishes. -/
def folded_meridian_fixed_parameter_agreement : Prop :=
  ∀ (data : Cartan.MovingData) (dim : ℕ) (param : ℝ) (rows : Cartan.Folded.BandRows) (point : Cartan.Sphere (dim + 4)) (beta label : ℝ), beta ∈ Set.Icc (0 : ℝ) (Real.pi / 2) → beta ≠ 0 → label ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) → ∀ (axis otherAxis : Cartan.Vec dim) (rotation otherRotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ), Cartan.FoldedMeridianPresentation.Presents point beta label axis rotation → Cartan.FoldedMeridianPresentation.Presents point beta label otherAxis otherRotation → let physical := Cartan.Folded.dilatedSection param (Cartan.Folded.roundSection data rows); Cartan.FoldedMeridianPresentation.image physical beta label axis rotation = Cartan.FoldedMeridianPresentation.image physical beta label otherAxis otherRotation

end Cartan.Spec
