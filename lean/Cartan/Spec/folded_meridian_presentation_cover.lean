import Cartan.Defs
import Cartan.Lib.FoldedMeridianPresentation
import Cartan.Lib.PolarOrderedDiagonalization

namespace Cartan.Spec

/-- Every point of the source sphere has a presentation with a unit axial vector and with latitude and label in the closed chamber. -/
def folded_meridian_presentation_cover : Prop :=
  ∀ (dim : ℕ), 0 < dim → ∀ point : Cartan.Sphere (dim + 4), ∃ beta ∈ Set.Icc (0 : ℝ) (Real.pi / 2), ∃ label ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6), ∃ axis : Cartan.Vec dim, ‖axis‖ = 1 ∧ ∃ rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ, Cartan.FoldedMeridianPresentation.Presents point beta label axis rotation

end Cartan.Spec
