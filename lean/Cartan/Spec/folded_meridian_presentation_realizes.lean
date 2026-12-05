import Cartan.Defs
import Cartan.Lib.FoldedMeridianPresentation
import Cartan.Lib.PolarOrthogonalActions

namespace Cartan.Spec

/-- Any latitude, label, unit axial vector and rotation present a point of the source sphere. -/
def folded_meridian_presentation_realizes : Prop :=
  ∀ (dim : ℕ) (beta label : ℝ) (axis : Cartan.Vec dim), ‖axis‖ = 1 → ∀ rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ point : Cartan.Sphere (dim + 4), Cartan.FoldedMeridianPresentation.Presents point beta label axis rotation

end Cartan.Spec
