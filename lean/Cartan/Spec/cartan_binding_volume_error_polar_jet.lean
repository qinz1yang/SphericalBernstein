import Cartan.Defs
import Cartan.Lib.FoldedBindingCollar

namespace Cartan.Spec

/-- For a smooth force matching the center trace, the uncut volume error satisfies CollarJet on a uniform collar, with zero center value, differentiability, bounds linear in physical radius on its value and first partials, and zero orbit partials. The proof obtains these estimates by factoring the error as physical radius times a smooth polar function. -/
def cartan_binding_volume_error_polar_jet : Prop :=
  ∀ (dim : ℕ) (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)), 0 < param → Cartan.FoldedBindingCollar.PolarFrame param sectionMap → Cartan.FoldedBindingCollar.CurvatureExtension param sectionMap → ∀ core : Cartan.Vec (dim + 6) → ℝ, ContDiff ℝ (⊤ : ENat) core → Cartan.FoldedBindingCollar.CenterTrace param sectionMap core → Cartan.FoldedBindingCollar.CollarJet param (Cartan.Folded.volumeError param sectionMap core)

end Cartan.Spec
