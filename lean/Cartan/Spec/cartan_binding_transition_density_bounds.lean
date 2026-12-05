import Cartan.Defs
import Cartan.Lib.FoldedBindingCollar

namespace Cartan.Spec

/-- Localize a scalar error with linearly decaying first derivatives using the prescribed radial transition. A single positive scale makes both strict intrinsic density estimates hold, including at the support boundary. -/
def cartan_binding_transition_density_bounds : Prop :=
  ∀ (dim : ℕ) (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)) (error : Cartan.Vec dim → Cartan.Coords 6 → ℝ), 0 < param → Cartan.FoldedBindingCollar.MeridianMetricBound param sectionMap → Cartan.FoldedBindingCollar.CollarJet param error → ∀ tolerance : ℝ, 0 < tolerance → ∃ scale > (0 : ℝ), Cartan.FoldedCenterPreparation.DensityBounds param tolerance sectionMap (fun axis coord => Real.smoothTransition (2 - Cartan.FoldedBindingCollar.radiusAt param (coord 0) / scale) * error axis coord)

end Cartan.Spec
