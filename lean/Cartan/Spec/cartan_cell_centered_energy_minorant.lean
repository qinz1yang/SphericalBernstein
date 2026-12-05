import Cartan.Defs
import Cartan.Lib.CellSchurMoments

namespace Cartan.Spec

/-- Given the weighted variance inequality, controlling the centered drift and potential leaves the mean-mode lower bound for the diagonal cell energy. This includes a constant replacement potential and a zero Young parameter. -/
def cartan_cell_centered_energy_minorant : Prop :=
  ∀ (mesh : Cartan.Mesh) (cell : Cartan.Cell mesh) (field : Cartan.Field Cartan.Form) (bounds : Cartan.LocalBounds) (height : Cartan.Field ℝ), Cartan.CellSchurMoments.regularCoefficients field → Cartan.LocalBounds.valid bounds cell field → ContDiff ℝ 1 (Function.uncurry height) → Cartan.Cell.average cell (fun time angle => (height time angle - Cartan.Cell.average cell height) ^ 2) ≤ bounds.variance * Cartan.CellSchurMoments.gradientEnergy cell field height → Cartan.CellSchurMoments.meanModeEnergy bounds cell field height ≤ Cartan.cellBilinear field cell.weight height height

end Cartan.Spec
