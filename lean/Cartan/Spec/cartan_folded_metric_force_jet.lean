import Cartan.Defs
import Cartan.Lib.FoldedBufferedTube

namespace Cartan.Spec

/-- For either multiplier the pointwise conversion checks bound its product with an arbitrary source value and bound the squared dual norm of the corresponding force jet. -/
def cartan_folded_metric_force_jet : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ) (coord : Cartan.Coords 6), Cartan.speedConversion moving param coord → ∀ (prescribed : Bool) (value radial angular : ℝ), |Cartan.conversion moving param prescribed coord * value| ≤ 2 * |value| ∧ Cartan.quadratic (Cartan.tubeMetric (Cartan.angularSlice moving param) param coord)⁻¹ (Cartan.Folded.forceJet moving param prescribed coord value radial angular) ≤ (16 * |value| + 8 * Real.sqrt (radial ^ 2 + angular ^ 2)) ^ 2

end Cartan.Spec
