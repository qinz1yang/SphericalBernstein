import Cartan.Defs
import Cartan.Lib.OffBindingGraphBoxes
import Cartan.Lib.FoldedGateNormalChart

namespace Cartan.Spec

/-- In a fixed smooth sphere box, graphs with a common first-jet bound solving the prescribed patch trace equation solve controlled scalar divergence equations. The jet buffer, ellipticity constants and coefficient bounds are uniform over the graphs and continuation times. -/
def round_box_prescribed_graph_control : Prop :=
  ∀ (dim : ℕ) (box : Cartan.OffBindingGraphBoxes.SphereBox dim) (force : Cartan.Vec (dim + 6) → ℝ), ContDiff ℝ Cartan.Round.smoothOrder force → ∀ slopeBound : ℝ, ∃ (firstBound buffer lower upper : ℝ) (bounds : ℕ → ℝ), 0 ≤ firstBound ∧ 0 < buffer ∧ 0 < lower ∧ lower ≤ upper ∧ ∀ (state : Cartan.FoldedGateSheetLimits.State dim) (height : Cartan.Vec (dim + 4) → ℝ) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), box.GraphOn state.2 height slopeBound → Cartan.Round.UnitNormal (dim + 4) (Cartan.Round.inSpace (state.2 : Set _)) normal → Cartan.FoldedGateNormalChart.SignedEquation dim (state.2 : Set _) normal force state.1 0 → ∃ (flux : Cartan.DivergenceJets.Jet (dim + 4) → Cartan.Vec (dim + 4)) (source : Cartan.DivergenceJets.Jet (dim + 4) → ℝ), Cartan.DivergenceJets.ControlledEquation (Metric.ball 0 3) firstBound buffer lower upper bounds flux source height

end Cartan.Spec
