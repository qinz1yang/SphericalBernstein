import Cartan.Defs
import Cartan.Lib.OffBindingGraphBoxes

namespace Cartan.Spec

/-- A common radius and label modulus gives a fixed injective smooth sphere box around every off-binding limit point. Over the radius-three ball, a box point belongs to each surface exactly when its vertical coordinate equals that surface's graph height, and these graphs have a common first-jet bound. -/
def folded_gate_off_binding_graph_boxes : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ force : Cartan.Vec (dim + 6) → ℝ, (∀ top : ℝ, 0 < top → ∃ constant : NNReal, Cartan.SharpContinuation.OnClosedGate dim sectionMap force (Cartan.OffBindingGraphBoxes.RadiusLabelBound top constant)) → ∀ (states : ℕ → Cartan.FoldedGateSheetLimits.State dim) (limit : Cartan.FoldedGateSheetLimits.State dim), (∀ index, states index ∈ Cartan.FoldedGateImages.imageGate dim sectionMap force) → Filter.Tendsto states Filter.atTop (nhds limit) → ∀ point ∈ (limit.2 : Set (Cartan.Sphere (dim + 5))), point ∉ Cartan.FoldedGateSheetLimits.binding dim → ∃ (box : Cartan.OffBindingGraphBoxes.SphereBox dim) (window : Cartan.FoldedGateSheetLimits.Window dim) (heights : ℕ → Cartan.Vec (dim + 4) → ℝ) (slopeBound : ℝ), point.val ∈ window.region ∧ ∀ index, box.GraphOn (states index).2 (heights index) slopeBound ∧ window.Presents (states index).2 (box.sheet (heights index))

end Cartan.Spec
