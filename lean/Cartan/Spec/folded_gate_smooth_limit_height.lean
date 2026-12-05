import Cartan.Defs
import Cartan.Lib.FoldedGateSheetLimits

namespace Cartan.Spec

/-- In a prepared angular tube, smooth physical sheet convergence and convergence of the times recover a signed solution height with the closed jet bounds. Any smooth sphere embedding onto the limit image can be used as its parametrization. -/
def folded_gate_smooth_limit_height : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ) (rows : Cartan.Folded.BandRows) (force : Cartan.Vec (dim + 6) → ℝ) (tolerance : ℝ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.Folded.preparedCenter moving dim tolerance rows force → Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (states : ℕ → Cartan.FoldedGateSheetLimits.State dim) (limit : Cartan.FoldedGateSheetLimits.State dim), (∀ index, states index ∈ Cartan.FoldedGateImages.imageGate dim sectionMap force) → Filter.Tendsto (fun index => (states index).1) Filter.atTop (nhds limit.1) → Cartan.FoldedGateSheetLimits.SmoothSheetLimit (fun index => (states index).2) limit.2 → ∀ map : Cartan.SharpContinuation.SphereMap dim, Cartan.Round.Embedding (dim := dim + 4) map → Set.range map = (limit.2 : Set (Cartan.Sphere (dim + 5))) → ∃ height, Cartan.SharpContinuation.Solution dim sectionMap force limit.1 map height ∧ Cartan.SharpContinuation.ClosedJet param sectionMap height

end Cartan.Spec
