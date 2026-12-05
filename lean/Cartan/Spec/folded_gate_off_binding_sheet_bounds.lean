import Cartan.Defs
import Cartan.Lib.FoldedGateSheetLimits

namespace Cartan.Spec

/-- At each point of the limit image where the pair of matrix and scalar coordinates is nonzero, a common smooth physical chart eventually presents the gate images as single sheets. For each derivative order, their parametrizations satisfy an eventual uniform bound on the chart ball. -/
def folded_gate_off_binding_sheet_bounds : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ) (rows : Cartan.Folded.BandRows) (force : Cartan.Vec (dim + 6) → ℝ) (tolerance : ℝ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.Folded.preparedCenter moving dim tolerance rows force → Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.FoldedGateSheetLimits.BoundedOver (Cartan.FoldedGateImages.imageGate dim sectionMap force) (Cartan.FoldedGateSheetLimits.binding dim)ᶜ

end Cartan.Spec
