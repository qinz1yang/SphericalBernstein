import Cartan.Defs
import Cartan.Lib.OffBindingGraphBoxes

namespace Cartan.Spec

/-- On each bounded positive radius interval, one Lipschitz constant controls every closed-gate height in radius and closed signed label. The interval reaches arbitrarily close to radius zero. -/
def folded_gate_uniform_radius_label_lipschitz : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (force : Cartan.Vec (dim + 6) → ℝ) (top : ℝ), 0 < top → ∃ constant : NNReal, Cartan.SharpContinuation.OnClosedGate dim sectionMap force (Cartan.OffBindingGraphBoxes.RadiusLabelBound top constant)

end Cartan.Spec
