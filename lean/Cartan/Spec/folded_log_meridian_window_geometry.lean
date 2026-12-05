import Cartan.Defs
import Cartan.Lib.FoldedAreaWindow
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- Pulling a buffered angular graph back from a positive log-coordinate rectangle gives a regular meridian on the reference chamber. Distinct sites have disjoint physical orbits. -/
def folded_log_meridian_window_geometry : Prop :=
  ∀ (dim : ℕ) (moving : Cartan.MovingData) (param : ℝ), 0 < param → Cartan.Folded.BufferedTube moving param → ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → let sectionMap := Cartan.Folded.roundSection moving rows; Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ height : Cartan.Field ℝ, Cartan.SharpContinuation.ChamberSmooth height → (∀ time label, label ∈ Cartan.SharpContinuation.labels → |height time label| ≤ 1 / 2 ^ 18) → ∀ window : Cartan.FoldedAreaWindow.Window, let meridian := window.chart param sectionMap height; Cartan.FoldedEndpointOrbits.RegularMeridian meridian ∧ Set.PairwiseDisjoint Cartan.PhysicalChamberForms.chamber (fun site : ℝ × ℝ => Cartan.Folded.meridianOrbit dim (meridian site.1 site.2))

end Cartan.Spec
