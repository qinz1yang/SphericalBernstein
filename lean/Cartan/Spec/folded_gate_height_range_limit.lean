import Cartan.Defs
import Cartan.Lib.FoldedGateHeightLimits

namespace Cartan.Spec

/-- Uniform height convergence on left half-strips identifies the closed physical graph range with the Vietoris limit. The vanishing physical nonaxial radius controls the whole remaining tail. -/
def folded_gate_height_range_limit : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ) (rows : Cartan.Folded.BandRows), let param := Cartan.SharpContinuation.parameter dim; let sectionMap := Cartan.Folded.roundSection moving rows; 0 < param → Cartan.Folded.BufferedTube moving param → Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows moving param) rows → Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → ∀ (heights : ℕ → Cartan.Field ℝ) (height : Cartan.Field ℝ) (surfaces : ℕ → Cartan.FoldedGateImages.Surface dim) (limit : Cartan.FoldedGateImages.Surface dim), (∀ index, Cartan.SharpContinuation.graphRange dim sectionMap (heights index) = (surfaces index : Set (Cartan.Sphere (dim + 5)))) → Filter.Tendsto surfaces Filter.atTop (nhds limit) → Cartan.FoldedGateHeightLimits.StripLimit heights height → Cartan.SharpContinuation.graphRange dim sectionMap height = (limit : Set (Cartan.Sphere (dim + 5)))

end Cartan.Spec
