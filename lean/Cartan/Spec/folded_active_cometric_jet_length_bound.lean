import Cartan.Defs
import Cartan.Lib.FoldedFrozenJetWindow
import Cartan.Lib.FoldedTubeVolumeJets

namespace Cartan.Spec

/-- For a scalar field depending on the three meridian coordinates, its inverse-metric differential length is at most three times the coordinate derivative bound times the square root of the active cometric bound. -/
def folded_active_cometric_jet_length_bound : Prop :=
  ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)) (field : ℝ → ℝ → ℝ → ℝ) (site : Cartan.Coords 3) (metricBound derivativeBound : ℝ), 0 ≤ metricBound → 0 ≤ derivativeBound → ‖Cartan.FoldedFrozenJetWindow.activeCometric param sectionMap site‖ ≤ metricBound → (∀ axis : Fin 3, |Cartan.coordinateDeriv (fun arg : Cartan.Coords 3 => field (arg 0) (arg 1) (arg 2)) site axis| ≤ derivativeBound) → let coord := Cartan.BindingMeridianBlockAlgebra.extend site; Cartan.FoldedTubeVolumeJets.jetLength (Cartan.Folded.sectionSlice sectionMap) param coord (Cartan.coordinateDeriv (Cartan.FoldedTubeVolumeJets.chartLift field) coord) ≤ 3 * Real.sqrt metricBound * derivativeBound

end Cartan.Spec
