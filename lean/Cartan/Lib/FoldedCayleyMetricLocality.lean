import Cartan.Lib.FoldedVolumeRatioGermTransfer

namespace Cartan.FoldedCayleyMetricLocality

open Filter Function Topology

theorem metric_germ {first second : Field (Vec 3)} (param : ℝ) {coord : Coords 6}
    (agree : uncurry first =ᶠ[𝓝 (coord 0, coord 1)] uncurry second) :
    tubeMetric first param =ᶠ[𝓝 coord] tubeMetric second param := by
  have project : Tendsto (fun pos : Coords 6 => (pos 0, pos 1)) (𝓝 coord) (𝓝 (coord 0, coord 1)) :=
    ((continuous_apply (0 : Fin 6)).prodMk (continuous_apply (1 : Fin 6))).continuousAt
  have charts : tubeChart first =ᶠ[𝓝 coord] tubeChart second := by
    filter_upwards [agree.comp_tendsto project,
      (FoldedContactEulerGerms.normal_germ agree).comp_tendsto project] with pos points normals
    change first (pos 0) (pos 1) = second (pos 0) (pos 1) at points
    change sliceNormal first (pos 0) (pos 1) = sliceNormal second (pos 0) (pos 1) at normals
    simp only [tubeChart, parallelSlice, points, normals]
  filter_upwards [charts.eventuallyEq_nhds] with pos localCharts
  simp only [tubeMetric, FoldedVolumeRatioGermTransfer.derivative_congr localCharts]

end Cartan.FoldedCayleyMetricLocality
