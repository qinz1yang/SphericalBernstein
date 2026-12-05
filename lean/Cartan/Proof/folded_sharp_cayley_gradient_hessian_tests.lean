import Cartan.Spec.folded_sharp_cayley_gradient_hessian_tests
import Cartan.Lib.FoldedSharpCayleyReadoutGerm
import Cartan.Lib.UnitCylinderHeightChristoffel

noncomputable section

open Filter Topology
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.Proof

open AngularCylinder FoldedPrescribedChartReadout FoldedSharpCayleyReadoutGerm UnitCylinderCoordinateJets

theorem folded_sharp_cayley_gradient_hessian_tests : Cartan.Spec.folded_sharp_cayley_gradient_hessian_tests := by
  intro param positive sectionMap height graph pres logq label amplitude inside small points metric site
    spatial regular speed bound speedPos boundPos gradientBound quadraticBound rotation time timeEq point
  obtain ⟨reverse,sheet⟩ := choose_sheet timeEq
  let chart := signedChart points param rotation reverse false
  have base : chart site = point := by
    change signedChart (Folded.sectionSlice sectionMap) param rotation reverse false
      (BindingCayleyColumns.center logq label amplitude) = _
    rw [chart_base,sheet]
  have smooth : ContDiffAt ℝ 2 chart site := chart_smooth positive spatial
  have presented : ∀ᶠ coord in 𝓝 site,
      chart coord ∈ graph.tube ∧ ‖(chart coord).2‖ = 1 ∧ graph.distance (chart coord) = coord 2 :=
    chart_presented positive pres (site := site) inside.2 small rotation reverse
  have fieldSmooth := graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds presented.self_of_nhds.1)
  have metricEq : metric =ᶠ[𝓝 site] gramField chart := by
    filter_upwards [spatial.eventually (by simp),smooth.eventually (by simp)] with coord hs hc
    ext row col
    have diff := hc.differentiableAt (by norm_num)
    change tubeMetric points param coord row col = pairing (column chart coord row) (column chart coord col)
    rw [← column_eq diff,← column_eq diff]
    exact chart_metric_at positive (hs.differentiableAt (by norm_num)) rotation reverse row col
  rw [← base]
  exact UnitCylinderHeightChristoffel.height_tests smooth (presented.mono fun _ facts => facts.2.1) fieldSmooth
    (presented.mono fun _ facts => facts.2.2) metricEq regular speedPos boundPos gradientBound quadraticBound

end Cartan.Proof
