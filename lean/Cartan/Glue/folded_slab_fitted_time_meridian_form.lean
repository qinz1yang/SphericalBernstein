import Cartan.Spec.folded_slab_fitted_time_meridian_form
import Cartan.Spec.folded_slab_center_metric_lift
import Cartan.Spec.folded_slab_center_lowered_metric_jet
import Cartan.Spec.folded_slab_center_christoffel_contraction
import Cartan.Spec.folded_slab_center_normal_speed_jet
import Cartan.Lib.FoldedFittedCenterHessian

namespace Cartan.Glue

theorem folded_slab_fitted_time_meridian_form :
    Cartan.Spec.folded_slab_center_metric_lift →
    Cartan.Spec.folded_slab_center_lowered_metric_jet →
    Cartan.Spec.folded_slab_center_christoffel_contraction →
    Cartan.Spec.folded_slab_center_normal_speed_jet →
    Cartan.Spec.folded_slab_fitted_time_meridian_form := by
  intro metricLift lowered contract speedJet moving param positive tube cylinder logq label inside
  let points := angularSlice moving param
  let coord := BindingCayleyColumns.center logq label 0
  have frame := FoldedFittedCenterHessian.fitted_frame tube inside (time := logq)
  have smooth := FoldedFittedCenterHessian.fitted_smooth tube (logq, label)
  have certified : tensorBounds points param coord := cylinder.metric logq label 0 inside (by norm_num)
  obtain ⟨row, length⟩ := metricLift points param logq label positive frame certified.1
  have entries := lowered points param logq label positive smooth frame.normalDiff
  dsimp only
  intro time meridian
  have tested := certified.2.2.1 (FoldedSlabCenterJet.lift points param logq label time meridian)
  rw [contract points param logq label positive frame row entries time meridian,
    speedJet points param logq label positive smooth frame time meridian, length time meridian] at tested
  exact tested

end Cartan.Glue
