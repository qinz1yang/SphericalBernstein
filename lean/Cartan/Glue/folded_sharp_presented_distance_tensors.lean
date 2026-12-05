import Cartan.Spec.folded_sharp_presented_distance_tensors
import Cartan.Spec.folded_sharp_fitted_distance_cayley_bounds
import Cartan.Spec.folded_sharp_prepared_distance_cayley_bounds
import Cartan.Spec.folded_sharp_cayley_gradient_hessian_tests
import Cartan.Spec.folded_sharp_cayley_third_test
import Cartan.Spec.folded_sharp_presented_regular_rays_dense
import Cartan.Spec.angular_cylinder_unit_tensor_bounds_of_closure

namespace Cartan.Glue

theorem folded_sharp_presented_distance_tensors :
    Cartan.Spec.folded_sharp_fitted_distance_cayley_bounds →
    Cartan.Spec.folded_sharp_prepared_distance_cayley_bounds →
    Cartan.Spec.folded_sharp_cayley_gradient_hessian_tests →
    Cartan.Spec.folded_sharp_cayley_third_test →
    Cartan.Spec.folded_sharp_presented_regular_rays_dense →
    Cartan.Spec.angular_cylinder_unit_tensor_bounds_of_closure →
    Cartan.Spec.folded_sharp_presented_distance_tensors := by
  intro fitted prepare lower third density extend moving dim dimension param tube cylinder
  have positive : 0 < param := by
    have realDim : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  have charts := prepare moving dim dimension tube (fitted moving param positive tube cylinder)
  obtain ⟨cutoff, cutoffPos, both⟩ := charts.and (density moving dim dimension tube)
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready sectionMap height graph model point member unit
  obtain ⟨jets, dense⟩ := both rows force ready
  apply extend 6 graph (FoldedSharpDistanceCharts.regularRays param sectionMap)
    (1301 / 1000) (1201 / 100) 1537 ?_ point member unit (dense height graph model point member unit)
  rintro ⟨time, vec⟩ ⟨logq, label, amplitude, rotation, regular, small, clock, angle⟩
  change vec = FoldedSharpLevelCoordinates.orbitRay sectionMap rotation logq label amplitude at angle
  subst vec
  have inside : label ∈ SharpContinuation.labels := by
    have interval := abs_lt.mp regular.2
    exact ⟨interval.1.le, interval.2.le⟩
  have ray := model.on_ray logq label inside amplitude small rotation time clock
  obtain ⟨smooth, rank, bounds⟩ := jets logq label amplitude regular small
  have pair := lower param positive sectionMap height graph model logq label amplitude regular small
    smooth rank (1301 / 1000) (1201 / 100) (by norm_num) (by norm_num) bounds.speed_sq bounds.hessian
    rotation time clock
  exact ⟨ray.1, ray.2.1, pair.1, pair.2, third param positive sectionMap height graph model
    logq label amplitude regular small smooth rank 1537 (by norm_num) bounds.third_sq rotation time clock⟩

end Cartan.Glue
