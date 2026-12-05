import Cartan.Spec.round_integrated_jacobian_first_and_second_variations
import Cartan.Spec.round_patch_normal_graph_gram_model
import Cartan.Spec.round_normal_gram_matrix_ratio_derivatives
import Cartan.Spec.round_surface_gram_ratio_continuous_time_jet
import Cartan.Spec.round_closed_surface_finite_hausdorff_area
import Cartan.Spec.compact_time_jet_set_integral_derivatives
import Cartan.Spec.round_hausdorff_index_density_green_identity

namespace Cartan.Glue

open Cartan.Round Cartan.RoundGramVariation MeasureTheory

theorem round_integrated_jacobian_first_and_second_variations :
    Cartan.Spec.round_patch_normal_graph_gram_model →
    Cartan.Spec.round_normal_gram_matrix_ratio_derivatives →
    Cartan.Spec.round_surface_gram_ratio_continuous_time_jet →
    Cartan.Spec.round_closed_surface_finite_hausdorff_area →
    Cartan.Spec.compact_time_jet_set_integral_derivatives →
    Cartan.Spec.round_hausdorff_index_density_green_identity →
    Cartan.Spec.round_integrated_jacobian_first_and_second_variations := by
  intro model matrixJet regularity mass differentiate green areaLaw dim surface closed normal speed unit smooth
  let selected (point : Cartan.Sphere (dim + 5)) := patchAt (dim + 4) (inSpace surface) point.val
  let gram (point : Cartan.Sphere (dim + 5)) := metric (selected point).chart (selected point).base
  let operator (point : Cartan.Sphere (dim + 5)) :=
    shape (selected point).chart (selected point).base (normal point.val)
  let slope (point : Cartan.Sphere (dim + 5)) := first (speed ∘ (selected point).chart) (selected point).base
  let family := surfaceRatio (dim := dim + 4) surface normal speed
  have valid (point : Cartan.Sphere (dim + 5)) (member : point ∈ surface) :
      (selected point).At (inSpace surface) point.val := by
    have existsPatch := closed.2.2 point.val ⟨point, member, rfl⟩
    simpa only [selected, patchAt, dif_pos existsPatch] using existsPatch.choose_spec
  have jets (point : Cartan.Sphere (dim + 5)) (member : point ∈ surface) :
      deriv (family point) 0 = -(speed point.val * (operator point).trace) ∧
      deriv (deriv (family point)) 0 = indexDensity (gram point) (operator point) (speed point.val)
        (slope point) + (speed point.val * (operator point).trace) ^ 2 := by
    obtain ⟨positive, identify⟩ := model (dim + 4) surface normal speed unit smooth point.val
      (selected point) (valid point member)
    have equal : family point = matrixRatio (gram point) (operator point) (speed point.val) (slope point) := identify
    obtain ⟨linear, quadratic⟩ := matrixJet (dim + 4) (gram point) (operator point) (speed point.val)
      (slope point) positive
    rw [equal]
    exact ⟨linear.deriv, quadratic.deriv⟩
  obtain ⟨radius, positive, collar⟩ := regularity (dim + 4) surface closed normal speed unit.1 smooth
  have finite := mass areaLaw dim surface closed
  let measure : Measure (Cartan.Sphere (dim + 5)) := Measure.hausdorffMeasure ((dim : ℝ) + 4)
  obtain ⟨linear, quadratic⟩ := differentiate (Cartan.Sphere (dim + 5)) surface measure family radius
    closed.2.1 finite positive collar
  have measurable := closed.2.1.measurableSet
  constructor
  · have value : (∫ point in surface, deriv (family point) 0 ∂measure) = firstVariation surface normal speed := by
      unfold firstVariation
      rw [← integral_neg]
      exact setIntegral_congr_fun measurable fun point member => (jets point member).1
    rw [← value]
    exact linear
  · intro minimal
    have energy : (∫ point in surface, deriv (deriv (family point)) 0 ∂measure) =
        ∫ point in surface, indexDensity (gram point) (operator point) (speed point.val) (slope point) ∂measure := by
      apply setIntegral_congr_fun measurable
      intro point member
      have traceZero : (operator point).trace = 0 :=
        minimal _ _ (valid point member) _ (unit.2 _ _ (valid point member))
      simp [(jets point member).2, traceZero]
    have value := energy.trans (green areaLaw dim surface closed finite normal speed unit smooth)
    rw [← value]
    exact quadratic

end Cartan.Glue
