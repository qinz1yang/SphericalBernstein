import Cartan.Spec.axial_rotated_link_area_element
import Cartan.Spec.axial_fixed_fiber_stretch_form
import Cartan.Spec.axial_normalized_patch_metric
import Cartan.Spec.axial_patch_height_coordinates
import Cartan.Spec.axial_rank_one_metric_determinant
import Cartan.Spec.axial_horizontal_area_scalar
import Cartan.Spec.axial_physical_fiber_weight

namespace Cartan.Glue

open Cartan.Round Cartan.Axial

theorem axial_rotated_link_area_element :
    Cartan.Spec.axial_fixed_fiber_stretch_form →
    Cartan.Spec.axial_normalized_patch_metric →
    Cartan.Spec.axial_patch_height_coordinates →
    Cartan.Spec.axial_rank_one_metric_determinant →
    Cartan.Spec.axial_horizontal_area_scalar →
    Cartan.Spec.axial_physical_fiber_weight →
    Cartan.Spec.axial_rotated_link_area_element := by
  intro fiberStretch normalizedMetric heightCoordinates rankOneDet areaScalar fiberWeight
  intro dim dimBound surface point heightPos patch atPoint normal normalAtPoint direction directionUnit
  let scale := parameter dim
  have realBound : (4 : ℝ) ≤ (dim : ℝ) := by exact_mod_cast dimBound
  have scalePos : 0 < scale := div_pos (by norm_num) (by linarith)
  have scaleLe : scale ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < (dim : ℝ) - 1)).2
    linarith
  let height := axial point
  let component := axial normal
  let length := dilationLength scale height
  let gram := metric patch.chart patch.base
  let slope := fun index : Fin 5 => axial (first patch.chart patch.base index)
  obtain ⟨stretch, liftEq, stretchForm⟩ := fiberStretch dim scale scalePos direction directionUnit
  obtain ⟨coeff, gramSystem, contraction⟩ := heightCoordinates surface point patch atPoint normal normalAtPoint
  have metricEq := normalizedMetric (dim + 6) scale scalePos scaleLe stretch stretchForm surface point patch atPoint
  have detEq := rankOneDet 5 gram slope coeff gramSystem ((length ^ 2)⁻¹) ((scale⁻¹ - 1) / length ^ 2)
  have gramNonneg : 0 ≤ gram.det := (Matrix.posSemidef_gram ℝ (first patch.chart patch.base)).det_nonneg
  have horizontal : areaElement (fun base => liftPoint scale (patch.chart base) direction) patch.base =
      (normalLength scale component / (Real.sqrt scale * length ^ 6)) * areaElement patch.chart patch.base := by
    unfold areaElement
    simp_rw [liftEq]
    rw [metricEq, detEq, contraction, Real.sqrt_mul' _ gramNonneg, areaScalar scale height component scalePos scaleLe]
  change (height / (Real.sqrt scale * length)) ^ (dim - 1) *
    areaElement (fun base => liftPoint scale (patch.chart base) direction) patch.base =
      scale ^ (5 / 2 : ℝ) * compactWeight scale height component * areaElement patch.chart patch.base
  rw [horizontal, ← mul_assoc, fiberWeight dim dimBound height component heightPos]

end Cartan.Glue
