import Cartan.Spec.cartan_binding_polar_curvature_extension
import Cartan.Proof.cartan_binding_polar_curvature_extension.Denominators

noncomputable section

open Set
open scoped ContDiff InnerProductSpace

namespace Cartan.Proof

open Folded FoldedBindingCollar BindingPolarCurvature

namespace BindingPolarCurvature

def coefficients (point normal : ℝ × ℝ → Vec 3) : Fin 4 → ℝ × ℝ → ℝ :=
  ![fun pair => ⟪labelJet (labelJet point) pair, normal pair⟫_ℝ / ‖labelJet point pair‖ ^ 2,
    fun pair => -sliceGap (normal pair) 0 / sliceGap (point pair) 0,
    fun pair => -sliceGap (normal pair) 1 / sliceGap (point pair) 1,
    fun pair => -dividedGap (wallGap normal) pair / dividedGap (wallGap point) pair]

end BindingPolarCurvature

theorem cartan_binding_polar_curvature_extension : Cartan.Spec.cartan_binding_polar_curvature_extension := by
  intro param sectionMap _ frame
  obtain ⟨width, positive, smaller, regular⟩ := exists_regular_strip frame
  refine ⟨width, positive, coefficients frame.point frame.normal, ?_, ?_⟩
  · intro index radial hr label hz
    have inside : radial ∈ Icc 0 frame.width := ⟨hr.1, hr.2.trans smaller⟩
    obtain ⟨tangentNe, gapZeroNe, gapOneNe, dividedNe⟩ := regular radial hr label hz
    have tangent := labelJet_smooth frame.point_smooth
    fin_cases index
    · exact ((labelJet_smooth tangent radial inside label hz).inner ℝ
        (frame.normal_smooth radial inside label hz)).div ((tangent radial inside label hz).norm_sq ℝ)
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr tangentNe))
    · exact (gap_smooth frame.normal_smooth 0 radial inside label hz).neg.div
        (gap_smooth frame.point_smooth 0 radial inside label hz) gapZeroNe
    · exact (gap_smooth frame.normal_smooth 1 radial inside label hz).neg.div
        (gap_smooth frame.point_smooth 1 radial inside label hz) gapOneNe
    · exact (dividedGap_smooth (gap_smooth frame.normal_smooth 2) radial inside label hz).neg.div
        (dividedGap_smooth (gap_smooth frame.point_smooth 2) radial inside label hz) dividedNe
  · intro logq label hz hr index
    let radial := radiusAt param logq
    let points := sectionSlice sectionMap
    have small := hr.trans_le smaller
    have inside : radial ∈ Icc 0 frame.width := ⟨Real.sqrt_nonneg _, small.le⟩
    have closedLabel : label ∈ Icc 0 wall := ⟨hz.1.le, hz.2.le⟩
    obtain ⟨pointEq, normalEq, _⟩ := frame.samples logq label hz small
    change points logq label = frame.point (radial, label) at pointEq
    change sliceNormal points logq label = frame.normal (radial, label) at normalEq
    obtain ⟨tangentEq, secondEq⟩ := sample_jets frame hz small
    fin_cases index
    · change ⟪derivAxis 1 (derivAxis 1 points) logq label, sliceNormal points logq label⟫_ℝ /
        ‖derivAxis 1 points logq label‖ ^ 2 = _
      rw [secondEq, tangentEq, normalEq]
      rfl
    · change -sliceGap (sliceNormal points logq label) 0 / sliceGap (points logq label) 0 = _
      rw [pointEq, normalEq]
      rfl
    · change -sliceGap (sliceNormal points logq label) 1 / sliceGap (points logq label) 1 = _
      rw [pointEq, normalEq]
      rfl
    · change -sliceGap (sliceNormal points logq label) 2 / sliceGap (points logq label) 2 = _
      rw [pointEq, normalEq]
      change -wallGap frame.normal (radial, label) / wallGap frame.point (radial, label) =
        -dividedGap (wallGap frame.normal) (radial, label) / dividedGap (wallGap frame.point) (radial, label)
      rw [dividedGap_factor (field := wallGap frame.normal) (gap_smooth frame.normal_smooth 2)
          inside closedLabel (frame.wall radial inside).2,
        dividedGap_factor (field := wallGap frame.point) (gap_smooth frame.point_smooth 2)
          inside closedLabel (frame.wall radial inside).1, ← mul_neg]
      exact mul_div_mul_left _ _ (sub_ne_zero.mpr hz.2.ne)

end Cartan.Proof
