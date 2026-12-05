import Cartan.Spec.folded_volume_error_height_segment
import Cartan.Lib.PhysicalGraphPlacement

open Set
open scoped ContDiff

namespace Cartan.Proof

open Folded

theorem folded_volume_error_height_segment : Cartan.Spec.folded_volume_error_height_segment := by
  intro dim sectionMap force smooth bound axis unitAxis logq label labelMem param error amp gated
  let points := sectionSlice sectionMap
  let beta := sectionBeta sectionMap logq label
  let physical := dilatedSection param sectionMap
  let axial := physical beta label 2
  let radius := Real.sqrt (1 - axial ^ 2)
  let angular := parallelSlice points logq label
  let sample := fun height : ℝ => !₂[radius * angular height 0, radius * angular height 1,
    axial, radius * angular height 2]
  let slice := measureSlice points param logq label
  let ratio := fun height : ℝ => ∏ index : Fin 4, (Real.cos height - slice.curv index * Real.sin height)
  have angularSmooth : ContDiff ℝ ∞ angular :=
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have entry (index : Fin 3) : ContDiff ℝ ∞ (fun height => radius * angular height index) :=
    contDiff_const.mul (contDiff_euclidean.mp angularSmooth index)
  have sampleSmooth : ContDiff ℝ ∞ sample := by
    apply contDiff_euclidean.mpr
    intro index
    fin_cases index <;> first | exact entry _ | exact contDiff_const
  have ratioSmooth : ContDiff ℝ ∞ ratio :=
    contDiff_prod (t := Finset.univ) (f := fun index (height : ℝ) =>
      Real.cos height - slice.curv index * Real.sin height)
      (fun _ _ => Real.contDiff_cos.sub (contDiff_const.mul Real.contDiff_sin))
  have errorSmooth : ContDiff ℝ ∞ error := by
    change ContDiff ℝ ∞ (fun height => radius * (ratio height *
      force (PhysicalGraphPlacement.meridian axis unitAxis (sample height)) -
      (physicalGeometry dim physical beta label).trace))
    exact contDiff_const.mul ((ratioSmooth.mul (smooth.comp
      ((PhysicalGraphPlacement.meridian axis unitAxis).contDiff.comp sampleSmooth))).sub contDiff_const)
  let limit : ℝ := 1 / 2 ^ 23
  have interval := convex_Icc (𝕜 := ℝ) (-limit) limit
  have zeroMem : (0 : ℝ) ∈ Icc (-limit) limit := by norm_num [limit]
  have estimate := interval.norm_image_sub_le_of_norm_deriv_le (f := error)
    (fun height _ => errorSmooth.differentiable (by simp) height)
    (fun height inside => bound axis unitAxis logq label labelMem height (abs_le.mpr inside))
    zeroMem (abs_le.mp gated)
  simpa only [Real.norm_eq_abs, sub_zero] using estimate

end Cartan.Proof
