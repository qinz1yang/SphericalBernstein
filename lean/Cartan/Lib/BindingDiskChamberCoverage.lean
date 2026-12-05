import Cartan.Lib.BindingDiskAngularInversion
import Cartan.Lib.FoldedEndpointAngularFrame
import Cartan.Lib.FoldedInteriorAngularChart
import Cartan.Lib.FoldedBufferSampleRecovery
import Cartan.Lib.SquareParallelWallReflection

noncomputable section

open Set Function
open scoped ContDiff

namespace Cartan.BindingDiskChamberCoverage

open Folded FoldedCenterPreparation SharpContinuation FoldedBindingCollar BindingDiskAngularInversion

set_option maxHeartbeats 1200000

abbrev rootRay (sectionMap : Field (Vec 4)) (angle : Field ℝ) (time label : ℝ) :=
  parallelSlice (sectionSlice sectionMap) time label (angle time label)

private theorem cos_positive {label : ℝ} (valid : label ∈ labels) : 0 < Real.cos label :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [valid.1, Real.pi_pos], by linarith [valid.2, Real.pi_pos]⟩

private theorem positive_horizontal {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    (time label amplitude : ℝ) (inside : label ∈ labels) (small : |amplitude| ≤ 1/2^18) :
    0 < parallelSlice (sectionSlice sectionMap) time label amplitude 0 := by
  obtain ⟨lower, lowerPos, stretch⟩ := FoldedInteriorAngularChart.stretch_at_time buffer
  have gap := (stretch time label amplitude inside small).2 0
  rw [FoldedOrbitGapForms.gap_zero, FoldedOrbitGapForms.gap_zero] at gap
  exact lt_of_lt_of_le (mul_pos lowerPos (cos_positive inside)) gap

private theorem continuous_slice (field : Field (Vec 3)) (time : ℝ)
    (cont : ∀ label ∈ labels, ContinuousAt (uncurry field) (time,label)) : ContinuousOn (field time) labels := by
  intro label inside
  have incl : ContinuousAt (fun arg : ℝ => (time,arg)) label := continuousAt_const.prodMk continuousAt_id
  exact ((cont label inside).comp incl).continuousWithinAt

private theorem continuous_ray (points : Field (Vec 3)) (time : ℝ) (amplitude : ℝ → ℝ)
    (cont : ContinuousOn amplitude labels) (pc : ContinuousOn (points time) labels)
    (nc : ContinuousOn (sliceNormal points time) labels) :
    ContinuousOn (fun label => parallelSlice points time label (amplitude label)) labels :=
  ((Real.continuous_cos.comp_continuousOn cont).smul pc).add ((Real.continuous_sin.comp_continuousOn cont).smul nc)

private theorem chamber_sweep (ray : ℝ → Vec 3) (rayCont : ContinuousOn ray labels)
    (positive : ∀ {label}, label ∈ labels → 0 < ray label 0)
    (leftZero : sliceGap (ray (-(Real.pi / 6))) 1 = 0) (rightZero : sliceGap (ray (Real.pi / 6)) 2 = 0)
    {target : ℝ} (valid : target ∈ labels) :
    ∃ label ∈ labels, ∃ scale > (0 : ℝ), ray label 0 = scale * Real.cos target ∧ ray label 1 = scale * Real.sin target := by
  let slope := fun label => √3 * ray label 1 / ray label 0
  have component (index : Fin 3) : ContinuousOn (fun label => ray label index) labels :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) index).continuous.comp_continuousOn rayCont
  have slopeCont : ContinuousOn slope labels :=
    (continuousOn_const.mul (component 1)).div (component 0) (fun label inside => (positive inside).ne')
  let wall := Real.pi / 6
  have order : -wall ≤ wall := by dsimp [wall]; linarith [Real.pi_pos]
  have left : -wall ∈ labels := left_mem_Icc.mpr order
  have right : wall ∈ labels := right_mem_Icc.mpr order
  change ray (-wall) 0 + √3 * ray (-wall) 1 = 0 at leftZero
  change ray wall 0 - √3 * ray wall 1 = 0 at rightZero
  have leftSlope : slope (-wall) = -1 := (div_eq_iff (positive left).ne').mpr (by linarith)
  have rightSlope : slope wall = 1 := (div_eq_iff (positive right).ne').mpr (by linarith)
  let desired := √3 * Real.sin target / Real.cos target
  have inRange : desired ∈ Icc (slope (-wall)) (slope wall) := by
    rw [leftSlope, rightSlope]
    have low : 0 ≤ Real.cos target + √3 * Real.sin target := FoldedBufferSampleRecovery.source_gap_nonneg valid 1
    have high : 0 ≤ Real.cos target - √3 * Real.sin target := FoldedBufferSampleRecovery.source_gap_nonneg valid 2
    exact ⟨(le_div_iff₀ (cos_positive valid)).mpr (by linarith),
      (div_le_iff₀ (cos_positive valid)).mpr (by linarith)⟩
  obtain ⟨label, inside, same⟩ := intermediate_value_Icc order slopeCont inRange
  have ratios : ray label 1 * Real.cos target = Real.sin target * ray label 0 := by
    have cross := (div_eq_div_iff (positive inside).ne' (cos_positive valid).ne').mp same
    apply mul_left_cancel₀ (show √(3:ℝ) ≠ 0 by positivity)
    simpa only [mul_assoc] using cross
  refine ⟨label, inside, ray label 0 / Real.cos target, div_pos (positive inside) (cos_positive valid),
    (div_mul_cancel₀ _ (cos_positive valid).ne').symm, ?_⟩
  field_simp [(cos_positive valid).ne']
  linarith only [ratios]

set_option maxHeartbeats 8000000 in
theorem realizes_direction {moving : MovingData} {rows : BandRows} {param width : ℝ}
    (tube : BufferedTube moving param) (smooth : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) {angle : Field ℝ} {equation : Equation}
    (root : CollarRoot param (roundSection moving rows) width equation angle)
    {time : ℝ} (small : radiusAt param time < width) {target : ℝ} (valid : target ∈ labels) :
    ∃ label ∈ labels, ∃ scale > (0 : ℝ),
      rootRay (roundSection moving rows) angle time label 0 = scale * Real.cos target ∧
      rootRay (roundSection moving rows) angle time label 1 = scale * Real.sin target := by
  let sectionMap := roundSection moving rows
  let ray := rootRay sectionMap angle time
  have amplitudes : ContinuousOn (angle time) labels :=
    root.continuousHeight.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun label inside => show (time,label) ∈ sites param width labels from ⟨small,inside⟩)
  have pc := continuous_slice (sectionSlice sectionMap) time fun label inside =>
    (FoldedEndpointAngularFrame.log_slice tube smooth buffer time (label := label) inside).1.continuousAt
  have nc := continuous_slice (sliceNormal (sectionSlice sectionMap)) time fun label inside =>
    (FoldedEndpointAngularFrame.log_normal tube smooth buffer time (label := label) inside).1.continuousAt
  have rayCont := continuous_ray (sectionSlice sectionMap) time (angle time) amplitudes pc nc
  have gapAt (edge : ℝ) (index : Fin 3) (zero : FoldedSquareTube.sourceGap edge index = 0) :
      sliceGap (ray edge) index = 0 := by
    dsimp only [ray, rootRay, sectionMap]
    rw [FoldedInteriorAngularChart.parallel_at_logSquare]
    exact SquareParallelWallReflection.wall_gap_zero moving rows _ _ _ _ zero
  have positive {label : ℝ} (inside : label ∈ labels) : 0 < ray label 0 := by
    have heightSmall : |angle time label| ≤ 1 / 2 ^ 18 := (root.size time label small inside).trans (by norm_num)
    dsimp only [ray,rootRay,sectionMap]
    exact positive_horizontal buffer time label (angle time label) inside heightSmall
  have left := gapAt (-(Real.pi/6)) 1 (by
    change Real.cos (-(Real.pi / 6)) + √3 * Real.sin (-(Real.pi / 6)) = 0
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring)
  exact chamber_sweep ray rayCont (fun {label} inside => positive (label := label) inside) left
    (gapAt (Real.pi/6) 2 FoldedOrbitGapForms.source_wall) valid

end Cartan.BindingDiskChamberCoverage
