import Cartan.Lib.FoldedMeridianSampling

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedMeridianWall

open Folded FoldedSlice FoldedCenterPreparation

abbrev wallAngle : ℝ := Real.pi / 6

private theorem rotated (point : Vec 4) (hz : point 1 = 0) :
    (rotateSection wallAngle point) 0 - √3 * (rotateSection wallAngle point) 1 = 0 := by
  simp [rotateSection, wallAngle, Real.cos_pi_div_six, Real.sin_pi_div_six, hz]
  ring

theorem round_gap_wall (data : MovingData) (rows : BandRows) (beta : ℝ) :
    sliceGap (direction (nonaxial (roundSection data rows beta wallAngle))) 2 = 0 := by
  have cosZero : Real.cos (3*wallAngle) = 0 := by rw [show 3*wallAngle = Real.pi/2 by unfold wallAngle; ring, Real.cos_pi_div_two]
  have rot : rotAngle data.base beta wallAngle = wallAngle := by simp [rotAngle, cosZero]
  let pair := foldedFrame firstScale secondScale data.base beta wallAngle
  have hRay : pair.1 0 - √3 * pair.1 1 = 0 := by
    change (foldedFrame ..).1 0 - _ * (foldedFrame ..).1 1 = _
    rw [frame_eq, rot]
    exact rotated _ (by simp [direction, baseRay, rayVec])
  have hNormal : pair.2 0 - √3 * pair.2 1 = 0 := by
    change (foldedFrame ..).2 0 - _ * (foldedFrame ..).2 1 = _
    rw [frame_eq, rot]
    exact rotated _ (by simp [direction, baseNormal, normalVec, cosZero])
  let sample := roundSection data rows beta wallAngle
  have linear (a b : ℝ) : (a • pair.1 + b • pair.2) 0 - √3 * (a • pair.1 + b • pair.2) 1 = 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination a*hRay + b*hNormal
  have he : sample 0 - √3 * sample 1 = 0 := linear _ _
  change ‖nonaxial sample‖⁻¹ * sample 0 - √3 * (‖nonaxial sample‖⁻¹ * sample 1) = 0
  linear_combination ‖nonaxial sample‖⁻¹ * he

private def gapWall (point : Vec 3) : ℝ := point 0 - √3 * point 1

private theorem gap_continuous : Continuous gapWall := by unfold gapWall; fun_prop

private theorem gap_linear (a b : ℝ) (point normal : Vec 3) :
    sliceGap (a • point + b • normal) 2 = a * gapWall point + b * gapWall normal := by
  change a * point 0 + b * normal 0 - √3 * (a * point 1 + b * normal 1) = _
  unfold gapWall; ring

set_option maxHeartbeats 4000000 in
theorem normal_gap_of_buffer {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    (logq : ℝ) {point normal : ℝ → Vec 3} (pointLimit : ContinuousAt point wallAngle)
    (normalLimit : ContinuousAt normal wallAngle) (onWall : sliceGap (point wallAngle) 2 = 0)
    (agree : ∀ z ∈ Ioo 0 wallAngle, sectionSlice sectionMap logq z = point z ∧
      sliceNormal (sectionSlice sectionMap) logq z = normal z) : sliceGap (normal wallAngle) 2 = 0 := by
  obtain ⟨lower, _, bound⟩ := buffer.stretches
  have piPos : 0 < wallAngle := by unfold wallAngle; positivity
  have sourceZero : Real.cos wallAngle - √3 * Real.sin wallAngle = 0 := by
    rw [Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  change gapWall (point wallAngle) = 0 at onWall
  have limit (height : ℝ) (hh : |height| ≤ 1/2^18) : 0 ≤ Real.sin height * gapWall (normal wallAngle) := by
    let left := fun z => lower * (Real.cos z - √3 * Real.sin z)
    let right := fun z => Real.cos height * gapWall (point z) + Real.sin height * gapWall (normal z)
    have hl : ContinuousAt left wallAngle := by dsimp [left]; fun_prop
    have hgp := gap_continuous.continuousAt.comp pointLimit
    have hgn := gap_continuous.continuousAt.comp normalLimit
    have hr : ContinuousAt right wallAngle := (continuousAt_const.mul hgp).add (continuousAt_const.mul hgn)
    have hb : left ≤ᶠ[𝓝[<] wallAngle] right := by
      filter_upwards [Ioo_mem_nhdsLT piPos] with z hz
      have arg := (bound (targetLevel logq) ⟨(targetLevel_mem logq).1.le, (targetLevel_mem logq).2⟩ z
        ⟨(neg_nonpos.mpr piPos.le).trans hz.1.le,hz.2.le⟩ height hh).2 2
      change left z ≤ sliceGap (Real.cos height • sectionSlice sectionMap logq z +
        Real.sin height • sliceNormal (sectionSlice sectionMap) logq z) 2 at arg
      simpa only [gap_linear, (agree z hz).1, (agree z hz).2] using arg
    have lim := le_of_tendsto_of_tendsto (hl.tendsto.mono_left nhdsWithin_le_nhds)
      (hr.tendsto.mono_left nhdsWithin_le_nhds) hb
    simpa only [left, right, sourceZero, onWall, mul_zero, zero_add] using lim
  let step : ℝ := 1/2^18
  have pos : 0 < Real.sin step := Real.sin_pos_of_pos_of_lt_pi (by norm_num [step]) (by dsimp [step]; linarith [Real.pi_gt_three])
  have hpos := limit step (by norm_num [step])
  have hneg := limit (-step) (by norm_num [step])
  rw [Real.sin_neg, neg_mul] at hneg
  change gapWall (normal wallAngle) = 0
  exact (mul_eq_zero.mp (le_antisymm (by linarith) hpos)).resolve_left pos.ne'

end Cartan.FoldedMeridianWall
