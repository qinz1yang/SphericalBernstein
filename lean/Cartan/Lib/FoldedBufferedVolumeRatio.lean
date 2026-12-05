import Cartan.Lib.FoldedAngularSpliceAssembly
import Cartan.Lib.FoldedInteriorAngularChart
import Cartan.Lib.FoldedMeridianFrenet

noncomputable section

open Set Filter Function
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedBufferedVolumeRatio

open Folded FoldedCenterPreparation FoldedAngularSpliceAssembly FoldedInteriorAngularChart FoldedMeridianFrenet

theorem parallel_deriv {curve : ℝ → Vec 3} {label : ℝ} (height : ℝ)
    (smooth : ContDiffAt ℝ ∞ curve label) (unitCurve : ∀ᶠ arg in 𝓝 label, ‖curve arg‖ = 1) (speed : deriv curve label ≠ 0) :
    deriv (fun arg => Real.cos height • curve arg + Real.sin height • normal curve arg) label =
    (Real.cos height - ⟪deriv (deriv curve) label, normal curve label⟫_ℝ / ‖deriv curve label‖ ^ 2 * Real.sin height) •
      deriv curve label := by
  have dc := smooth.differentiableAt (by simp)
  have nn := cross_ne_zero unitCurve.self_of_nhds (perp_unit_of_germ dc unitCurve) speed
  have dn := (normal_smooth smooth nn).differentiableAt (by simp)
  change deriv (Real.cos height • curve + Real.sin height • normal curve) label = _
  rw [((dc.hasDerivAt.const_smul (Real.cos height)).add (dn.hasDerivAt.const_smul (Real.sin height))).deriv,
    normal_deriv smooth unitCurve speed, smul_smul, ← add_smul]
  congr 1
  ring

theorem source_gap_positive {label : ℝ} (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) (index : Fin 3) :
    0 < sliceGap !₂[Real.cos label, Real.sin label, 0] index := by
  have hc : 0 < Real.cos label := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, inside.1], by linarith [Real.pi_pos, inside.2]⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi inside.1 (by linarith [Real.pi_pos, inside.2])
  fin_cases index
  · exact hc
  · change 0 < Real.cos label + √3 * Real.sin label
    positivity
  · change 0 < Real.cos label - √3 * Real.sin label
    have aux : 0 < Real.cos (label + Real.pi / 3) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, inside.1], by linarith [inside.2]⟩
    rw [Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three] at aux
    linarith

theorem parallel_gap (points : Field (Vec 3)) (time label height : ℝ) (index : Fin 3) :
    sliceGap (parallelSlice points time label height) index =
      Real.cos height * sliceGap (points time label) index + Real.sin height * sliceGap (sliceNormal points time label) index := by
  fin_cases index <;> simp [sliceGap, gap, parallelSlice] <;> ring

theorem positive_strip {func : ℝ → ℝ} {limit height : ℝ} (within : |height| ≤ limit)
    (continuous : Continuous func) (centerPos : 0 < func 0) (nonzero : ∀ arg, |arg| ≤ limit → func arg ≠ 0) :
    0 < func height := by
  by_contra! neg
  let path := fun step : ℝ => func (step * height)
  have continuousPath : Continuous path := continuous.comp (continuous_id.mul continuous_const)
  have covers : (0 : ℝ) ∈ Icc (path 1) (path 0) := by simpa [path] using And.intro neg centerPos.le
  obtain ⟨step, inside, vanishes⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ)) continuousPath.continuousOn covers
  apply nonzero (step * height) _ vanishes
  rw [abs_mul, abs_of_nonneg inside.1]
  exact (mul_le_of_le_one_left (abs_nonneg height) inside.2).trans within

theorem positive_of_curve {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    (param time label height : ℝ) (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) (heightBound : |height| ≤ 1 / 2 ^ 18)
    (regular : ContDiffAt ℝ ∞ (sectionSlice sectionMap time) label)
    (unitCurve : ∀ᶠ arg in 𝓝 label, ‖sectionSlice sectionMap time arg‖ = 1) :
    0 < ratio param sectionMap time label height := by
  let points := sectionSlice sectionMap
  let curve := points time
  let sl := measureSlice points param time label
  have labels : label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) :=
    ⟨by linarith [Real.pi_pos, inside.1], inside.2.le⟩
  obtain ⟨lower, positive, estimates⟩ := stretch_at_time buffer
  have speed : deriv curve label ≠ 0 := tangent_nonzero buffer time label labels
  apply Finset.prod_pos
  intro index _
  refine Fin.cases ?_ (fun gapIndex => ?_) index
  · change 0 < Real.cos height - sl.curv 0 * Real.sin height
    apply positive_strip heightBound (func := fun arg => Real.cos arg - sl.curv 0 * Real.sin arg) (by fun_prop) (by simp)
    intro arg bound vanishes
    have he : deriv (fun next => parallelSlice points time next arg) label =
        (Real.cos arg - sl.curv 0 * Real.sin arg) • deriv curve label := parallel_deriv arg regular unitCurve speed
    rw [vanishes, zero_smul] at he
    have lowerBound := (estimates time label arg labels bound).1
    change lower ≤ ‖deriv (fun next => parallelSlice points time next arg) label‖ at lowerBound
    rw [he, norm_zero] at lowerBound
    exact positive.not_ge lowerBound
  · have gapPos (arg : ℝ) (bound : |arg| ≤ 1 / 2 ^ 18) :
        0 < sliceGap (parallelSlice points time label arg) gapIndex :=
      (mul_pos positive (source_gap_positive inside gapIndex)).trans_le ((estimates time label arg labels bound).2 _)
    have pointPos : 0 < sliceGap (points time label) gapIndex := by
      simpa [parallelSlice] using gapPos 0 (by norm_num)
    have parPos := gapPos height heightBound
    rw [parallel_gap] at parPos
    change 0 < Real.cos height - (-sliceGap (sliceNormal points time label) gapIndex / sliceGap (points time label) gapIndex) * Real.sin height
    apply (mul_pos_iff_of_pos_right pointPos).mp
    rw [sub_mul, mul_right_comm (_ / _) (Real.sin height), div_mul_cancel₀ _ pointPos.ne']
    linarith only [parPos]

theorem ratio_positive (data : MovingData) {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (time label height : ℝ) (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) (heightBound : |height| ≤ 1 / 2 ^ 18) :
    0 < ratio param (roundSection data rows) time label height := by
  have joint := slice_smooth data tube rows cap buffer time label inside
  have regular : ContDiffAt ℝ ∞ (sectionSlice (roundSection data rows) time) label :=
    joint.comp label (contDiffAt_const.prodMk contDiffAt_id)
  apply positive_of_curve buffer param time label height inside heightBound regular
  filter_upwards [Ioo_mem_nhds inside.1 inside.2] with arg inLabel using slice_unit data tube rows buffer time arg inLabel

end Cartan.FoldedBufferedVolumeRatio
