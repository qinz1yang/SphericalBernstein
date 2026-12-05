import Cartan.Lib.FoldedTestClosureIntegration
import Cartan.Lib.FoldedTestClosureProduct

noncomputable section

open Set Real MeasureTheory Filter
open scoped Topology ContDiff

namespace Cartan.FoldedTestClosureLimits

open Folded SharpContinuation FoldedBracketingCoefficients FoldedBracketingDensity
open FoldedTestClosureGeometry FoldedTestClosureMasks FoldedTestClosureProduct FoldedTestClosureIntegration
open MovingWindowForms CylinderTailWeight ChamberTrialCutoff ChamberTrialClipEnergy

variable {param : ℝ} {sectionMap : Field (Vec 4)} {speed : Field ℝ}

private def baseMajor (param gain time : ℝ) :=
  9000 * radialMass param time + (4500 * gain ^ 2) * (radialMass param time * timeRate param time ^ 2)

private theorem base_integrable (positive : 0 < param) (small : param ≤ 1) (gain : ℝ) :
    Integrable (fun point : ℝ × ℝ => baseMajor param gain point.1) CylinderTestJets.stripMeasure := by
  have mass := FoldedBracketingRadial.mass_integrable positive small
  have rate := mass_rate_sq_integrable positive small
  exact ((mass.const_mul 9000).add (rate.const_mul (4500*gain^2))).comp_fst (volume.restrict chamber)

private theorem error_smooth (smooth : ChamberSmooth speed) {rad ang : ℝ → ℝ}
    (hr : ContDiff ℝ ∞ rad) (ha : ContDiff ℝ ∞ ang) : ChamberSmooth (error rad ang speed) :=
  smooth.sub ((((hr.comp contDiff_fst).mul (ha.comp contDiff_snd)).contDiffOn).mul smooth)

private theorem common_bound (positive : 0 < param) (geometry : Bounds param sectionMap) (smooth : ChamberSmooth speed)
    (jet : ClosedJet param sectionMap speed) {gain : ℝ} (hg : 0 ≤ gain)
    (derBound : ∀ index time, |deriv (radial index) time| ≤ gain) (index : ℕ)
    {ang : ℝ → ℝ} (da : ContDiff ℝ ∞ ang) (ha : ∀ label, ang label ∈ Icc 0 1)
    (time : ℝ) {label : ℝ} (hl : label ∈ chamber) :
    fullDensity param sectionMap (error (radial index) ang speed) (time,label) ≤ baseMajor param gain time +
      (3 * radialMass param time) * ((radial index time)^2 * (faceCost param sectionMap speed time label * (deriv ang label)^2)) := by
  have pre := density_bound geometry smooth time hl ((radial_smooth index).differentiable (by decide) time)
    (da.differentiable (by decide) label) (radial_mem _ _) (ha _)
  have val := jet.1 time label ⟨by linarith [hl.1,pi_pos],hl.2.le⟩
  have valSq : speed time label ^ 2 ≤ 1 := by
    have small : |speed time label| ≤ 1 := val.trans (by norm_num)
    simpa using pow_le_pow_left₀ (abs_nonneg _) small 2
  have wm : weight param sectionMap time label * speed time label ^ 2 ≤ 1500 :=
    (mul_le_mul (weight_bounds geometry time hl).2 valSq (sq_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have dSq : deriv (radial index) time ^ 2 ≤ gain ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (derBound index time) 2
  have timeTerm : 3 * (weight param sectionMap time label * speed time label^2) * timeRate param time^2 *
      deriv (radial index) time^2 ≤ 3*1500 * timeRate param time^2 * gain^2 := by gcongr
  have baseTerm := (density_bounds geometry jet time hl).2.1
  have base : 3 * density param sectionMap speed time label ≤ 9000 := by linarith only [baseTerm]
  have stronger := pre.trans (add_le_add (add_le_add base timeTerm) (le_refl _))
  refine (mul_le_mul_of_nonneg_left stronger (mass_nonneg positive.le time)).trans_eq ?_
  unfold baseMajor; ring

theorem radial_limit (positive : 0 < param) (small : param ≤ 1) (geometry : Bounds param sectionMap)
    (smooth : ChamberSmooth speed) (jet : ClosedJet param sectionMap speed) :
    Tendsto (fun index => energySq param sectionMap (error (radial index) (fun _ => 1) speed)) atTop (𝓝 0) := by
  obtain ⟨gain,hg,derBound⟩ := radial_deriv_bound
  have zeroEnergy : energySq param sectionMap 0 = 0 := by simp [energySq,slopeSq,derivAxis]
  rw [← zeroEnergy]
  apply energy_limit positive geometry (fun index => error_smooth smooth (radial_smooth index) contDiff_const)
    (show ChamberSmooth (0 : Field ℝ) from contDiffOn_const) (base_integrable positive small gain)
  · intro index point hp
    have hh := common_bound positive geometry smooth jet hg derBound index (ang := fun _ => 1)
      contDiff_const (fun _ => ⟨zero_le_one,le_rfl⟩) point.1 hp.2
    simpa using hh
  · intro point _
    filter_upwards [radial_eventually point.1] with index same
    filter_upwards [continuousAt_fst.eventually same] with arg eqn
    change speed arg.1 arg.2 - radial index arg.1 * 1 * speed arg.1 arg.2 = 0
    simp [show radial index arg.1 = 1 from eqn]

theorem angular_limit (positive : 0 < param) (small : param ≤ 1) (geometry : Bounds param sectionMap)
    (regular : WallRegular param sectionMap) (smooth : ChamberSmooth speed) (jet : ClosedJet param sectionMap speed)
    (cont : ContinuousOn (Function.uncurry speed) (univ ×ˢ labels))
    (odd : ∀ time label, label ∈ labels → speed time (-label) = -speed time label) (ri : ℕ) :
    Tendsto (fun index => energySq param sectionMap (error (radial ri) (angular index) speed)) atTop
      (𝓝 (energySq param sectionMap (error (radial ri) (fun _ => 1) speed))) := by
  obtain ⟨gain,hg,derBound⟩ := radial_deriv_bound
  obtain ⟨face,hf,faces⟩ := face_bounds geometry regular jet smooth cont odd ri
  obtain ⟨wallBound,hw,transition⟩ := exists_transition_bound
  let env := envelope FoldedTestClosureMasks.edge wallBound 0 face
  have intEnv : IntegrableOn env chamber := envelope_integrable (by positivity) ..
  have intMass := FoldedBracketingRadial.mass_integrable positive small
  have major := (base_integrable positive small gain).add ((intMass.const_mul 3).mul_prod intEnv)
  apply energy_limit positive geometry (fun index => error_smooth smooth (radial_smooth ri) (angular_smooth index))
    (error_smooth smooth (radial_smooth ri) contDiff_const) major
  · intro index point hp
    rcases point with ⟨time,label⟩
    have hl : label ∈ chamber := hp.2
    let cost := faceCost param sectionMap speed time label
    have costPos : 0 ≤ cost := by
      dsimp [cost,faceCost]
      have := (weight_bounds geometry time hl).1
      have co : 0 ≤ angleCoeff param sectionMap time label := by unfold angleCoeff; positivity
      positivity
    have angularBound : (radial ri time)^2 * (cost * deriv (angular index) label^2) ≤ env label := by
      by_cases ht : time ∈ band ri
      · obtain ⟨left,right⟩ := faces time ht label hl
        have clipped := clip_energy hl (weight := cost) (profile := fun _ => (1 : ℝ)) costPos hf hw transition
          (differentiableAt_const _) index (grad := 0) (by simp) (by simpa using left) (by simpa using right)
        have rsq : radial ri time ^ 2 ≤ 1 := by
          simpa using pow_le_pow_left₀ (radial_mem ri time).1 (radial_mem ri time).2 2
        exact (mul_le_of_le_one_left (mul_nonneg costPos (sq_nonneg _)) rsq).trans clipped
      · have zero : radial ri time = 0 := Classical.not_not.mp (fun h => ht (radial_support ri h))
        rw [zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
        have left := hl.1
        have right : 0 < FoldedTestClosureMasks.edge-label := sub_pos.mpr hl.2
        unfold env envelope kernel; positivity
    exact (common_bound positive geometry smooth jet hg derBound ri (angular_smooth index) (angular_mem index) time hl).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left angularBound (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mass_nonneg positive.le _))))
  · intro point hp
    filter_upwards [angular_eventually hp.2] with index same
    filter_upwards [continuousAt_snd.eventually same] with arg eqn
    change _ - radial ri arg.1 * angular index arg.2 * speed arg.1 arg.2 = _ - radial ri arg.1 * 1 * speed arg.1 arg.2
    rw [show angular index arg.2 = 1 from eqn]

end Cartan.FoldedTestClosureLimits
