import Cartan.Lib.FoldedSliceFieldRegularity
import Cartan.Lib.FoldedSliceLocalInverse

noncomputable section

open Set

namespace Cartan.FoldedSlice

theorem target_regular (data : MovingData) {param : ℝ} (chart : closedChart data) (hp : geoParams param)
    (point : ℝ × ℝ) (hr : point.2 ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => targetSq data param arg.2 arg.1) point := by
  let sine := fun arg : ℝ × ℝ => Real.sin (3 * arg.1)
  let square := fun arg => sine arg ^ 2
  let base := data.base
  let factors := fun arg : ℝ × ℝ => baseFactors firstScale secondScale base arg.2 (square arg)
  have hsine : ContDiffAt ℝ 2 sine point := by dsimp [sine]; fun_prop
  have hs : ContDiffAt ℝ 2 square point := hsine.pow 2
  have hm : square point ∈ Icc (0 : ℝ) 1 := square_mem _ (Real.neg_one_le_sin _) (Real.sin_le_one _)
  have hrad : ContDiffAt ℝ 2 Prod.snd point := contDiffAt_snd
  have htan := tangent_regular base hrad hs hr hm
  have hslope := slope_regular base hrad hs hr hm
  have hheight := height_regular base hrad hr
  have hRay : ContDiffAt ℝ 2 (fun arg => (factors arg).1) point := by
    change ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => 1 + arg.2^3 * square arg * heightAt base arg.2^2) point
    fun_prop (disch := assumption)
  have hNorm : ContDiffAt ℝ 2 (fun arg => (factors arg).2.1) point := by
    change ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => (factors arg).1 * tangentAt base arg.2 (square arg)^2 +
      arg.2^2 * ((1-arg.2)*square arg*slopeAt base arg.2 (square arg)^2 + 9*(1-square arg)*heightAt base arg.2^2)) point
    fun_prop (disch := assumption)
  have hAxial : ContDiffAt ℝ 2 (fun arg => (factors arg).2.2) point := by
    change ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => -heightAt base arg.2 * tangentAt base arg.2 (square arg) -
      slopeAt base arg.2 (square arg)) point
    fun_prop (disch := assumption)
  have rayPos : 0 < (factors point).1 := by
    change 0 < 1 + point.2^3 * sine point ^ 2 * heightAt base point.2^2
    have := hr.1; positivity
  have normPos : 0 < (factors point).2.1 := (chart_all_labels data chart hp point.1 ⟨hr.1.le, hr.2.le⟩).1
  have angle := angle_regular data.seed data.profile (param : ℂ) contDiffAt_snd hsine hr
  have hAngle : ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => (normalAngle data.seed data.profile (param : ℂ) arg.2 (sine arg)).re) point :=
    Complex.reCLM.contDiff.contDiffAt.comp point angle
  change ContDiffAt ℝ 2 (fun arg : ℝ × ℝ => (1 - arg.2) *
    (Real.cos ((normalAngle data.seed data.profile (param : ℂ) arg.2 (sine arg)).re) / √(factors arg).1 +
     Real.sin ((normalAngle data.seed data.profile (param : ℂ) arg.2 (sine arg)).re) * (√arg.2)^3 * sine arg *
       (factors arg).2.2 / √(factors arg).2.1)^2) point
  have hRad := hr.1.ne'
  have hrr := rayPos.ne'
  have hnn := normPos.ne'
  have hrn := (Real.sqrt_pos.2 rayPos).ne'
  have hnn' := (Real.sqrt_pos.2 normPos).ne'
  fun_prop (disch := assumption)

theorem sourceBeta_contDiffAt (data : MovingData) {param : ℝ} (chart : closedChart data) (hp : geoParams param)
    (logq label : ℝ) : ContDiffAt ℝ 2 (sourceBeta data param logq) label := by
  have hr := (root_spec data chart hp logq label).1
  have diff := root_contDiffAt_of_target data chart hp logq label (target_regular data chart hp _ hr)
  have hs := diff.sqrt hr.1.ne'
  have lo := Real.sqrt_nonneg (root data param logq label)
  have hi : √(root data param logq label) < 1 := by nlinarith [Real.sq_sqrt hr.1.le, hr.2]
  exact (Real.contDiffAt_arcsin (by linarith : √(root data param logq label) ≠ -1) hi.ne).comp label hs

end Cartan.FoldedSlice
