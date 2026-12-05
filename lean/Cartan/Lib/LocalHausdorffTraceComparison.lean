import Cartan.Lib.ChordHeatAreaCalculus
import Mathlib.Analysis.Calculus.BumpFunction.Basic

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal ContDiff
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.LocalHausdorffTraceComparison

open PhysicalChordGauge ChordHeatAreaCalculus

variable {amb half : ℕ} {surface : Set (Vec amb)}

theorem upper_of_tests (charts : ClosedCharts half surface) {other : Measure (Vec amb)} [IsFiniteMeasure other]
    (supported : ∀ᵐ point ∂other, point ∈ surface) {left right : Vec amb → ℝ}
    (leftReg : ContinuousOn left surface) (rightReg : ContinuousOn right surface)
    (tests : ∀ test : Vec amb → ℝ, ContDiff ℝ 2 test →
      (∫ point, test point * left point ∂areaMeasure half surface) = ∫ point, test point * right point ∂other)
    {point : Vec amb} (member : point ∈ surface) {cap : ℝ≥0} {radius : ℝ} (positive : 0 < radius)
    (domination : other.restrict (ball point radius) ≤ cap • (areaMeasure half surface).restrict (ball point radius)) :
    left point ≤ cap * max (right point) 0 := by
  let mass := areaMeasure half surface
  have integrableOther {field : Vec amb → ℝ} (cont : ContinuousOn field surface) : Integrable field other := by
    have law := cont.integrableOn_compact (μ := other) charts.1
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem supported] at law
  by_contra! gap
  have nearby := (continuousWithinAt_const.mul ((rightReg point member).max (continuousWithinAt_const (b := (0 : ℝ))))).eventually_lt
    (leftReg point member) gap
  obtain ⟨delta, deltaPos, inside⟩ := Metric.mem_nhdsWithin_iff.mp nearby
  let width := min radius delta
  have widthPos : 0 < width := lt_min positive deltaPos
  let bump : ContDiffBump point := ⟨width / 2, width, by positivity, by linarith⟩
  let weight := fun site => bump site * max (right site) 0
  have weightReg : ContinuousOn weight surface := fun site hs => bump.continuous.continuousWithinAt.mul ((rightReg site hs).max continuousWithinAt_const)
  have weightPos (site) : 0 ≤ weight site := mul_nonneg bump.nonneg (le_max_right ..)
  have widthBound : ball point bump.rOut ⊆ ball point radius := ball_subset_ball (min_le_left ..)
  have vanishes (site) (out : site ∉ ball point radius) : weight site = 0 := by
    have zero : bump site = 0 := by
      apply Function.notMem_support.mp
      rw [bump.support_eq]; exact mt (@widthBound site) out
    simp [weight, zero]
  have upper : (∫ site, bump site * left site ∂mass) ≤ cap * ∫ site, weight site ∂mass := by
    rw [show (∫ site, bump site * left site ∂mass) = _ from tests bump bump.contDiff]
    calc _ ≤ ∫ site, weight site ∂other := integral_mono_ae (integrableOther (bump.continuous.continuousOn.mul rightReg))
            (integrableOther weightReg) (.of_forall fun site => mul_le_mul_of_nonneg_left (le_max_left ..) bump.nonneg)
         _ = ∫ site in ball point radius, weight site ∂other := (setIntegral_eq_integral_of_forall_compl_eq_zero vanishes).symm
         _ ≤ ∫ site, weight site ∂(cap • mass.restrict (ball point radius)) := integral_mono_measure domination
            (.of_forall weightPos) (((area_integrable charts weightReg).restrict).smul_measure_nnreal)
         _ = _ := by rw [integral_smul_nnreal_measure, setIntegral_eq_integral_of_forall_compl_eq_zero vanishes]; rfl
  let residual := fun site => bump site * left site - (cap : ℝ) * weight site
  have strict (site) (ons : site ∈ surface) (near : site ∈ ball point bump.rOut) : 0 < residual site := by
    have hb := inside ⟨ball_subset_ball (min_le_right radius delta) near, ons⟩
    change (cap : ℝ) * max (right site) 0 < left site at hb
    change 0 < bump site * left site - cap * (bump site * max (right site) 0)
    nlinarith only [mul_lt_mul_of_pos_left hb (bump.pos_of_mem_ball near)]
  have nonneg : 0 ≤ᵐ[mass] residual := by
    filter_upwards [area_ae_mem charts] with site ons
    by_cases near : site ∈ ball point bump.rOut
    · exact (strict site ons near).le
    · have zero := bump.zero_of_le_dist (not_lt.mp near)
      simp [residual, weight, zero]
  have posSet : 0 < mass (ball point bump.rOut) := by
    rw [show mass = _ from area_eq_restrict half surface, Measure.restrict_apply isOpen_ball.measurableSet, inter_comm]
    exact (isEuclideanSubmanifold_hausdorff_finite_pos _ _ _ _ charts.2).2 point member _ isOpen_ball
      (mem_ball_self bump.rOut_pos)
  have posSupport : 0 < mass (Function.support residual) := posSet.trans_le (measure_mono_ae (by
    filter_upwards [area_ae_mem charts] with site ons
    intro near
    exact (strict site ons near).ne'))
  have termInt := area_integrable charts (bump.continuous.continuousOn.mul leftReg)
  have restInt := (area_integrable charts weightReg).const_mul (cap : ℝ)
  change Integrable (fun site => bump site * left site) mass at termInt
  change Integrable (fun site => (cap : ℝ) * weight site) mass at restInt
  have result := (integral_pos_iff_support_of_nonneg_ae nonneg (termInt.sub restInt)).2 posSupport
  change 0 < ∫ site, bump site * left site - (cap : ℝ) * weight site ∂mass at result
  rw [integral_sub termInt restInt, integral_const_mul] at result
  linarith

theorem factor_of_tests (charts : ClosedCharts half surface) {other : Measure (Vec amb)} [IsFiniteMeasure other]
    (supported : ∀ᵐ point ∂other, point ∈ surface) {left right : Vec amb → ℝ}
    (leftReg : ContinuousOn left surface) (rightReg : ContinuousOn right surface)
    (tests : ∀ test : Vec amb → ℝ, ContDiff ℝ 2 test →
      (∫ point, test point * left point ∂areaMeasure half surface) = ∫ point, test point * right point ∂other)
    {point : Vec amb} (member : point ∈ surface) {cap : ℝ≥0} {radius : ℝ} (positive : 0 < radius)
    (domination : other.restrict (ball point radius) ≤ cap • (areaMeasure half surface).restrict (ball point radius)) :
    ∃ coef ∈ Icc (0 : ℝ) (cap : ℝ), left point = coef * right point := by
  have upper := upper_of_tests charts supported leftReg rightReg tests member positive domination
  have lower := upper_of_tests charts supported leftReg.neg rightReg.neg (fun test regular => by
    simpa only [Pi.neg_apply, mul_neg, integral_neg] using congrArg Neg.neg (tests test regular)) member positive domination
  simp only [Pi.neg_apply] at lower
  rcases lt_trichotomy (right point) 0 with negative | zero | positiveRight
  · rw [max_eq_right negative.le, mul_zero] at upper
    rw [max_eq_left (neg_nonneg.mpr negative.le), mul_neg, neg_le_neg_iff] at lower
    exact ⟨left point / right point, ⟨(div_nonneg_iff.mpr (Or.inr ⟨upper, negative.le⟩)),
      (div_le_iff_of_neg negative).mpr lower⟩, (div_mul_cancel₀ _ negative.ne).symm⟩
  · simp [zero] at upper lower
    exact ⟨0, ⟨le_rfl, cap.coe_nonneg⟩, by rw [zero_mul]; linarith⟩
  · rw [max_eq_left positiveRight.le] at upper
    rw [max_eq_right (neg_nonpos.mpr positiveRight.le), mul_zero, neg_nonpos] at lower
    exact ⟨left point / right point, ⟨div_nonneg lower positiveRight.le,
      (div_le_iff₀ positiveRight).mpr upper⟩, (div_mul_cancel₀ _ positiveRight.ne').symm⟩

end Cartan.LocalHausdorffTraceComparison
