import Cartan.Lib.IntrinsicChartAreaIntegral
import Cartan.Lib.IntrinsicChartGradientBounds
import Cartan.Lib.SchauderIntrinsicEnergyDensity

noncomputable section

open Set Function MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal

namespace Cartan.SchauderPatchIntrinsicEnergy

open PhysicalSchauderAtlas PhysicalHessianEnergyCore SchauderIntrinsicEnergyDensity
open SchauderAtlasIntrinsicGeometry
open SchauderShortGraphPatchGeometry (chart_mem chart_inj)

private theorem square_comparison {value smaller larger bound : ℝ} (nonneg : 0 ≤ smaller)
    (comparison : smaller ≤ bound * larger) :
    value ^ 2 + smaller ^ 2 ≤ (1 + bound ^ 2) * (value ^ 2 + larger ^ 2) := by
  have square : smaller ^ 2 ≤ (bound * larger) ^ 2 := by gcongr
  nlinarith [sq_nonneg (bound * value), sq_nonneg larger]

theorem energy_comparison {dim amb : ℕ} {carrier : Set (Vec amb)} (atlas : Atlas dim amb carrier)
    (patch : PhysicalSchauderAtlas.Patch dim amb carrier) :
    ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧ ∀ {field : Vec amb → ℝ}, ContDiff ℝ 2 field →
      ∀ radius : ℝ, radius ≤ 2 →
        let energy := ballEnergy radius (field ∘ patch.chart)
        let mass := ∫ point in patch.chart '' ball dim radius, surfaceDensity carrier field point ∂μH[(dim : ℝ)]
        lower * energy ≤ mass ∧ mass ≤ upper * energy := by
  let disk := Metric.closedBall (0 : Vec dim) 2
  have compactDisk : IsCompact disk := isCompact_closedBall _ _
  have nonemptyDisk : disk.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have diskSub : disk ⊆ ball dim 3 := Metric.closedBall_subset_ball (by norm_num)
  let jac := fun coord => (fderiv ℝ patch.chart coord).normDet
  have derivCont := (patch.regular.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by decide)).mono diskSub
  have jacCont : ContinuousOn jac disk := PatchHausdorffArea.continuous_normDet.comp_continuousOn derivCont
  have jacPos (coord) (inside : coord ∈ disk) : 0 < jac coord := by
    have rank := (chart_left_differential patch (diskSub inside)).injective
    exact lt_of_le_of_ne (fderiv ℝ patch.chart coord).normDet_nonneg
      (fun eqn => (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp eqn.symm) (LinearMap.ker_eq_bot.mpr rank))
  obtain ⟨minCoord, minMem, minimum⟩ := compactDisk.exists_isMinOn nonemptyDisk jacCont
  obtain ⟨maxCoord, maxMem, maximum⟩ := compactDisk.exists_isMaxOn nonemptyDisk jacCont
  obtain ⟨derivBound, derivLe⟩ := compactDisk.exists_bound_of_continuousOn derivCont
  let scale : ℝ := PatchHausdorffArea.normalization dim
  have scalePos : 0 < scale := NNReal.coe_pos.mpr (PatchHausdorffArea.normalization_pos _)
  let down := 1 + derivBound ^ 2
  let up := 1 + ‖patch.project‖ ^ 2
  have downPos : 0 < down := by dsimp [down]; positivity
  have upPos : 0 < up := by dsimp [up]; positivity
  let lower := scale * jac minCoord / down
  let upper := scale * jac maxCoord * up
  refine ⟨lower, upper, div_pos (mul_pos scalePos (jacPos _ minMem)) downPos,
    mul_pos (mul_pos scalePos (jacPos _ maxMem)) upPos, ?_⟩
  intro field regular radius radiusLe
  let trace := field ∘ patch.chart
  let source := coordinateDensity trace
  let target := surfaceDensity carrier field
  let weighted := fun coord => scale * (jac coord * target (patch.chart coord))
  have ballSub : ball dim radius ⊆ disk := (Metric.ball_subset_ball radiusLe).trans Metric.ball_subset_closedBall
  have chartReg {coord} (inside : coord ∈ ball dim 3) : ContDiffAt ℝ 1 patch.chart coord :=
    (patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds inside)).of_le (by decide)
  have traceReg : ContDiffOn ℝ 2 trace (ball dim 3) := regular.comp_contDiffOn (patch.regular.of_le (by decide))
  have targetCont : ContinuousOn target carrier := surfaceDensity_continuousOn atlas regular
  have weightedCont : ContinuousOn weighted disk := continuousOn_const.mul (jacCont.mul
    (targetCont.comp (patch.regular.continuousOn.mono diskSub) (fun _ inside => chart_mem patch (diskSub inside))))
  have sourceInt : IntegrableOn source (ball dim radius) :=
    (((coordinateDensity_continuousOn Metric.isOpen_ball traceReg).mono diskSub).integrableOn_compact compactDisk).mono_set ballSub
  have weightedInt : IntegrableOn weighted (ball dim radius) := (weightedCont.integrableOn_compact compactDisk).mono_set ballSub
  have pointwise (coord) (inside : coord ∈ ball dim radius) :
      lower * source coord ≤ weighted coord ∧ weighted coord ≤ upper * source coord := by
    have inDisk := ballSub inside
    have inThree := diskSub inDisk
    let projected := EuclidVar.Analysis.GeometricMeasure.Submanifold.tangentProjectionT carrier (patch.chart coord)
      (gradient field (patch.chart coord))
    obtain ⟨hgrad, hproj⟩ := IntrinsicChartGradientBounds.chart_gradient_bounds
      ((chartReg inThree).differentiableAt_one) (regular.differentiable (by decide) _) patch.project
      (chart_left_differential patch inThree) (chart_tangent_range patch (compact_carrier atlas).isClosed inThree)
    have downBound : source coord ≤ down * target (patch.chart coord) :=
      square_comparison (norm_nonneg _) (hgrad.trans (mul_le_mul_of_nonneg_right (derivLe coord inDisk) (norm_nonneg projected)))
    have upBound : target (patch.chart coord) ≤ up * source coord := square_comparison (norm_nonneg _) hproj
    have sourcePos : 0 ≤ source coord := coordinateDensity_nonneg _ _
    have targetPos : 0 ≤ target (patch.chart coord) := surfaceDensity_nonneg _ _ _
    constructor
    · calc
        lower * source coord = scale * (jac minCoord * (source coord / down)) := by dsimp only [lower]; ring
        _ ≤ weighted coord := mul_le_mul_of_nonneg_left (mul_le_mul (isMinOn_iff.mp minimum coord inDisk)
          ((div_le_iff₀ downPos).mpr (by simpa only [mul_comm down] using downBound))
          (div_nonneg sourcePos downPos.le) (jacPos coord inDisk).le) scalePos.le
    · calc
        weighted coord ≤ scale * (jac maxCoord * (up * source coord)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (isMaxOn_iff.mp maximum coord inDisk) upBound targetPos
            (jacPos _ maxMem).le) scalePos.le
        _ = upper * source coord := by dsimp only [upper]; ring
  have area : (∫ point in patch.chart '' ball dim radius, target point ∂μH[(dim : ℝ)]) =
      ∫ coord in ball dim radius, weighted coord := by
    rw [IntrinsicChartAreaIntegral.real_weighted_chart Metric.isOpen_ball.measurableSet
      (fun _ hc => chartReg (diskSub (ballSub hc)))
      (fun _ hc => (chart_left_differential patch (diskSub (ballSub hc))).injective)
      ((chart_inj patch).mono (ballSub.trans diskSub))
      (targetCont.mono (image_subset_iff.mpr fun _ hc => chart_mem patch (diskSub (ballSub hc))))
      (surfaceDensity_nonneg _ _)]
    exact (integral_const_mul scale _).symm
  change lower * (∫ coord in ball dim radius, source coord) ≤ _ ∧ _ ≤ upper * (∫ coord in ball dim radius, source coord)
  rw [← integral_const_mul, ← integral_const_mul, area]
  exact ⟨setIntegral_mono_on (sourceInt.const_mul _) weightedInt Metric.isOpen_ball.measurableSet
    (fun coord hc => (pointwise coord hc).1), setIntegral_mono_on weightedInt (sourceInt.const_mul _)
    Metric.isOpen_ball.measurableSet (fun coord hc => (pointwise coord hc).2)⟩

end Cartan.SchauderPatchIntrinsicEnergy
