import Cartan.Lib.ChordHeatAreaCalculus
import Cartan.Lib.PhysicalDistanceBochnerForms
import Cartan.Lib.FrozenGradientSystem

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped InnerProductSpace
open Cartan.PhysicalChordGauge Cartan.PhysicalDistanceBochnerForms Cartan.ChordHeatAreaCalculus
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.ClosedChartGreenFormula

variable {amb half : ℕ} {surface : Set (Vec amb)} {test weight : Vec amb → ℝ}

theorem gradient_contDiff_one (regular : ContDiff ℝ 2 test) : ContDiff ℝ 1 (gradient test) :=
  (toDual ℝ (Vec amb)).symm.toContinuousLinearEquiv.contDiff.comp (regular.fderiv_right (by decide))

theorem laplacian_eq_divergence (regular : ContDiff ℝ 2 test) (point : Vec amb) :
    testLaplacian surface test point = tangentialDivergenceT surface (gradient test) point +
      ⟪gradient test point, meanCurvatureT surface point⟫_ℝ := by
  simp only [testLaplacian, tangentialDivergenceT]
  rw [inner_gradient_left]
  congr 1
  apply Finset.sum_congr rfl
  intro index _
  rw [real_inner_comm]
  exact (FrozenGradientSystem.inner_fderiv_gradient regular.contDiffAt _ _).symm

theorem tangentProjection_sum (surface : Set (Vec amb)) (point vector : Vec amb) :
    tangentProjectionT surface point vector =
      ∑ index, ⟪tangentFrameT surface point index, vector⟫_ℝ • tangentFrameT surface point index := by
  let tangent := tangentSpaceT surface point
  exact (congrArg tangent.subtype ((stdOrthonormalBasis ℝ tangent).orthogonalProjectionOnto_apply_eq_sum vector)).trans
    (by simp [tangentFrameT, tangent])

theorem divergence_smul (point : Vec amb) {field : Vec amb → Vec amb}
    (fieldReg : DifferentiableAt ℝ field point) (weightReg : DifferentiableAt ℝ weight point) :
    tangentialDivergenceT surface (fun base => weight base • field base) point =
      weight point * tangentialDivergenceT surface field point +
        fderiv ℝ weight point (tangentProjectionT surface point (field point)) := by
  have jet := (weightReg.hasFDerivAt.smul fieldReg.hasFDerivAt).fderiv
  change fderiv ℝ (fun base => weight base • field base) point = _ at jet
  simp only [tangentialDivergenceT, jet, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    inner_add_right, real_inner_smul_right, Finset.sum_add_distrib, Finset.mul_sum,
    tangentProjection_sum, map_sum, map_smul, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro index _
  ring

theorem green (charts : ClosedCharts half surface) (weightReg : ContDiff ℝ 1 weight)
    (regular : ContDiff ℝ 2 test) :
    (∫ point, weight point * testLaplacian surface test point ∂areaMeasure half surface) =
      -(∫ point, fderiv ℝ weight point (tangentialGradient surface test point) ∂areaMeasure half surface) := by
  let flux := fun point => fderiv ℝ weight point (tangentialGradient surface test point)
  let main := fun point => weight point * testLaplacian surface test point
  have gradReg := gradient_contDiff_one regular
  have fieldReg := weightReg.fun_smul gradReg
  obtain ⟨integ, cancel⟩ := divergence_integral charts fieldReg
  have equality : (fun point => tangentialDivergenceT surface (fun base => weight base • gradient test base) point +
      ⟪weight point • gradient test point, meanCurvatureT surface point⟫_ℝ) = fun point => main point + flux point := by
    funext point
    rw [divergence_smul point (gradReg.differentiable (by decide) _) (weightReg.differentiable (by decide) _),
      real_inner_smul_left]
    dsimp [main, flux, tangentialGradient]
    rw [laplacian_eq_divergence regular]
    ring
  rw [equality] at integ cancel
  have proj := (tangent_basics.2 _ _ _ _ charts.2).2
  have fluxInt : Integrable flux (areaMeasure half surface) := area_integrable charts
    ((weightReg.continuous_fderiv (by decide)).continuousOn.clm_apply
      (proj.clm_apply gradReg.continuous.continuousOn))
  have mainInt : Integrable main (areaMeasure half surface) := by
    change Integrable (main + flux) _ at integ
    simpa only [add_sub_cancel_right] using integ.sub fluxInt
  rw [integral_add mainInt fluxInt] at cancel
  exact eq_neg_of_add_eq_zero_left cancel

theorem green_symm (charts : ClosedCharts half surface) (weightReg : ContDiff ℝ 2 weight)
    (regular : ContDiff ℝ 2 test) :
    (∫ point, weight point * testLaplacian surface test point ∂areaMeasure half surface) =
      ∫ point, test point * testLaplacian surface weight point ∂areaMeasure half surface := by
  rw [green charts (weightReg.of_le (by decide)) regular, green charts (regular.of_le (by decide)) weightReg]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro point
  simp only [tangentialGradient, ← inner_gradient_left, tangentProjectionT]
  rw [← Submodule.inner_starProjection_left_eq_right, real_inner_comm]

end Cartan.ClosedChartGreenFormula
