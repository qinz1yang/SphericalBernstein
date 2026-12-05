import Cartan.Lib.ClosedChartGreenFormula
import Cartan.Lib.ClosedGaugeDerivativeApproximation

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
open Cartan.PhysicalChordGauge Cartan.ChordHeatAreaCalculus Cartan.ClosedChartGreenFormula
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.ClosedChartWeakBracket

variable {amb half : ℕ} {surface : Set (Vec amb)} {left right : Vec amb → Vec amb} {test : Vec amb → ℝ}

theorem trace_projected (surface : Set (Vec amb)) (point : Vec amb) (op : Vec amb →L[ℝ] Vec amb) :
    LinearMap.trace ℝ (Vec amb) (op ∘L tangentProjectionT surface point).toLinearMap =
      ∑ index, ⟪tangentFrameT surface point index, op (tangentFrameT surface point index)⟫_ℝ := by
  let tangent := tangentSpaceT surface point
  change LinearMap.trace _ _ ((op.toLinearMap ∘ₗ tangent.subtype) ∘ₗ tangent.orthogonalProjectionOnto.toLinearMap) = _
  rw [LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ tangent)]
  simp [tangentFrameT, tangent]

theorem divergence_continuousOn (charts : ClosedCharts half surface) (regular : ContDiff ℝ 1 left) :
    ContinuousOn (tangentialDivergenceT surface left) surface := by
  have traceCont : Continuous (fun op : Vec amb →L[ℝ] Vec amb => LinearMap.trace ℝ (Vec amb) op.toLinearMap) :=
    ((LinearMap.trace ℝ (Vec amb)).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
  exact (traceCont.comp_continuousOn ((regular.continuous_fderiv (by decide)).continuousOn.clm_comp
    (tangent_basics.2 _ _ _ _ charts.2).2)).congr fun point _ => (trace_projected surface point _).symm

def bracketField (surface : Set (Vec amb)) (left right : Vec amb → Vec amb) (point : Vec amb) :=
  tangentialDivergenceT surface right point • left point - tangentialDivergenceT surface left point • right point +
    fderiv ℝ left point (right point) - fderiv ℝ right point (left point)

theorem bracket_continuousOn (charts : ClosedCharts half surface) (leftReg : ContDiff ℝ 1 left)
    (rightReg : ContDiff ℝ 1 right) : ContinuousOn (bracketField surface left right) surface :=
  ((((divergence_continuousOn charts rightReg).smul leftReg.continuous.continuousOn).sub
    ((divergence_continuousOn charts leftReg).smul rightReg.continuous.continuousOn)).add
    ((leftReg.continuous_fderiv (by decide)).continuousOn.clm_apply rightReg.continuous.continuousOn)).sub
    ((rightReg.continuous_fderiv (by decide)).continuousOn.clm_apply leftReg.continuous.continuousOn)

theorem divergence_product_zero (charts : ClosedCharts half surface) (regular : ContDiff ℝ 1 left)
    (tangent : ∀ point ∈ surface, left point ∈ tangentSpaceT surface point) (testReg : ContDiff ℝ 1 test) :
    let integrand := fun point => test point * tangentialDivergenceT surface left point + fderiv ℝ test point (left point)
    Integrable integrand (areaMeasure half surface) ∧ (∫ point, integrand point ∂areaMeasure half surface) = 0 := by
  obtain ⟨integ, eqn⟩ := divergence_integral charts (testReg.fun_smul regular)
  have agrees := (area_ae_mem charts).mono fun point mem => by
    have normal := mean_normal charts mem _ (tangent point mem)
    rw [real_inner_comm] at normal
    have fixed : tangentProjectionT surface point (left point) = left point := Submodule.starProjection_eq_self_iff.mpr (tangent point mem)
    exact (show tangentialDivergenceT surface (fun p => test p • left p) point + ⟪test point • left point, meanCurvatureT surface point⟫_ℝ =
      test point * tangentialDivergenceT surface left point + fderiv ℝ test point (left point) by
        rw [divergence_smul point (regular.differentiable (by decide) _) (testReg.differentiable (by decide) _),
          real_inner_smul_left, normal, mul_zero, add_zero, fixed])
  exact ⟨integ.congr agrees, (integral_congr_ae agrees).symm.trans eqn⟩

theorem bracket_smooth (charts : ClosedCharts half surface) (leftReg : ContDiff ℝ 1 left)
    (rightReg : ContDiff ℝ 1 right) (leftTan : ∀ point ∈ surface, left point ∈ tangentSpaceT surface point)
    (rightTan : ∀ point ∈ surface, right point ∈ tangentSpaceT surface point) (testReg : ContDiff ℝ 2 test) :
    (∫ point, fderiv ℝ test point (bracketField surface left right point) ∂areaMeasure half surface) = 0 := by
  let deriv := fderiv ℝ test
  have derivReg : ContDiff ℝ 1 deriv := testReg.fderiv_right (by decide)
  obtain ⟨leftInt, leftZero⟩ := divergence_product_zero charts rightReg rightTan (derivReg.clm_apply leftReg)
  obtain ⟨rightInt, rightZero⟩ := divergence_product_zero charts leftReg leftTan (derivReg.clm_apply rightReg)
  refine Eq.trans ?_ ((integral_sub leftInt rightInt).trans (by rw [leftZero, rightZero, sub_self]))
  apply integral_congr_ae
  filter_upwards with point
  dsimp only [bracketField, Pi.sub_apply]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, fderiv_clm_apply (derivReg.differentiable (by decide) _)
    (leftReg.differentiable (by decide) _), fderiv_clm_apply (derivReg.differentiable (by decide) _)
    (rightReg.differentiable (by decide) _), add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  dsimp only [deriv]
  rw [(testReg.contDiffAt.isSymmSndFDerivAt (by simp)).eq (right point) (left point)]
  ring

theorem bracket_integral (charts : ClosedCharts half surface) (leftReg : ContDiff ℝ 1 left)
    (rightReg : ContDiff ℝ 1 right) (leftTan : ∀ point ∈ surface, left point ∈ tangentSpaceT surface point)
    (rightTan : ∀ point ∈ surface, right point ∈ tangentSpaceT surface point) (testReg : ContDiff ℝ 1 test) :
    (∫ point, fderiv ℝ test point (bracketField surface left right point) ∂areaMeasure half surface) = 0 := by
  let field := bracketField surface left right
  let area := areaMeasure half surface
  have fieldCont : ContinuousOn field surface := bracket_continuousOn charts leftReg rightReg
  have fieldInt := area_integrable charts fieldCont.norm
  let mass := ∫ point, ‖field point‖ ∂area
  have massNonneg : 0 ≤ mass := integral_nonneg fun _ => norm_nonneg _
  let value := ∫ point, fderiv ℝ test point (field point) ∂area
  change value = 0
  by_contra nz
  have pos : 0 < ‖value‖ := norm_pos_iff.mpr nz
  let error := ‖value‖ / (mass + 1)
  obtain ⟨smooth, reg, approx⟩ := ClosedGaugeDerivativeApproximation.approximate testReg charts.1
    (show 0 < error by dsimp [error]; positivity)
  have bound : ‖∫ point, fderiv ℝ test point (field point) - fderiv ℝ smooth point (field point) ∂area‖ ≤
      ∫ point, error * ‖field point‖ ∂area := by
    apply norm_integral_le_of_norm_le (fieldInt.const_mul error)
    filter_upwards [area_ae_mem charts] with point mem
    change ‖(fderiv ℝ test point - fderiv ℝ smooth point) (field point)‖ ≤ _
    exact ((fderiv ℝ test point - fderiv ℝ smooth point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_rev ..).trans_le (approx point mem)) (norm_nonneg _))
  rw [integral_sub (area_integrable charts ((testReg.continuous_fderiv (by decide)).continuousOn.clm_apply fieldCont))
    (area_integrable charts ((reg.continuous_fderiv (by decide)).continuousOn.clm_apply fieldCont)),
    bracket_smooth charts leftReg rightReg leftTan rightTan reg, sub_zero, integral_const_mul] at bound
  change ‖value‖ ≤ error * mass at bound
  have small : error * mass < ‖value‖ := by
    dsimp [error]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    rw [mul_add, mul_one]
    exact lt_add_of_pos_right _ (abs_pos.mpr nz)
  exact (not_lt_of_ge bound) small

end Cartan.ClosedChartWeakBracket
