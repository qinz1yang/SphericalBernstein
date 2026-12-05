import Cartan.Spec.chord_gaussian_weak_heat_rates
import Cartan.Lib.ChordHeatMomentDerivative
import Cartan.Lib.ChordHeatNormalSquare

noncomputable section

open MeasureTheory Set Filter
open Cartan.PhysicalChordGauge Cartan.ChordHeatAreaCalculus Cartan.ChordHeatKernelCalculus
open Cartan.ChordHeatMomentDerivative Cartan.ChordHeatNormalSquare

namespace Cartan.Proof

private theorem kernel_laplacian_integral {amb half : ℕ} {surface : Set (Vec amb)}
    (charts : ClosedCharts half surface) (anchor : Vec amb) (scale : ℝ) :
    Integrable (testLaplacian surface (kernel half anchor scale)) (areaMeasure half surface) ∧
    (∫ point, testLaplacian surface (kernel half anchor scale) point ∂areaMeasure half surface) = 0 := by
  have identity := funext fun point => laplacian_field half surface anchor point scale
  rw [identity]
  exact divergence_integral charts (gradientField_smooth half anchor scale)

private theorem rate_of_kernel_tests {amb half : ℕ} {surface : Set (Vec amb)} {density : Vec amb → ℝ}
    {curvature loss drift : ℝ} (dimension : 0 < half) (charts : ClosedCharts half surface)
    (bound : CurvatureBound surface curvature) (cont : ContinuousOn density surface)
    (nonnegative : ∀ point ∈ surface, 0 ≤ density point) (lossNonneg : 0 ≤ loss) (driftNonneg : 0 ≤ drift)
    {anchor : Vec amb} (member : anchor ∈ surface)
    (weak : ∀ scale : ℝ, 0 < scale →
      (-loss) * (∫ point, density point * kernel half anchor scale point ∂areaMeasure half surface) -
        drift * (∫ point, density point * ‖fderiv ℝ (kernel half anchor scale) point‖ ∂areaMeasure half surface) ≤
      ∫ point, density point * testLaplacian surface (kernel half anchor scale) point ∂areaMeasure half surface) :
    LowerRate (moment half surface density anchor) (curvature / 4 + loss) (drift * Real.sqrt half) := by
  intro scale pos
  let measure := areaMeasure half surface
  let weight := fun point => density point * kernel half anchor scale point
  let timeTerm := fun point => density point * speed half anchor scale point
  let radial := fun point : Vec amb => ‖point - anchor‖ / (2 * scale)
  let gradTerm := fun point => weight point * radial point
  let lapTerm := fun point => density point * testLaplacian surface (kernel half anchor scale) point
  have wcont : ContinuousOn weight surface := cont.mul (kernel_smooth half anchor scale 1).continuous.continuousOn
  have wint : Integrable weight measure := area_integrable charts wcont
  have tint : Integrable timeTerm measure := area_integrable charts (cont.mul (speed_continuous _ _ _).continuousOn)
  have rcont : Continuous radial := by dsimp [radial]; fun_prop
  have gint : Integrable gradTerm measure := area_integrable charts (wcont.mul rcont.continuousOn)
  have lint : Integrable lapTerm measure := area_mul_integrable charts cont (kernel_laplacian_integral charts anchor scale).1
  have wnonneg : ∀ᵐ point ∂measure, 0 ≤ weight point := (area_ae_mem charts).mono fun point hp =>
    mul_nonneg (nonnegative point hp) (kernel_pos _ _ _ pos).le
  have gradEq : (fun point => density point * ‖fderiv ℝ (kernel half anchor scale) point‖) = gradTerm := by
    funext point
    rw [kernel_norm_fderiv half anchor point pos]
    exact (mul_assoc _ _ _).symm
  have tested := weak scale pos
  rw [gradEq] at tested
  change -loss * (∫ point, weight point ∂measure) - drift * (∫ point, gradTerm point ∂measure) ≤
    ∫ point, lapTerm point ∂measure at tested
  have pointwise : ∀ᵐ point ∂measure, lapTerm point - curvature / 4 * weight point ≤ timeTerm point := by
    filter_upwards [area_ae_mem charts] with point hp
    calc
      _ = density point * (testLaplacian surface (kernel half anchor scale) point -
        curvature / 4 * kernel half anchor scale point) := by dsimp [lapTerm, weight]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (heat_comparison charts bound hp anchor pos) (nonnegative point hp)
  have integrated := integral_mono_ae (lint.sub (wint.const_mul (curvature / 4))) tint pointwise
  simp only [Pi.sub_apply] at integrated
  rw [integral_sub lint (wint.const_mul _), integral_const_mul] at integrated
  have heat : -(curvature / 4 + loss) * (∫ point, weight point ∂measure) -
      drift * (∫ point, gradTerm point ∂measure) ≤ ∫ point, timeTerm point ∂measure := by
    linarith only [tested, integrated]
  have derivative := moment_derivative charts cont anchor pos
  refine ⟨derivative.differentiableAt, ?_⟩
  rw [derivative.deriv]
  change -(curvature / 4 + loss + drift * Real.sqrt half / Real.sqrt scale) *
    (∫ point, weight point ∂measure) ≤ ∫ point, timeTerm point ∂measure
  by_cases increasing : 0 ≤ ∫ point, timeTerm point ∂measure
  · have curvatureNonneg := (sq_nonneg _).trans (bound anchor member)
    have coefficient : 0 ≤ curvature / 4 + loss + drift * Real.sqrt half / Real.sqrt scale := by positivity
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr coefficient) (integral_nonneg_of_ae wnonneg)).trans increasing
  let root := Real.sqrt half / Real.sqrt scale
  have rootPos : 0 < root := by dsimp [root]; positivity
  have rootSq : root ^ 2 = half / scale := by
    dsimp only [root]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg half), Real.sq_sqrt pos.le]
  have timeEq point : timeTerm point = weight point * (radial point ^ 2 - half / scale) := by
    dsimp [timeTerm, speed, weight, radial]; ring
  have young : ∀ᵐ point ∂measure, 2 * root * gradTerm point ≤ timeTerm point + 2 * root ^ 2 * weight point := by
    filter_upwards [wnonneg] with point hp
    rw [timeEq, ← rootSq]
    dsimp only [gradTerm]
    nlinarith only [mul_nonneg hp (sq_nonneg (radial point - root))]
  have gradientBound := integral_mono_ae (gint.const_mul (2 * root)) (tint.add (wint.const_mul (2 * root ^ 2))) young
  simp only [Pi.add_apply] at gradientBound
  rw [integral_const_mul, integral_add tint (wint.const_mul _), integral_const_mul] at gradientBound
  have firstMoment : (∫ point, gradTerm point ∂measure) ≤ root * (∫ point, weight point ∂measure) := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * root by positivity)).mp
    nlinarith only [gradientBound, lt_of_not_ge increasing]
  rw [show drift * Real.sqrt half / Real.sqrt scale = drift * root by dsimp [root]; ring]
  linarith only [heat, mul_le_mul_of_nonneg_left firstMoment driftNonneg]

theorem chord_gaussian_weak_heat_rates : Cartan.Spec.chord_gaussian_weak_heat_rates := by
  intro amb half surface density curvature loss drift dimension charts bound cont nonnegative
    lossNonneg driftNonneg weak anchor member
  constructor
  · apply rate_of_kernel_tests dimension charts bound cont nonnegative lossNonneg driftNonneg member
    intro scale pos
    exact weak _ (kernel_smooth half anchor scale 2) (fun point _ => (kernel_pos _ _ point pos).le)
  · have unitRate := rate_of_kernel_tests (density := fun _ => 1) (loss := 0) (drift := 0)
      dimension charts bound continuousOn_const (by simp) le_rfl le_rfl member (by
        intro scale pos
        simp [(kernel_laplacian_integral charts anchor scale).2])
    simpa using unitRate

end Cartan.Proof
