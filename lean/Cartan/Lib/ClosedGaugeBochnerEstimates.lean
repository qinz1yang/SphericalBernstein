import Cartan.Lib.ChordHeatAreaCalculus
import Cartan.Lib.PhysicalDistanceBochnerForms

noncomputable section

open Set MeasureTheory
open Cartan.PhysicalChordGauge Cartan.PhysicalDistanceBochnerForms Cartan.ChordHeatAreaCalculus
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.ClosedGaugeBochnerEstimates

variable {amb half : ℕ} {surface : Set (Vec amb)} {distance energy test : Vec amb → ℝ}
  {scale trace drift : ℝ}

def density (surface : Set (Vec amb)) (distance : Vec amb → ℝ) (scale trace : ℝ) (point : Vec amb) :=
  gaugeEnergy surface distance scale point + trace ^ 2

def bochnerIntegrand (surface : Set (Vec amb)) (distance test : Vec amb → ℝ) (scale : ℝ)
    (point : Vec amb) :=
  let lap := testLaplacian surface distance point
  2 * (test point * (gaussRemainder surface distance scale point - lap ^ 2 +
    scale ^ 2 * distance point * lap) - lap * fderiv ℝ test point (tangentialGradient surface distance point))

theorem density_nonneg (point : Vec amb) : 0 ≤ density surface distance scale trace point := by
  unfold density gaugeEnergy
  positivity

theorem density_continuousOn (charts : ClosedCharts half surface) (reg : ContDiff ℝ 2 distance) :
    ContinuousOn (density surface distance scale trace) surface := by
  have proj := (tangent_basics.2 _ _ _ _ charts.2).2
  have grad : Continuous (gradient distance) :=
    (InnerProductSpace.toDual ℝ (Vec amb)).symm.continuous.comp (reg.continuous_fderiv (by decide))
  exact (((proj.clm_apply grad.continuousOn).norm.pow 2).add
    ((continuousOn_const.mul reg.continuous.continuousOn).pow 2)).add continuousOn_const

theorem bochnerIntegrand_lower (scaleNonneg : 0 ≤ scale)
    (bounds : LaplaceBounds surface distance scale trace drift) {point : Vec amb} (mem : point ∈ surface)
    (remainder : 0 ≤ gaussRemainder surface distance scale point) (positive : 0 ≤ test point) :
    -(2 * drift ^ 2 + 2 * scale * drift) * (density surface distance scale trace point * test point) -
        drift * (density surface distance scale trace point * ‖fderiv ℝ test point‖) ≤
      bochnerIntegrand surface distance test scale point := by
  let mass := density surface distance scale trace point
  let lap := testLaplacian surface distance point
  let slope := tangentialGradient surface distance point
  have massNonneg : 0 ≤ mass := density_nonneg _
  obtain ⟨lapBound, slopeBound⟩ := bounds point mem
  change |lap| ≤ drift * √mass at lapBound
  change 2 * |lap| * ‖slope‖ ≤ drift * mass at slopeBound
  have heightBound : |scale * distance point| ≤ √mass := by
    apply (Real.le_sqrt (abs_nonneg _) massNonneg).2
    rw [sq_abs]
    change _ ≤ ‖slope‖ ^ 2 + _ + trace ^ 2
    linarith only [sq_nonneg ‖slope‖, sq_nonneg trace]
  have lapSquare := mul_self_le_mul_self (abs_nonneg lap) lapBound
  rw [← sq, sq_abs, ← sq, mul_pow, Real.sq_sqrt massNonneg] at lapSquare
  have cross := mul_le_mul heightBound lapBound (abs_nonneg lap) (Real.sqrt_nonneg _)
  rw [← abs_mul, mul_left_comm, ← sq, Real.sq_sqrt massNonneg] at cross
  have heightLower := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans cross) scaleNonneg
  have reactionLower : -(2 * drift ^ 2 + 2 * scale * drift) * mass ≤
      2 * (gaussRemainder surface distance scale point - lap ^ 2 + scale ^ 2 * distance point * lap) := by
    linarith only [lapSquare, heightLower, remainder]
  have normBound := (fderiv ℝ test point).le_opNorm slope
  rw [Real.norm_eq_abs] at normBound
  have pairBound : 2 * (lap * fderiv ℝ test point slope) ≤ drift * mass * ‖fderiv ℝ test point‖ := calc
    _ ≤ 2 * (|lap| * |fderiv ℝ test point slope|) := by rw [← abs_mul]; gcongr; exact le_abs_self _
    _ ≤ 2 * (|lap| * (‖fderiv ℝ test point‖ * ‖slope‖)) := by gcongr
    _ = (2 * |lap| * ‖slope‖) * ‖fderiv ℝ test point‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right slopeBound (norm_nonneg _)
  change _ * (mass * _) - _ * (mass * _) ≤ 2 * (_ * (_ - lap ^ 2 + _ * _ * lap) - lap * _)
  linarith only [mul_le_mul_of_nonneg_right reactionLower positive, pairBound]

theorem weakBound_of_integrated_identity (charts : ClosedCharts half surface) (reg : ContDiff ℝ 2 distance)
    (scaleNonneg : 0 ≤ scale) (driftNonneg : 0 ≤ drift)
    (agrees : EqOn energy (gaugeEnergy surface distance scale) surface)
    (bounds : LaplaceBounds surface distance scale trace drift)
    (remainder : ∀ point ∈ surface, 0 ≤ gaussRemainder surface distance scale point)
    (identity : ∀ test : Vec amb → ℝ, ContDiff ℝ 2 test →
      (∫ point, density surface distance scale trace point * testLaplacian surface test point
        ∂areaMeasure half surface) = ∫ point, bochnerIntegrand surface distance test scale point
        ∂areaMeasure half surface) :
    WeakBound half surface (fun point => energy point + trace ^ 2) (2 * drift ^ 2 + 2 * scale * drift) drift := by
  intro test regular nonneg
  let mass := density surface distance scale trace
  let area := areaMeasure half surface
  let loss := 2 * drift ^ 2 + 2 * scale * drift
  have massEq (weight : Vec amb → ℝ) :
      (∫ point, (energy point + trace ^ 2) * weight point ∂area) = ∫ point, mass point * weight point ∂area :=
    integral_congr_ae ((area_ae_mem charts).mono fun point mem => by change (_ + _) * _ = (_ + _) * _; rw [agrees mem])
  change -loss * _ - drift * _ ≤ _
  rw [massEq test, massEq (fun point => ‖fderiv ℝ test point‖), massEq (testLaplacian surface test), identity test regular]
  have massCont : ContinuousOn mass surface := density_continuousOn charts reg
  have valueInt : Integrable (fun point => mass point * test point) area :=
    area_integrable charts (massCont.mul regular.continuous.continuousOn)
  have derivInt : Integrable (fun point => mass point * ‖fderiv ℝ test point‖) area :=
    area_integrable charts (massCont.mul (regular.continuous_fderiv (by decide)).norm.continuousOn)
  by_cases integ : Integrable (bochnerIntegrand surface distance test scale) area
  · rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (valueInt.const_mul _) (derivInt.const_mul _)]
    exact integral_mono_ae ((valueInt.const_mul _).sub (derivInt.const_mul _)) integ
      ((area_ae_mem charts).mono fun point mem => bochnerIntegrand_lower scaleNonneg bounds mem
        (remainder point mem) (nonneg point mem))
  · rw [integral_undef integ]
    have values : 0 ≤ ∫ point, mass point * test point ∂area := integral_nonneg_of_ae
      ((area_ae_mem charts).mono fun point mem => mul_nonneg (density_nonneg _) (nonneg point mem))
    have derivs : 0 ≤ ∫ point, mass point * ‖fderiv ℝ test point‖ ∂area :=
      integral_nonneg fun point => mul_nonneg (density_nonneg _) (norm_nonneg _)
    have lossNonneg : 0 ≤ loss := by dsimp [loss]; positivity
    linarith only [mul_nonneg lossNonneg values, mul_nonneg driftNonneg derivs]

end Cartan.ClosedGaugeBochnerEstimates
