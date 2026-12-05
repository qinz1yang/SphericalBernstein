import Cartan.Lib.FoldedTestClosureGeometry
import Cartan.Lib.FoldedTestClosureMasks

noncomputable section

open MeasureTheory Set Filter Real
open scoped Topology ContDiff

namespace Cartan.FoldedTestClosureIntegration

open Folded SharpContinuation FoldedBracketingDensity FoldedBracketingCoefficients
open FoldedTestClosureGeometry MovingWindowForms CylinderTailWeight CylinderTestJets

def fullDensity (param : ℝ) (sectionMap : Field (Vec 4)) (speed : Field ℝ) (point : ℝ × ℝ) :=
  radialMass param point.1 * density param sectionMap speed point.1 point.2

variable {param : ℝ} {sectionMap : Field (Vec 4)}

theorem full_nonneg (positive : 0 < param) (geometry : Bounds param sectionMap)
    (speed : Field ℝ) (point : ℝ × ℝ) (inside : point ∈ strip) : 0 ≤ fullDensity param sectionMap speed point :=
  mul_nonneg (mass_nonneg positive.le _) (mul_nonneg (weight_bounds geometry _ inside.2).1
    (add_nonneg (sq_nonneg _) (slope_nonnegative ..)))

theorem full_measurable (positive : 0 < param) (geometry : Bounds param sectionMap)
    {speed : Field ℝ} (smooth : ChamberSmooth speed) : AEStronglyMeasurable (fullDensity param sectionMap speed) stripMeasure := by
  rw [stripMeasure_eq]
  apply ContinuousOn.aestronglyMeasurable _ (MeasurableSet.univ.prod measurableSet_Ioo)
  intro point hp
  exact (((CylinderTailWeight.mass_continuous positive.le).continuousAt.comp continuousAt_fst).mul
    (density_cont (time := point.1) positive geometry smooth hp.2)).continuousWithinAt

theorem full_integral {speed : Field ℝ} (int : Integrable (fullDensity param sectionMap speed) stripMeasure) :
    energySq param sectionMap speed = ∫ point, fullDensity param sectionMap speed point ∂stripMeasure := by
  rw [← FoldedContactTestIntegral.chamber_eq int, energy_eq]
  apply integral_congr_ae
  filter_upwards [] with time
  unfold fullDensity sliceIntegral
  rw [interval_eq, ← integral_const_mul]

theorem full_congr {first second : Field ℝ} {point : ℝ × ℝ}
    (same : Function.uncurry first =ᶠ[𝓝 point] Function.uncurry second) :
    fullDensity param sectionMap first point = fullDensity param sectionMap second point := by
  have axis (index : Fin 2) : derivAxis index first point.1 point.2 = derivAxis index second point.1 point.2 :=
    (FoldedHessianMeridianJet.axis_germ same index).eq_of_nhds
  have value : first point.1 point.2 = second point.1 point.2 := same.eq_of_nhds
  simp only [fullDensity,FoldedBracketingDensity.density,slopeSq,axis,value]

theorem energy_limit (positive : 0 < param) (geometry : Bounds param sectionMap)
    {family : ℕ → Field ℝ} {limit : Field ℝ} (smooth : ∀ index, ChamberSmooth (family index))
    (smoothLimit : ChamberSmooth limit) {major : ℝ × ℝ → ℝ} (intMajor : Integrable major stripMeasure)
    (bound : ∀ index point, point ∈ strip → fullDensity param sectionMap (family index) point ≤ major point)
    (germs : ∀ point ∈ strip, ∀ᶠ index in atTop, Function.uncurry (family index) =ᶠ[𝓝 point] Function.uncurry limit) :
    Tendsto (fun index => energySq param sectionMap (family index)) atTop (𝓝 (energySq param sectionMap limit)) := by
  have meas := fun index => full_measurable positive geometry (smooth index)
  have normBound (index : ℕ) : ∀ᵐ point ∂stripMeasure, ‖fullDensity param sectionMap (family index) point‖ ≤ major point := by
    filter_upwards [ae_mem_strip] with point hp
    rw [Real.norm_of_nonneg (full_nonneg positive geometry _ _ hp)]
    exact bound index point hp
  have int := fun index => intMajor.mono' (meas index) (normBound index)
  have eventuallySame (point : ℝ × ℝ) (hp : point ∈ strip) :
      ∀ᶠ index in atTop, fullDensity param sectionMap (family index) point = fullDensity param sectionMap limit point :=
    (germs _ hp).mono fun _ h => full_congr h
  have limitInt : Integrable (fullDensity param sectionMap limit) stripMeasure := by
    apply intMajor.mono' (full_measurable positive geometry smoothLimit)
    filter_upwards [ae_mem_strip] with point hp
    obtain ⟨index,same⟩ := (eventuallySame point hp).exists
    rw [← same, Real.norm_of_nonneg (full_nonneg positive geometry _ _ hp)]
    exact bound index point hp
  simp only [full_integral (int _), full_integral limitInt]
  apply tendsto_integral_of_dominated_convergence major meas intMajor normBound
  filter_upwards [ae_mem_strip] with point hp
  exact tendsto_const_nhds.congr' ((eventuallySame point hp).mono fun _ eqn => eqn.symm)

end Cartan.FoldedTestClosureIntegration
