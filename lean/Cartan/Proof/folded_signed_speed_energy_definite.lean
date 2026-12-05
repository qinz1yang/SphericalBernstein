import Cartan.Spec.folded_signed_speed_energy_definite
import Cartan.Lib.FoldedBracketingDensity
import Cartan.Lib.FoldedBracketingRadial
import Cartan.Lib.CylinderMassTransport

noncomputable section

open Set Real MeasureTheory

namespace Cartan.Proof

open Folded SharpContinuation FoldedEnergyTesting FoldedBracketingCoefficients
open FoldedBracketingDensity FoldedChamberHessianFiber MovingWindowForms

private theorem speed_zero_at_density_zero {param : ℝ} {sectionMap : Field (Vec 4)}
    {speed : Field ℝ} (geometry : Bounds param sectionMap) {time label : ℝ}
    (inside : label ∈ chamber) (zero : density param sectionMap speed time label = 0) :
    speed time label = 0 := by
  let slice := measureSlice (sectionSlice sectionMap) param time label
  have lengthPos : 0 < slice.length := (geometry.regular.2 time label inside).2.1
  have massBound : slice.length ^ 2 ≤ 101 / 10 * massRatio slice :=
    (geometry.slice time label inside).2.2
  have massPos : 0 < massRatio slice := by linarith only [sq_pos_of_pos lengthPos, massBound]
  have weightPos := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) (cos_positive inside)) massPos
  by_contra nonzero
  exact (mul_pos weightPos (add_pos_of_pos_of_nonneg (sq_pos_iff.mpr nonzero)
    (slope_nonnegative (param := param) (sectionMap := sectionMap) (height := speed) time label))).ne' zero

private theorem speed_zero_on_slice {param : ℝ} {sectionMap : Field (Vec 4)} {speed : Field ℝ}
    (positive : 0 < param) (geometry : Bounds param sectionMap) (smooth : ChamberSmooth speed)
    (closed : ContinuousOn (Function.uncurry speed) (univ ×ˢ labels))
    (jet : ClosedJet param sectionMap speed) {time : ℝ}
    (zero : sliceIntegral param sectionMap speed time = 0) :
    EqOn (speed time) 0 (Icc (0 : ℝ) (π / 6)) := by
  have edge : (0 : ℝ) < π / 6 := by positivity
  have finite : IntegrableOn (density param sectionMap speed time) chamber :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le edge.le).mp
      (section_integrable positive geometry smooth jet time)
  have nonneg : 0 ≤ᵐ[volume.restrict chamber] density param sectionMap speed time :=
    (ae_restrict_mem measurableSet_Ioo).mono fun label inside => (density_bounds geometry jet time inside).1
  have densityZero := (integral_eq_zero_iff_of_nonneg_ae nonneg finite).mp zero
  have speedZero : speed time =ᵐ[volume.restrict chamber] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, densityZero] with label inside value
    exact speed_zero_at_density_zero geometry inside value
  refine Measure.eqOn_Icc_of_ae_eq volume edge.ne (g := (0 : ℝ → ℝ)) ?_ ?_ continuousOn_const
  · simpa only [chamber, restrict_Ioo_eq_restrict_Icc] using speedZero
  · apply closed.comp (Continuous.prodMk_right time).continuousOn
    intro label inside
    exact ⟨mem_univ _, neg_nonpos.mpr edge.le |>.trans inside.1, inside.2⟩

theorem folded_signed_speed_energy_definite : Cartan.Spec.folded_signed_speed_energy_definite := by
  intro moving dim dimension param tube cylinder
  obtain ⟨cutoff, cutoffPos, prepared⟩ := fine dimension tube cylinder
  obtain ⟨positive, small⟩ := parameters dimension
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready sectionMap speed smooth closed odd jet zero
  have geometry : Bounds param sectionMap := prepared rows force ready
  have finite := total_integrable positive geometry smooth jet (FoldedBracketingRadial.mass_integrable positive small)
  have nonneg (time : ℝ) : 0 ≤ radialMass param time * sliceIntegral param sectionMap speed time :=
    mul_nonneg (CylinderMassTransport.mass_pos positive.le time).le (slice_nonneg geometry jet time)
  change √(energySq param sectionMap speed) = 0 at zero
  rw [energy_eq, Real.sqrt_eq_zero (integral_nonneg nonneg)] at zero
  have totalZero := (integral_eq_zero_iff_of_nonneg (show 0 ≤ fun time =>
    radialMass param time * sliceIntegral param sectionMap speed time from nonneg) finite).mp zero
  have slices : ∀ᵐ time ∂(volume : Measure ℝ), EqOn (speed time) 0 (Icc (0 : ℝ) (π / 6)) := by
    filter_upwards [totalZero] with time value
    exact speed_zero_on_slice positive geometry smooth closed jet
      ((mul_eq_zero.mp value).resolve_left (CylinderMassTransport.mass_pos positive.le time).ne')
  have along {label : ℝ} (inside : label ∈ Icc (0 : ℝ) (π / 6)) (time : ℝ) : speed time label = 0 := by
    have labelIn : label ∈ labels := ⟨by linarith [inside.1, pi_pos], inside.2⟩
    have cont : Continuous (fun radial => speed radial label) :=
      closed.comp_continuous (Continuous.prodMk_left label) (fun _ => ⟨mem_univ _, labelIn⟩)
    have almost : (fun radial => speed radial label) =ᵐ[volume] 0 :=
      slices.mono fun radial vanish => vanish inside
    exact congrFun (Measure.eq_of_ae_eq almost cont continuous_const) time
  intro time label inside
  by_cases sign : 0 ≤ label
  · exact along ⟨sign, inside.2⟩ time
  · have reflected : -label ∈ Icc (0 : ℝ) (π / 6) := ⟨by linarith, by linarith [inside.1]⟩
    linarith only [along reflected time, odd time label inside]

end Cartan.Proof
