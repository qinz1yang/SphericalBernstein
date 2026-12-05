import Mathlib

open Set Metric MeasureTheory Filter
open scoped NNReal

namespace Cartan.CompactLipschitzL2Interpolation

theorem pointwise_bound {Base : Type*} [MetricSpace Base] [MeasurableSpace Base] [BorelSpace Base]
    {carrier : Set Base} {measure : Measure Base} (compact : IsCompact carrier)
    (finiteMass : measure carrier < ⊤)
    (ballMass : ∀ center ∈ carrier, ∀ radius > 0, 0 < measure (carrier ∩ ball center radius))
    {radius : ℝ} (positive : 0 < radius) :
    ∃ weight : ℝ, 0 ≤ weight ∧ ∀ {bound : ℝ≥0} {field : Base → ℝ}, LipschitzWith bound field →
      ∀ point ∈ carrier, |field point| ≤ radius * bound +
        weight * Real.sqrt (∫ sample in carrier, (field sample) ^ 2 ∂measure) := by
  classical
  obtain ⟨centers, centersIn, cover⟩ := compact.elim_nhds_subcover
    (fun center => ball center (radius / 2)) (fun center _ => ball_mem_nhds center (half_pos positive))
  let piece (center : Base) := carrier ∩ ball center (radius / 2)
  let factor (center : Base) := Real.sqrt ((measure.real (piece center))⁻¹)
  refine ⟨centers.sum factor, Finset.sum_nonneg (fun center _ => Real.sqrt_nonneg _), ?_⟩
  intro bound field lip point inside
  obtain ⟨center, inCover, pointNear⟩ := mem_iUnion₂.mp (cover inside)
  have subset : piece center ⊆ carrier := inter_subset_left
  have posMass := ballMass center (centersIn center inCover) (radius / 2) (half_pos positive)
  have finMass := (measure_mono subset).trans_lt finiteMass
  have integrable : IntegrableOn (fun coord => (field coord) ^ 2) carrier measure :=
    (lip.continuous.pow 2).continuousOn.integrableOn_of_subset_isCompact compact
      compact.measurableSet Subset.rfl finiteMass.ne
  obtain ⟨sample, sampleIn, below⟩ := exists_le_setAverage posMass.ne' finMass.ne
    (integrable.mono_set subset)
  have integral_le : (∫ coord in piece center, (field coord) ^ 2 ∂measure) ≤
      ∫ coord in carrier, (field coord) ^ 2 ∂measure :=
    setIntegral_mono_set integrable (ae_of_all _ (fun coord => sq_nonneg (field coord)))
      (ae_of_all _ subset)
  have inv_nonneg' : 0 ≤ (measure.real (piece center))⁻¹ := inv_nonneg.mpr measureReal_nonneg
  have sampleBound : |field sample| ≤ factor center *
      Real.sqrt (∫ coord in carrier, (field coord) ^ 2 ∂measure) := by
    rw [setAverage_eq, smul_eq_mul] at below
    dsimp only [factor]
    rw [← Real.sqrt_mul inv_nonneg']
    exact Real.abs_le_sqrt (below.trans (mul_le_mul_of_nonneg_left integral_le inv_nonneg'))
  have close : dist point sample ≤ radius := by
    have first : dist point center < radius / 2 := pointNear
    have second : dist sample center < radius / 2 := sampleIn.2
    calc
      dist point sample ≤ dist point center + dist center sample := dist_triangle ..
      _ ≤ radius := by rw [dist_comm center sample]; linarith
  have scale_le : factor center ≤ centers.sum factor :=
    Finset.single_le_sum (fun other _ => Real.sqrt_nonneg ((measure.real (piece other))⁻¹)) inCover
  calc
    |field point| ≤ dist (field point) (field sample) + |field sample| := by
      simpa only [Real.dist_0_eq_abs] using dist_triangle (field point) (field sample) 0
    _ ≤ (bound : ℝ) * radius + centers.sum factor * _ :=
      add_le_add ((lip.dist_le_mul point sample).trans (mul_le_mul_of_nonneg_left close bound.coe_nonneg))
        (sampleBound.trans (mul_le_mul_of_nonneg_right scale_le (Real.sqrt_nonneg _)))
    _ = _ := by rw [mul_comm (bound : ℝ) radius]

end Cartan.CompactLipschitzL2Interpolation
