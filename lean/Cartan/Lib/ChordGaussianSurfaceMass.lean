import Cartan.Lib.PhysicalChordGauge

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
open Cartan.PhysicalChordGauge Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.ChordGaussianSurfaceMass

theorem area_eq_restrict {amb : ℕ} (half : ℕ) (surface : Set (Vec amb)) :
    areaMeasure half surface = (μHE[2 * half] : Measure (Vec amb)).restrict surface := by
  let dim := 2 * half
  have hone := Measure.addHaarScalarFactor_eq_mul (volume : Measure (Vec dim)) μH[(dim : ℝ)] volume
  rw [Measure.addHaarScalarFactor_self] at hone
  have hfactor : (PatchHausdorffArea.normalization dim)⁻¹ =
      Measure.addHaarScalarFactor (volume : Measure (Vec dim)) μH[(dim : ℝ)] := by
    apply inv_eq_of_mul_eq_one_left
    exact hone.symm
  rw [areaMeasure, Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul, hfactor]

variable {amb half : ℕ} {surface : Set (Vec amb)}

theorem finite_area (charts : ClosedCharts half surface) : IsFiniteMeasure (areaMeasure half surface) := by
  rw [area_eq_restrict]
  exact ⟨by simpa using (isEuclideanSubmanifold_hausdorff_finite_pos (2 * half) amb 2 surface
    charts.2).1 surface Subset.rfl charts.1⟩

theorem ae_mem_surface (charts : ClosedCharts half surface) :
    ∀ᵐ point ∂areaMeasure half surface, point ∈ surface := by
  rw [area_eq_restrict]
  exact ae_restrict_mem charts.1.measurableSet

theorem integrable_surface (charts : ClosedCharts half surface) {density : Vec amb → ℝ}
    (hc : ContinuousOn density surface) : Integrable density (areaMeasure half surface) := by
  rw [area_eq_restrict]
  exact hc.integrableOn_of_subset_isCompact charts.1 charts.1.measurableSet Subset.rfl
    ((isEuclideanSubmanifold_hausdorff_finite_pos (2 * half) amb 2 surface charts.2).1
      surface Subset.rfl charts.1).ne

def kernel (half : ℕ) (anchor point : Vec amb) (scale : ℝ) : ℝ :=
  peak half scale * Real.exp (-(‖point - anchor‖ ^ 2) / (4 * scale))

theorem continuous_kernel (half : ℕ) (anchor : Vec amb) (scale : ℝ) :
    Continuous (fun point => kernel half anchor point scale) := by unfold kernel; fun_prop

theorem kernel_le_peak (half : ℕ) (anchor point : Vec amb) {scale : ℝ} (hs : 0 < scale) :
    kernel half anchor point scale ≤ peak half scale := by
  have hp : 0 ≤ peak half scale := by unfold peak; positivity
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) hp).trans_eq (mul_one _)

theorem positive_scale_bounds (charts : ClosedCharts half surface) {energy : Vec amb → ℝ}
    (hc : ContinuousOn energy surface) (hn : ∀ point ∈ surface, 0 ≤ energy point)
    (anchor : Vec amb) (trace : ℝ) {scale : ℝ} (hs : 0 < scale) :
    moment half surface (fun point => energy point + trace ^ 2) anchor scale ≤
      peak half scale * (∫ point, energy point ∂areaMeasure half surface) +
      trace ^ 2 * moment half surface (fun _ => 1) anchor scale ∧
    moment half surface (fun _ => 1) anchor scale ≤
      peak half scale * (areaMeasure half surface).real univ := by
  let μ := areaMeasure half surface
  let K := fun point => kernel half anchor point scale
  have ck : Continuous K := continuous_kernel half anchor scale
  have hk (point) : K point ≤ peak half scale := kernel_le_peak _ _ _ hs
  let : IsFiniteMeasure μ := finite_area charts
  have hunit : moment half surface (fun _ => 1) anchor scale = ∫ point, K point ∂μ := by
    simp [moment, K, kernel, μ]
  rw [hunit]
  constructor
  · change (∫ point, (energy point + trace ^ 2) * K point ∂μ) ≤ _
    simp_rw [add_mul]
    have henergyK : Integrable (fun point => energy point * K point) μ :=
      integrable_surface charts (hc.mul ck.continuousOn)
    have htraceK : Integrable (fun point => trace ^ 2 * K point) μ :=
      integrable_surface charts (continuousOn_const.mul ck.continuousOn)
    rw [integral_add henergyK htraceK, integral_const_mul]
    apply add_le_add_left
    rw [← integral_const_mul]
    apply integral_mono_ae (integrable_surface charts (hc.mul ck.continuousOn))
      (integrable_surface charts (continuousOn_const.mul hc))
    filter_upwards [ae_mem_surface charts] with point hp
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hk point) (hn point hp)
  · calc
      (∫ point, K point ∂μ) ≤ ∫ _, peak half scale ∂μ :=
        integral_mono (integrable_surface charts ck.continuousOn) (integrable_const _) hk
      _ = _ := by simp [μ, mul_comm]

end Cartan.ChordGaussianSurfaceMass
