import Cartan.Lib.PhysicalChordGauge

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace
open Cartan.PhysicalChordGauge Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.ChordHeatAreaCalculus

variable {amb half : ℕ} {surface : Set (Vec amb)}

theorem area_eq_restrict (half : ℕ) (surface : Set (Vec amb)) :
    areaMeasure half surface = (μHE[2 * half] : Measure (Vec amb)).restrict surface := by
  let haus := (μH[(2 * half : ℕ)] : Measure (Vec (2 * half)))
  let vol := (volume : Measure (Vec (2 * half)))
  have product := Measure.addHaarScalarFactor_eq_mul vol haus vol
  rw [Measure.addHaarScalarFactor_self] at product
  rw [areaMeasure, Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul]
  congr 1
  change (Measure.addHaarScalarFactor haus vol)⁻¹ = Measure.addHaarScalarFactor vol haus
  exact inv_eq_of_mul_eq_one_left product.symm

theorem area_finite (charts : ClosedCharts half surface) : IsFiniteMeasure (areaMeasure half surface) := by
  rw [area_eq_restrict]
  constructor
  rw [Measure.restrict_apply_univ]
  exact (isEuclideanSubmanifold_hausdorff_finite_pos _ _ _ _ charts.2).1 _ Subset.rfl charts.1

theorem area_ae_mem (charts : ClosedCharts half surface) : ∀ᵐ point ∂areaMeasure half surface, point ∈ surface := by
  rw [area_eq_restrict]
  exact ae_restrict_mem charts.1.isClosed.measurableSet

theorem area_integrable (charts : ClosedCharts half surface) {weight : Vec amb → ℝ}
    (cont : ContinuousOn weight surface) : Integrable weight (areaMeasure half surface) := by
  let := area_finite charts
  have integ := cont.integrableOn_compact (μ := areaMeasure half surface) charts.1
  unfold IntegrableOn at integ
  rw [area_eq_restrict, Measure.restrict_restrict_of_subset Subset.rfl, ← area_eq_restrict] at integ
  exact integ

theorem area_mul_integrable (charts : ClosedCharts half surface) {weight test : Vec amb → ℝ}
    (cont : ContinuousOn weight surface) (integ : Integrable test (areaMeasure half surface)) :
    Integrable (fun point => weight point * test point) (areaMeasure half surface) := by
  obtain ⟨bound, bounded⟩ := charts.1.exists_bound_of_continuousOn cont
  exact integ.bdd_mul (area_integrable charts cont).aestronglyMeasurable ((area_ae_mem charts).mono bounded)

theorem tangent_rank (charts : ClosedCharts half surface) {point : Vec amb} (mem : point ∈ surface) :
    Module.finrank ℝ (tangentSpaceT surface point) = 2 * half := by
  obtain ⟨source, target, chart, ht, chartData⟩ := charts.2.2 point mem
  obtain ⟨base, hb, rfl⟩ := chartData.image_eq.symm ▸ (show point ∈ target ∩ surface from ⟨ht, mem⟩)
  rw [tangent_basics.1 _ _ _ _ _ _ _ (by decide) chartData _ hb,
    LinearMap.finrank_range_of_inj (chartData.injective_fderiv hb)]
  simp [Vec]

theorem mean_normal (charts : ClosedCharts half surface) {point : Vec amb} (mem : point ∈ surface)
    (direction : Vec amb) (tangent : direction ∈ tangentSpaceT surface point) :
    ⟪meanCurvatureT surface point, direction⟫_ℝ = 0 := by
  rw [meanCurvatureT, sum_inner]
  apply Finset.sum_eq_zero
  intro index _
  have frameMem : tangentFrameT surface point index ∈ tangentSpaceT surface point := Subtype.coe_prop _
  exact ((second_fundamental_form_coreT _ _ _ charts.2).1 point mem _ frameMem _ frameMem).2 _ tangent

theorem divergence_integral (charts : ClosedCharts half surface) {field : Vec amb → Vec amb}
    (smooth : ContDiff ℝ 1 field) :
    Integrable (fun point => tangentialDivergenceT surface field point +
      ⟪field point, meanCurvatureT surface point⟫_ℝ) (areaMeasure half surface) ∧
    (∫ point, tangentialDivergenceT surface field point + ⟪field point, meanCurvatureT surface point⟫_ℝ
      ∂areaMeasure half surface) = 0 := by
  have measurable := charts.1.isClosed.measurableSet
  obtain ⟨divInt, meanInt, cancel⟩ := submanifold_divergence_identity_compact _ _ surface univ field
    charts.2 smooth isClosed_univ (by simp) (by simpa using charts.1)
  simp only [tangentialDivergence_eq_tangentialDivergenceT, meanCurvature_eq_meanCurvatureT]
    at divInt meanInt cancel
  rw [area_eq_restrict]
  change IntegrableOn _ surface _ ∧ _
  rw [integrableOn_iff_comap_subtypeVal measurable, ← integral_subtype_comap measurable]
  constructor
  · exact divInt.add meanInt
  · rw [integral_add divInt meanInt, cancel, neg_add_cancel]

end Cartan.ChordHeatAreaCalculus
