import Cartan.Spec.physical_bochner_variational_trace
import Cartan.Lib.BoundedRayMeanCurvature
import Cartan.Lib.LocalHausdorffTraceComparison
import Cartan.Lib.PhysicalRayAreaDomination

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace ContDiff
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.Proof

open PhysicalDistanceHomotopy PhysicalChordGauge PhysicalDistanceBochnerForms PhysicalSlabGaugeSamples
open PhysicalTubeRayVariation PhysicalRayAreaDomination ChordHeatAreaCalculus PhysicalSchauderVariation

theorem physical_bochner_variational_trace : Cartan.Spec.physical_bochner_variational_trace := by
  intro dim center normal small tube time height solves gated facts distance coord leaf
  have dims : 2 * halfDim dim = dim + 4 := by rcases small with rfl | rfl <;> decide
  have short (base) (mem : base ∈ baseSet dim center) : |height base| ≤ 1 / 320000 := by linarith [gated.1 base mem]
  have inside (base) (mem : base ∈ baseSet dim center) : |height base| < 1 / 4096 := by linarith [short base mem]
  let baseSurface := baseSet dim center
  let graph := graphSet dim center normal height
  let move := forward distance height
  let foot := footMap distance
  let centerMass := areaMeasure (halfDim dim) baseSurface
  let graphMass := areaMeasure (halfDim dim) graph
  let other := centerMass.map move
  let centerMean := fun site => ⟪meanCurvatureT baseSurface site, gradient distance site⟫_ℝ
  let left := fun point => ⟪meanCurvatureT graph point, gradient distance point⟫_ℝ
  let right := fun point => (1 - (time : ℝ)) * centerMean (foot point)
  have charts : ClosedCharts (halfDim dim) graph := facts.charts
  have baseCharts : ClosedCharts (halfDim dim) baseSurface := by
    simpa only [zero_graph tube] using zero_charts dims tube
  let : IsFiniteMeasure centerMass := area_finite baseCharts
  let : IsFiniteMeasure other := Measure.isFiniteMeasure_map _ _
  have moveReg : ContDiff ℝ 2 move := forward_regular coord solves.1.regular
  have footReg : ContDiff ℝ 2 foot := foot_regular coord.1
  have imageEq : move '' baseSurface = graph := forward_image tube coord
  have onGraph (base) (mem : base ∈ baseSurface) : move base ∈ graph := imageEq ▸ mem_image_of_mem move mem
  have footMove (base) (mem : base ∈ baseSurface) : foot (move base) = base := by
    rw [show move base = _ from forward_plot coord mem]
    exact foot_plot coord mem (inside base mem)
  have moveFoot (point) (mem : point ∈ graph) : move (foot point) = point := by
    obtain ⟨base, hb, rfl⟩ := imageEq.symm ▸ mem
    rw [footMove base hb]
  have supported : ∀ᵐ point ∂other, point ∈ graph := (ae_map_iff moveReg.continuous.measurable.aemeasurable
    charts.1.measurableSet).mpr ((area_ae_mem baseCharts).mono onGraph)
  have leftReg : ContinuousOn left graph := ((second_fundamental_form_coreT _ _ _ charts.2).2.1).inner
    (gradient_regular coord.1).continuous.continuousOn
  have centerReg : ContinuousOn centerMean baseSurface := ((second_fundamental_form_coreT _ _ _ baseCharts.2).2.1).inner
    (gradient_regular coord.1).continuous.continuousOn
  have rightReg : ContinuousOn right graph := continuousOn_const.mul
    (centerReg.comp footReg.continuous.continuousOn (foot_maps tube coord inside))
  have tests (probe : Height dim) (smooth : ContDiff ℝ 2 probe) :
      (∫ point, probe point * left point ∂graphMass) = ∫ point, probe point * right point ∂other := by
    let test := probe ∘ move
    have regular : ContDiff ℝ 2 test := smooth.comp moveReg
    have equation := PhysicalGraphVariationProjection.full_equation small tube solves gated facts regular
    have graphPair : fullFirstArea dim center normal height test = -∫ point, probe point * left point ∂graphMass := by
      rw [first_area_pairing dims tube charts coord inside regular]
      congr 1
      apply integral_congr_ae
      filter_upwards [area_ae_mem charts] with point mem
      change probe (move (foot point)) * left point = _
      rw [moveFoot point mem]
    have centerPair : fullFirstArea dim center normal 0 test = -∫ site, probe (move site) * centerMean site ∂centerMass := by
      rw [first_area_pairing dims tube (zero_charts dims tube) coord (by intro base _; norm_num) regular, zero_graph tube]
      congr 1
      apply integral_congr_ae
      filter_upwards [area_ae_mem baseCharts] with site mem
      have hzero := foot_plot (height := (0 : Height dim)) coord mem (by norm_num)
      simp only [plot, Round.normalPoint, Pi.zero_apply, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at hzero
      change probe (move (footMap distance site)) * centerMean site = _
      rw [hzero]
    rw [graphPair, centerPair, mul_neg, neg_inj] at equation
    rw [equation, ← integral_const_mul]
    have measurable : AEStronglyMeasurable (fun point => probe point * right point) other := by
      have law := (smooth.continuous.continuousOn.mul rightReg).aestronglyMeasurable (μ := other) charts.1.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem supported] at law
    rw [show other = centerMass.map move from rfl, integral_map moveReg.continuous.measurable.aemeasurable measurable]
    apply integral_congr_ae
    filter_upwards [area_ae_mem baseCharts] with site mem
    dsimp only [right]
    rw [footMove site mem]
    ring
  apply BoundedRayMeanCurvature.graph_bounds_of_ray_factor small tube gated facts (fun base mem => (leaf base mem).1)
  intro base mem
  obtain ⟨radius, positive, domination⟩ := local_area small tube coord leaf solves.1.regular short mem
  let point := plot normal height base
  have pair := LocalHausdorffTraceComparison.factor_of_tests charts supported leftReg rightReg tests
    (plot_mem tube mem) positive domination
  obtain ⟨coef, bounds, equal⟩ := pair
  have ray := (coord.2 base mem (height base) (inside base mem)).2
  change ⟪meanCurvatureT graph point, gradient distance point⟫_ℝ = coef * ((1 - (time : ℝ)) * centerMean (foot point)) at equal
  have baseEq : foot point = base := foot_plot coord mem (inside base mem)
  rw [baseEq, ray] at equal
  have centerEq : centerMean base = centerTrace dim center normal base := by
    change ⟪meanCurvatureT baseSurface base, gradient distance base⟫_ℝ = _
    rw [grad_zero coord mem]
    rfl
  rw [centerEq, ← mul_assoc] at equal
  refine ⟨coef * (1 - (time : ℝ)), ⟨mul_nonneg bounds.1 (sub_nonneg.mpr time.property.2), ?_⟩, equal⟩
  exact (mul_le_of_le_one_right bounds.1 (by linarith [time.property.1])).trans (by exact_mod_cast bounds.2)

end Cartan.Proof
