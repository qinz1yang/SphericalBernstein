import Cartan.Lib.PhysicalGraphVariationProjection
import Cartan.Lib.PhysicalCenterCurveTangentCharts
import Cartan.Lib.PhysicalSlabGaugeSamples
import Cartan.Lib.ChordHeatAreaCalculus
import Cartan.Lib.RoundStationaryOfMinimal

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff InnerProductSpace
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold
open Cartan.EuclidVar.Analysis.GeometricMeasure.FirstVariation

namespace Cartan.PhysicalTubeRayVariation

open RoundVar PhysicalChordGauge PhysicalSlabGaugeSamples PhysicalDistanceHomotopy
open PhysicalDistanceBochnerForms PhysicalSchauderVariation

variable {dim amb : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {height test distance : Height dim}

def footMap (field : Vec amb → ℝ) (point : Vec amb) : Vec amb :=
  Real.cos (field point) • point - Real.sin (field point) • gradient field point

theorem gradient_regular {field : Vec amb → ℝ} (regular : ContDiff ℝ 3 field) : ContDiff ℝ 2 (gradient field) :=
  (InnerProductSpace.toDual ℝ (Vec amb)).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (regular.fderiv_right (m := 2) (by decide))

theorem foot_regular {field : Vec amb → ℝ} (regular : ContDiff ℝ 3 field) : ContDiff ℝ 2 (footMap field) := by
  have low := regular.of_le (show (2 : ℕ∞ω) ≤ 3 by decide)
  exact (low.cos.smul contDiff_id).sub (low.sin.smul (gradient_regular regular))

theorem foot_ray {base vec : Vec amb} (angle : ℝ) :
    Real.cos angle • Round.normalPoint base vec angle - Real.sin angle • Round.normalDirection base vec angle = base := by
  simp only [Round.normalPoint, Round.normalDirection, smul_add, smul_smul]
  rw [add_sub_add_comm, ← sub_smul, ← sub_smul,
    show Real.cos angle * Real.cos angle - Real.sin angle * -Real.sin angle = 1 by
      nlinarith [Real.sin_sq_add_cos_sq angle], mul_comm (Real.cos angle) (Real.sin angle)]
  simp

theorem displace_add (base vec : Vec amb) (angle change : ℝ) :
    Round.normalPoint (Round.normalPoint base vec angle) (Round.normalDirection base vec angle) change =
      Round.normalPoint base vec (angle + change) := by
  simp only [Round.normalPoint, Round.normalDirection, smul_add, smul_smul, Real.cos_add, Real.sin_add]
  exact by module

theorem foot_plot (coord : TubeCoordinate dim center normal distance) {base : Vec (dim + 6)}
    (member : base ∈ baseSet dim center) (short : |height base| < 1 / 4096) :
    footMap distance (plot normal height base) = base := by
  obtain ⟨value, ray⟩ := coord.2 base member (height base) short
  unfold footMap
  rw [value, ray, foot_ray]

theorem zero_graph (tube : PhysicalSignedTube.SignedTube dim center normal) :
    graphSet dim center normal 0 = baseSet dim center := by
  rw [graphSet, PhysicalShortGraphSymmetry.graph_vectors tube]
  simp [Round.normalPoint]

theorem zero_charts (dims : 2 * halfDim dim = dim + 4) (tube : PhysicalSignedTube.SignedTube dim center normal) :
    ClosedCharts (halfDim dim) (graphSet dim center normal 0) := by
  rw [zero_graph tube]
  refine ⟨SchauderShortGraphMass.center_compact tube, ?_⟩
  rw [dims]
  exact isEuclideanSubmanifold_mono (PhysicalCenterCurveTangentCharts.center_submanifold tube) (by decide) (by decide)

theorem first_area_pairing (dims : 2 * halfDim dim = dim + 4) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (charts : ClosedCharts (halfDim dim) (graphSet dim center normal height))
    (coord : TubeCoordinate dim center normal distance) (short : ∀ base ∈ baseSet dim center, |height base| < 1 / 4096)
    (regular : ContDiff ℝ 2 test) :
    fullFirstArea dim center normal height test = -∫ point,
      test (footMap distance point) * ⟪meanCurvatureT (graphSet dim center normal height) point, gradient distance point⟫_ℝ
        ∂areaMeasure (halfDim dim) (graphSet dim center normal height) := by
  let graph := graphSet dim center normal height
  let speed := fun point => shellCut (dim + 6) point * test (footMap distance point)
  let ray := gradient distance
  let support := tsupport (shellCut (dim + 6))
  have compact : IsCompact support := shellCut_hasCompactSupport _
  have speedReg : ContDiff ℝ 2 speed := ((shellCut_contDiff _).of_le (by simp)).mul (regular.comp (foot_regular coord.1))
  have rayReg : ContDiff ℝ 2 ray := gradient_regular coord.1
  have unit (point) (hp : point ∈ graph) : ‖point‖ = 1 := by
    obtain ⟨target, _, rfl⟩ := hp
    exact norm_eq_of_mem_sphere target
  have covered : graph ⊆ support := by
    intro point hp
    apply subset_tsupport
    rw [Function.mem_support, shellCut_one (unit point hp)]
    exact one_ne_zero
  have agrees (point) (hp : point ∈ graph) : speed point = test (footMap distance point) := by
    simp [speed, shellCut_one (unit point hp)]
  obtain ⟨scale, positive, admissible⟩ := admissible_of_perturbation (k := 2) (by decide)
    (normalPerturbation_contDiff speedReg rayReg) (normalPerturbation_zero speed ray) compact
    (fun step point outside => normalPerturbation_of_eq_zero ray step (by simp [speed, image_eq_zero_of_notMem_tsupport outside]))
  let motion := fun step point => point + normalPerturbation speed ray (scale * step) point
  have image (step : ℝ) : motion step '' graph = graphSet dim center normal (height + (scale * step) • test) := by
    change motion step '' graphSet dim center normal height = _
    simp only [graphSet, PhysicalShortGraphSymmetry.graph_vectors tube, image_image]
    apply image_congr
    intro base member
    let point := plot normal height base
    have onGraph : point ∈ graph := plot_mem tube member
    have rayEq := (coord.2 base member (height base) (short base member)).2
    change point + (Round.normalPoint point (ray point) (scale * step * speed point) - point) = _
    rw [add_sub_cancel, agrees point onGraph, foot_plot coord member (short base member)]
    change Round.normalPoint _ (gradient distance _) _ = _
    rw [rayEq, displace_add]
    rfl
  have manifold : IsEuclideanSubmanifold (E := Vec (dim+4)) 2 graph := dims ▸ charts.2
  have finiteArea := (isEuclideanSubmanifold_hausdorff_finite_pos _ _ _ _ manifold).1
  have first := first_variation_deformedArea (dim+4) 2 graph univ support motion
    (isEuclideanSubmanifold_mono manifold le_rfl (by decide))
    (fun region compactRegion _ => finiteArea _ inter_subset_right (compactRegion.inter_right charts.1.isClosed))
    ((admissible 2 le_rfl).1)
  let rate (step : ℝ) := (area (Round.graph (PhysicalSignedTube.surface dim center) normal (height + step • test))).toReal /
    (PatchHausdorffArea.normalization (dim + 4) : ℝ)
  have areaEq (step : ℝ) : (deformedArea (dim+4) graph support motion step).toReal = rate (scale * step) := by
    unfold deformedArea rate
    rw [inter_eq_left.mpr covered, image, ← PhysicalGraphVariationProjection.graph_mass dims tube,
      ChordHeatAreaCalculus.area_eq_restrict, Measure.real, Measure.restrict_apply_univ, dims]
  rw [show (fun step => (deformedArea (dim+4) graph support motion step).toReal) =
    (fun step => rate (scale * step)) from funext areaEq] at first
  have velocity : initialVelocity motion = fun point => (scale * speed point) • ray point := initialVelocity_normal _ _ _
  let field := fun point => (scale * speed point) • ray point
  have fieldReg : ContDiff ℝ 1 field := ((contDiff_const.mul speedReg).smul rayReg).of_le (by decide)
  have cancel := (submanifold_divergence_identity_compact (dim+4) (dim+6) graph univ field manifold fieldReg
    isClosed_univ (by simp) (by simpa using charts.1)).2.2
  have rateEq := first.deriv
  rw [deriv_comp_mul_left, mul_zero, smul_eq_mul, velocity, cancel] at rateEq
  simp only [meanCurvature_eq_meanCurvatureT] at rateEq
  rw [integral_subtype_comap charts.1.isClosed.measurableSet
    (fun point => ⟪field point, meanCurvatureT graph point⟫_ℝ)] at rateEq
  rw [ChordHeatAreaCalculus.area_eq_restrict, dims]
  change deriv rate 0 = -∫ point in graph, test (footMap distance point) * ⟪meanCurvatureT graph point, ray point⟫_ℝ ∂μHE[dim+4]
  apply mul_left_cancel₀ positive.ne' (a := scale)
  rw [rateEq, mul_neg, ← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun charts.1.isClosed.measurableSet
  intro point hp
  simp [field, real_inner_smul_left, agrees point hp, mul_assoc, real_inner_comm (ray point) (meanCurvatureT graph point)]

end Cartan.PhysicalTubeRayVariation
