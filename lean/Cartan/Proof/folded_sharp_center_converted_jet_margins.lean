import Cartan.Spec.folded_sharp_center_converted_jet_margins
import Cartan.Lib.FoldedFittedCenterTubeMultiplier
import Cartan.Lib.FoldedRoundTracePullbackJet

noncomputable section

namespace Cartan.Proof

open Set Filter Function Topology Folded FoldedSharpCenterForceCoordinates
open FoldedFittedForceSampling FittedPrescribedSourceIdentity

theorem folded_sharp_center_converted_jet_margins : Cartan.Spec.folded_sharp_center_converted_jet_margins := by
  intro moving param positive force tube cylinder profile agrees fitted
  obtain ⟨scalar, gradient, _, _, valueMargin, slopeMargin, bounds⟩ := force.2
  refine ⟨2 * scalar, 16 * scalar + 8 * gradient, valueMargin, slopeMargin, ?_⟩
  intro logq label chamber offset small
  let coord : Coords 6 := ![logq, label, offset, 0, 0, 0]
  let beta := fun pos : Coords 6 => sourceBeta moving param (pos 0) (pos 1)
  let field := strippedTrace moving param
  let radial := Real.sin (beta coord) ^ 2
  let angular := Real.sin (3 * label) ^ 2
  let value := sourceValue moving param (beta coord) label
  let grad := traceGrad field radial angular
  let lifted := fun pos : Coords 6 => profile (pos 0) (pos 1)
  have inside : interior (beta coord) label := ⟨source_interior tube _ _, chamber⟩
  have square := FittedTraceSourceCoordinates.source_square inside
  have cert := bounds radial angular square
  have valueLe : |value| ≤ scalar := by
    simpa only [value, sourceValue, radial, angular, sine_product inside] using cert.1
  have gradLe : √(grad 0 ^ 2 + grad 1 ^ 2) ≤ gradient := by
    have normLe : ‖grad‖ ≤ gradient := cert.2
    simpa only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using normLe
  have wide : |offset| ≤ 1 / 2 ^ 15 := small.le.trans (by norm_num)
  have estimate := cylinder.conversion logq label offset chamber wide false value (grad 0) (grad 1)
  have germ : lifted =ᶠ[𝓝 coord] fun pos =>
      conversion moving param false pos * sourceValue moving param (beta pos) (pos 1) := by
    have nearby : ∀ᶠ pos : Coords 6 in 𝓝 coord, pos 1 ∈ Ioo (0 : ℝ) (Real.pi / 6) :=
      (continuous_apply 1).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds chamber)
    filter_upwards [nearby] with pos valid
    have interiorPos : interior (beta pos) (pos 1) := ⟨source_interior tube _ _, valid⟩
    change profile (pos 0) (pos 1) = _
    rw [agrees _ _ valid]
    change conversion moving param false pos * (√(Real.sin (beta pos) ^ 2 * Real.sin (3 * pos 1) ^ 2) * _) = _
    rw [sine_product interiorPos]
    rfl
  have selectDiff : DifferentiableAt ℝ (fun pos : Coords 6 => (pos 0, pos 1)) coord := by fun_prop
  have betaDiff : DifferentiableAt ℝ beta coord := by
    change DifferentiableAt ℝ (uncurry (sourceBeta moving param) ∘ (fun pos : Coords 6 => (pos 0, pos 1))) coord
    exact ((FittedPrescribedTubeMultiplier.source_regular tube (coord 0, coord 1)).differentiableAt (by decide)).comp coord selectDiff
  have jet := FoldedRoundTracePullbackJet.coordinate_product (field := field) betaDiff
    (FoldedFittedCenterTubeMultiplier.center_conversion_differentiableAt positive tube chamber) inside
    (FittedPrescribedSourceRegularity.stripped_regular positive tube square)
  have differential : coordinateDeriv lifted coord = forceJet moving param false coord value (grad 0) (grad 1) := by
    change coordinateDeriv (fun pos => conversion moving param false pos * sourceValue moving param (beta pos) (pos 1)) coord =
      forceJet moving param false coord value (grad 0) (grad 1) at jet
    rw [← jet]
    funext axis
    have tends : Tendsto (Function.update coord axis) (𝓝 (coord axis)) (𝓝 coord) := by
      simpa only [Function.update_eq_self] using (hasDerivAt_update coord axis (coord axis)).continuousAt.tendsto
    exact (germ.comp_tendsto tends).deriv_eq
  change |lifted coord| ≤ _ ∧ √(quadratic (tubeMetric (sectionSlice fitted) param coord)⁻¹ (coordinateDeriv lifted coord)) ≤ _
  constructor
  · rw [germ.self_of_nhds]
    exact estimate.1.trans (mul_le_mul_of_nonneg_left valueLe (by norm_num))
  · rw [differential, show sectionSlice fitted = angularSlice moving param from FoldedFittedCenterHessian.fitted_slice ..]
    have bound := Real.sqrt_le_sqrt estimate.2
    rw [Real.sqrt_sq (by positivity)] at bound
    exact bound.trans (add_le_add (mul_le_mul_of_nonneg_left valueLe (by norm_num))
      (mul_le_mul_of_nonneg_left gradLe (by norm_num)))

end Cartan.Proof
