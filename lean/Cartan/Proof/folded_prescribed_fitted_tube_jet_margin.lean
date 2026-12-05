import Cartan.Spec.folded_prescribed_fitted_tube_jet_margin
import Cartan.Lib.FittedPrescribedTubeMultiplier
import Cartan.Lib.FoldedRoundTracePullbackJet

noncomputable section

namespace Cartan.Proof

open Set Filter Function Topology Folded FoldedFittedForceSampling FittedPrescribedSourceIdentity

theorem folded_prescribed_fitted_tube_jet_margin : Cartan.Spec.folded_prescribed_fitted_tube_jet_margin := by
  intro moving dim large param force tube cylinder fitted
  obtain ⟨scalar, gradient, _, _, valueMargin, gradientMargin, bounds⟩ := force.2
  let loss : ℝ := min (1 / 2 ^ 30 - 2 * scalar) (1 / 128 - (16 * scalar + 8 * gradient)) / 2
  have pos : 0 < loss := div_pos (lt_min (sub_pos.mpr valueMargin) (sub_pos.mpr gradientMargin)) (by norm_num)
  have valueLimit : 2 * scalar ≤ 1 / 2 ^ 30 - loss - loss := by
    dsimp only [loss]
    linarith only [min_le_left (1 / 2 ^ 30 - 2 * scalar) (1 / 128 - (16 * scalar + 8 * gradient))]
  have gradLimit : 16 * scalar + 8 * gradient ≤ 1 / 128 - loss - loss := by
    dsimp only [loss]
    linarith only [min_le_right (1 / 2 ^ 30 - 2 * scalar) (1 / 128 - (16 * scalar + 8 * gradient))]
  refine ⟨loss,pos,?_⟩
  intro time label angle chamber small
  let coord : Coords 6 := ![time,label,angle,0,0,0]
  let beta := fun pos : Coords 6 => sourceBeta moving param (pos 0) (pos 1)
  let field := strippedTrace moving param
  let rad := Real.sin (beta coord) ^ 2
  let ang := Real.sin (3 * label) ^ 2
  let value := sourceValue moving param (beta coord) label
  let grad := traceGrad field rad ang
  let frozen := fun pos : Coords 6 => FoldedSlabPrescribedForce.frozenForce dim fitted (pos 0) (pos 1) (pos 2)
  have scale : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  have inside : interior (beta coord) label := ⟨source_interior tube _ _,chamber⟩
  have cert := bounds rad ang (FittedTraceSourceCoordinates.source_square inside)
  have hv : |value| ≤ scalar := by simpa only [value,sourceValue,rad,ang,sine_product inside] using cert.1
  have hg : √(grad 0 ^ 2 + grad 1 ^ 2) ≤ gradient := by
    have cert_right : ‖grad‖ ≤ gradient := cert.2
    simpa only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using cert_right
  have wide : |angle| ≤ 1 / 2 ^ 15 := small.le.trans (by norm_num)
  have estimate := cylinder.conversion time label angle chamber wide true value (grad 0) (grad 1)
  have identity : frozen =ᶠ[𝓝 coord] fun pos => conversion moving param true pos * sourceValue moving param (beta pos) (pos 1) := by
    have nearby : ∀ᶠ pos : Coords 6 in 𝓝 coord, pos 1 ∈ Ioo (0 : ℝ) (Real.pi / 6) :=
      (continuous_apply 1).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds chamber)
    filter_upwards [nearby] with pos hp using frozen_eq large tube pos hp
  have select : DifferentiableAt ℝ (fun pos : Coords 6 => (pos 0,pos 1)) coord := by fun_prop
  have betaDiff : DifferentiableAt ℝ beta coord := by
    change DifferentiableAt ℝ (uncurry (sourceBeta moving param) ∘ (fun pos : Coords 6 => (pos 0,pos 1))) coord
    exact ((FittedPrescribedTubeMultiplier.source_regular tube (coord 0,coord 1)).differentiableAt (by decide)).comp coord select
  have jet := FoldedRoundTracePullbackJet.coordinate_product (field := field) betaDiff
    (FittedPrescribedTubeMultiplier.conversion_regular scale tube chamber wide) inside
    (FittedPrescribedSourceRegularity.stripped_regular scale tube (FittedTraceSourceCoordinates.source_square inside))
  have cov : coordinateDeriv frozen coord = forceJet moving param true coord value (grad 0) (grad 1) := by
    change coordinateDeriv (fun pos => conversion moving param true pos * sourceValue moving param (beta pos) (pos 1)) coord =
      forceJet moving param true coord value (grad 0) (grad 1) at jet
    rw [← jet]
    funext index
    have tend : Tendsto (Function.update coord index) (𝓝 (coord index)) (𝓝 coord) := by
      simpa only [Function.update_eq_self] using (hasDerivAt_update coord index (coord index)).continuousAt.tendsto
    exact (identity.comp_tendsto tend).deriv_eq
  change |frozen coord| ≤ _ ∧ Real.sqrt (quadratic (tubeMetric (sectionSlice fitted) param coord)⁻¹ (coordinateDeriv frozen coord)) ≤ _
  constructor
  · rw [identity.self_of_nhds]
    exact estimate.1.trans ((mul_le_mul_of_nonneg_left hv (by norm_num)).trans valueLimit)
  · rw [cov, show sectionSlice fitted = angularSlice moving param from FoldedFittedCenterHessian.fitted_slice ..]
    have bound := Real.sqrt_le_sqrt estimate.2
    rw [Real.sqrt_sq (by positivity)] at bound
    exact bound.trans ((add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num))
      (mul_le_mul_of_nonneg_left hg (by norm_num))).trans gradLimit)

end Cartan.Proof
