import Cartan.Lib.FoldedPolarRatioDifferential

noncomputable section

open Set

namespace Cartan.FoldedBindingRatioEstimate

open Folded FoldedBindingCollar FoldedTubeVolumeJets FoldedAngularSpliceAssembly

private theorem right_collar {param width : ℝ} (positive : 0 < param) (widthPos : 0 < width) :
    ∃ right : ℝ, ∀ time ≥ right, radiusAt param time < width := by
  have squarePos := sq_pos_of_pos widthPos
  refine ⟨Real.log (param / width ^ 2) / 2, ?_⟩
  intro time later
  have grow : param / width ^ 2 ≤ Real.exp (2 * time) := by
    rw [← Real.exp_log (div_pos positive squarePos)]
    exact Real.exp_le_exp.mpr (by linarith)
  have enough := (div_le_iff₀ squarePos).mp grow
  apply (Real.sqrt_lt' widthPos).mpr
  apply (div_lt_iff₀ (add_pos positive (Real.exp_pos _))).mpr
  nlinarith [mul_pos positive squarePos]

private theorem gradient_shape (field : ℝ → ℝ → ℝ → ℝ) (coord : Coords 6) :
    let gradient := coordinateDeriv (chartLift field) coord
    gradient = ![gradient 0, gradient 1, gradient 2, 0, 0, 0] := by
  have inactive (index : Fin 6) (time : (0 : Fin 6) ≠ index) (label : (1 : Fin 6) ≠ index)
      (angle : (2 : Fin 6) ≠ index) : coordinateDeriv (chartLift field) coord index = 0 := by
    simp only [coordinateDeriv, chartLift, Function.update_of_ne time, Function.update_of_ne label,
      Function.update_of_ne angle, deriv_const]
  funext index
  fin_cases index <;> first | rfl | exact inactive _ (by decide) (by decide) (by decide)

theorem slope_on_right {param : ℝ} {sectionMap : Field (Vec 4)} (positive : 0 < param)
    (curvature : CurvatureExtension param sectionMap) (metric : MeridianMetricBound param sectionMap) :
    ∃ right bound : ℝ, 0 ≤ bound ∧ RatioSlopeOn param sectionMap (Ici right) bound := by
  obtain ⟨width, widthPos, cap, partials⟩ := FoldedPolarRatioDifferential.coordinate_bound positive curvature
  obtain ⟨metricWidth, metricWidthPos, coeff, coeffPos, metricEstimate⟩ := metric
  obtain ⟨right, small⟩ := right_collar positive (lt_min widthPos metricWidthPos)
  refine ⟨right, √(coeff * (3 * cap ^ 2)), Real.sqrt_nonneg _, ?_⟩
  intro time later label angle inLabel inAngle
  let coord : Coords 6 := ![time, label, angle, 0, 0, 0]
  let gradient := coordinateDeriv (chartLift (ratio param sectionMap)) coord
  have sizes := lt_min_iff.mp (small time later)
  have sqBound (index : Fin 6) : gradient index ^ 2 ≤ cap ^ 2 := by
    have bounds := abs_le.mp (partials coord inLabel inAngle.le sizes.1 index)
    exact sq_le_sq' bounds.1 bounds.2
  have estimate := metricEstimate time label angle inLabel inAngle.le sizes.2 (gradient 0) (gradient 1) (gradient 2)
  change √(quadratic (tubeMetric (sectionSlice sectionMap) param coord)⁻¹ gradient) ≤ _
  apply Real.sqrt_le_sqrt
  calc
    _ = quadratic (tubeMetric (sectionSlice sectionMap) param coord)⁻¹
          ![gradient 0, gradient 1, gradient 2, 0, 0, 0] :=
      congrArg _ (gradient_shape (ratio param sectionMap) coord)
    _ ≤ coeff * (gradient 0 ^ 2 + gradient 1 ^ 2 + gradient 2 ^ 2) := estimate
    _ ≤ coeff * (3 * cap ^ 2) := mul_le_mul_of_nonneg_left (by linarith [sqBound 0, sqBound 1, sqBound 2]) coeffPos.le

end Cartan.FoldedBindingRatioEstimate
