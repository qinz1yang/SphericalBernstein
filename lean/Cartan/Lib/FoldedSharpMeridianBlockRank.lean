import Cartan.Lib.FoldedFrozenTubeGradient
import Cartan.Lib.FoldedTubeHeightMeridian

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Cartan.FoldedSharpMeridianBlockRank

open Folded FoldedCenterPreparation FoldedInvariantTubeJetMetric FoldedFrozenTubeSamples
open FoldedFrozenTubeLocalChart FoldedTubeHeightMeridian FoldedContactGram
open FoldedBarrierRawEuler (wall)
open SharpContinuation (parameter)

set_option maxHeartbeats 1000000
attribute [local irreducible] Folded.roundSection Folded.fittedRows

private theorem frame_columns {points : Field (Vec 3)} {time label height param : ℝ}
    (frame : Frame points param time label) (immersed : along points time label height ≠ 0) :
    ∀ first second : ℝ, first • along points time label height +
      second • deriv (parallelSlice points time label) height = 0 → first = 0 ∧ second = 0 := by
  have alongLine (field : Field (Vec 3)) (smooth : DifferentiableAt ℝ (Function.uncurry field) (time, label)) :
      DifferentiableAt ℝ (field time) label := smooth.comp (f := fun arg : ℝ => (time, arg)) label (by fun_prop)
  have alongEq : along points time label height = Real.cos height • derivAxis 1 points time label +
      Real.sin height • derivAxis 1 (sliceNormal points) time label :=
    ((((alongLine _ frame.positionDiff).hasDerivAt).const_smul (Real.cos height)).add
      (((alongLine _ frame.normalDiff).hasDerivAt).const_smul (Real.sin height))).deriv
  have rayEq : deriv (parallelSlice points time label) height = vertical points time label height :=
    (((Real.hasDerivAt_cos height).smul_const _).add ((Real.hasDerivAt_sin height).smul_const _)).deriv
  have perp : ⟪tangent points time label, vertical points time label height⟫_ℝ = 0 := by
    rw [real_inner_comm]
    simp only [vertical, inner_add_left, real_inner_smul_left, frame.pointTangent, frame.normalTangent, mul_zero, add_zero]
  rw [rayEq]
  apply independent_of_perp immersed
  · rw [alongEq, frame.angularPoint, frame.angularNormal]
    simp only [inner_add_left, real_inner_smul_left, perp, mul_zero, add_zero]
  · rw [vertical, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, frame.pointNormal,
      norm_smul, norm_smul, frame.pointUnit, frame.normalUnit]
    simp [Real.norm_eq_abs, sq_abs]

theorem independent {data : MovingData} {dim : ℕ} (tube : BufferedTube data (parameter dim))
    {pos : Triple} (inLabel : pos 1 ∈ Icc (0 : ℝ) wall) (small : |pos 2| ≤ 1 / 2 ^ 18)
    {ray : Joint → Vec 3} (smooth : ContDiffAt ℝ 1 ray (0, pos))
    (agree : (fun site => ray (0, site)) =ᶠ[𝓝 pos] rayAt (Section data dim 0)) :
    ∀ first second : ℝ, first • velocity ray (0, pos) 1 + second • velocity ray (0, pos) 2 = 0 →
      first = 0 ∧ second = 0 := by
  let points := sectionSlice (Section data dim 0)
  have pointEq : points = angularSlice data (parameter dim) := by
    rw [show points = sectionSlice (Section data dim 0) by rfl, FoldedFrozenTubeGradient.section_zero]
    exact FoldedFittedCenterHessian.fitted_slice ..
  have zeroBuffer : SectionBuffer (Section data dim 0) := FoldedFrozenTubeGradient.section_zero data dim ▸
    FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have valid := FoldedBarrierFittedRegularity.chamber_mem inLabel
  obtain ⟨lower, positive, stretch⟩ := FoldedInteriorAngularChart.stretch_at_time zeroBuffer
  have immersed : along points (pos 0) (pos 1) (pos 2) ≠ 0 :=
    norm_pos_iff.mp (positive.trans_le (stretch _ _ _ valid small).1)
  have frame : Frame points (parameter dim) (pos 0) (pos 1) := by
    rw [pointEq]
    apply FoldedContactRegularFrame.of_regular (parameter dim) (FoldedFittedCenterHessian.fitted_smooth tube (pos 0, pos 1))
      (Eventually.of_forall (FoldedHessianMeridianCharts.fitted_unit data tube))
    rw [← pointEq]
    exact FoldedInteriorAngularChart.tangent_nonzero zeroBuffer _ _ valid
  have alongEq : along points (pos 0) (pos 1) (pos 2) = velocity ray (0, pos) 1 := by
    simpa [Function.update, rayAt, points, along] using (velocity_deriv (smooth.differentiableAt (by decide)) agree 1).deriv
  have rayEq : deriv (parallelSlice points (pos 0) (pos 1)) (pos 2) = velocity ray (0, pos) 2 := by
    simpa [Function.update, rayAt, points] using (velocity_deriv (smooth.differentiableAt (by decide)) agree 2).deriv
  rw [← alongEq, ← rayEq]
  exact frame_columns frame immersed

end Cartan.FoldedSharpMeridianBlockRank
