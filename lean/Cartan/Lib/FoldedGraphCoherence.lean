import Cartan.Lib.FoldedGraphPresentation
import Cartan.Lib.FoldedGraphSpectrum
import Cartan.Lib.FoldedGraphStabilizer
import Cartan.Lib.FoldedGraphTargets
import Cartan.Lib.FoldedGraphSection

noncomputable section

open Set Matrix
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedGraphCoherence

open Folded FoldedGraphDiagonal FoldedGraphPresentation FoldedGraphSection FoldedGraphTargets

private theorem sine_nonnegative {beta : ℝ} (member : beta ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ Real.sin beta := Real.sin_nonneg_of_nonneg_of_le_pi member.1 (by linarith [member.2, Real.pi_pos])

private theorem angle_mem {beta : ℝ} (member : beta ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    beta ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [member.1, Real.pi_pos], member.2⟩

private theorem same_matrix (data : MovingData) (rows : BandRows) (param beta label : ℝ)
    (first second : Rotation) (equal : conjugate first (circle label) = conjugate second (circle label)) :
    let sample := physical data rows param beta label
    conjugate first (plane (sample 0) (sample 1)) = conjugate second (plane (sample 0) (sample 1)) := by
  dsimp only
  by_cases atWall : Real.cos (3 * label) = 0
  · obtain ⟨scale, hx, hy⟩ := wall data rows param beta label atWall
    rw [hx, hy, plane_scale, rotate_scale, rotate_scale]
    exact congrArg (scale • ·) equal
  · exact FoldedGraphStabilizer.transport_plane first second (FoldedGraphSpectrum.simple_circle atWall) equal _ _

set_option maxHeartbeats 1500000 in
theorem consistent {dim : ℕ} (data : MovingData) (rows : BandRows) {param : ℝ} (positive : 0 < param)
    (point : Sphere (dim + 4)) (left right : Presentation dim) (hl : Presents left point) (hr : Presents right point) :
    act left.rotation 1 (meridianPoint left.axis (physical data rows param left.beta left.label)) =
      act right.rotation 1 (meridianPoint right.axis (physical data rows param right.beta right.label)) := by
  obtain ⟨beta, hb, label, hz, axis, hu, rotation⟩ := left
  obtain ⟨otherBeta, hob, otherLabel, hoz, otherAxis, hou, otherRotation⟩ := right
  obtain ⟨axisLeft, matLeft⟩ := hl
  obtain ⟨axisRight, matRight⟩ := hr
  have axes := axisLeft.symm.trans axisRight
  have matrices := matLeft.symm.trans matRight
  change Real.cos beta • axis = Real.cos otherBeta • otherAxis at axes
  change conjugate rotation (Real.sin beta • circle label) =
    conjugate otherRotation (Real.sin otherBeta • circle otherLabel) at matrices
  change act rotation 1 (meridianPoint axis (physical data rows param beta label)) =
    act otherRotation 1 (meridianPoint otherAxis (physical data rows param otherBeta otherLabel))
  have sineEq := congrArg norm matrices
  simp only [Polar.norm_polar_conjugate, norm_smul, circle_norm, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (sine_nonnegative hb), abs_of_nonneg (sine_nonnegative hob)] at sineEq
  have betaEq := Real.strictMonoOn_sin.injOn (angle_mem hb) (angle_mem hob) sineEq
  subst otherBeta
  by_cases atBinding : Real.sin beta = 0
  · have betaZero := Real.strictMonoOn_sin.injOn (angle_mem hb)
      (angle_mem (show (0 : ℝ) ∈ Icc (0 : ℝ) (Real.pi / 2) from ⟨le_rfl, by positivity⟩))
      (atBinding.trans Real.sin_zero.symm)
    subst beta
    simp only [Real.cos_zero, one_smul] at axes
    rw [binding data rows positive label, binding data rows positive otherLabel, axes]
    apply target_equal _ _ _ _ _ rfl
    change conjugate rotation (plane 0 0) = conjugate otherRotation (plane 0 0)
    have planeZero : plane 0 0 = 0 := by
      simpa only [zero_mul, zero_smul] using plane_scale 0 0 0
    apply Subtype.ext
    rw [planeZero]
    change rotation.val * (0 : Mat) * rotation.valᵀ = otherRotation.val * 0 * otherRotation.valᵀ
    simp
  · rw [rotate_scale, rotate_scale] at matrices
    have circleEq := smul_right_injective traceFree atBinding matrices
    have labelEq := FoldedGraphSpectrum.label_unique hz hoz rotation otherRotation circleEq
    subst otherLabel
    apply target_equal
    · by_cases collapsed : Real.cos beta = 0
      · rw [collapsed_axis data rows param beta label collapsed, zero_smul, zero_smul]
      · rw [smul_right_injective (Vec dim) collapsed axes]
    · exact same_matrix data rows param beta label rotation otherRotation circleEq

end Cartan.FoldedGraphCoherence
