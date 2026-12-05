import Cartan.Spec.folded_binding_closed_gate_height_decay
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Proof.cartan_folded_binding_polar_meridian
import Cartan.Lib.BindingSolutionNormalSecants
import Cartan.Lib.BindingDecayMeridianSamples
import Cartan.Lib.BindingDecayPolarEstimates

noncomputable section

open Set Filter Metric Topology

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedBindingCollar
  BindingDecayPolarEstimates BindingSolutionNormalSecants

private theorem decay_of_flat {dim : ℕ} {sectionMap : Field (Vec 4)} {time map height force}
    (positive : 0 < parameter dim) (buffer : SectionBuffer sectionMap) (polar : PolarFrame (parameter dim) sectionMap)
    (solution : Solution dim sectionMap force time map height) (gate : ClosedJet (parameter dim) sectionMap height)
    {axis : Vec dim} (unitAxis : ‖axis‖ = 1)
    (flatness : ∀ tol > (0 : ℝ), ∀ᶠ other in 𝓝 (pole axis), other ∈ Round.inSpace (range map) →
      |scalar dim other| ≤ tol * dist other (pole axis))
    (rayUnits : ∀ logq label, label ∈ labels → ‖parallelSlice (sectionSlice sectionMap) logq label (height logq label)‖ = 1)
    (eps : ℝ) (epsPos : 0 < eps) : ∃ start : ℝ, ∀ logq label, start ≤ logq → label ∈ Icc 0 (Real.pi/6) →
      |height logq label| ≤ eps := by
  let tol := (2/Real.pi * eps)/4
  have tolPos : 0 < tol := by dsimp [tol]; positivity
  have flat := flatness tol tolPos
  obtain ⟨ballSize, ballPos, ballGood⟩ := Metric.mem_nhds_iff.mp flat
  obtain ⟨strip, stripPos, stripGood⟩ := frame_error polar tolPos
  obtain ⟨start, tail⟩ := radius_tail positive (lt_min (lt_min polar.positive stripPos) (half_pos ballPos))
  refine ⟨start, ?_⟩
  intro logq label beyond inside
  apply close_labels solution.continuousHeight _ label inside
  intro angle interiorAngle
  let radial := radiusAt (parameter dim) logq
  let ray := parallelSlice (sectionSlice sectionMap) logq angle (height logq angle)
  let sample := meridianPoint axis (BindingDecayMeridianSamples.pack radial ray)
  have radiusMem : radial ∈ Ioo 0 1 := FoldedMeridianSampling.radius_range positive logq
  obtain ⟨both, ballBound⟩ := lt_min_iff.mp (tail logq beyond)
  obtain ⟨atFrame, atStrip⟩ := lt_min_iff.mp both
  have signed : angle ∈ labels := ⟨by linarith [Real.pi_pos,interiorAngle.1],interiorAngle.2.le⟩
  have rayUnit : ‖ray‖ = 1 := rayUnits logq angle signed
  have member : sample ∈ Round.inSpace (range map) := BindingDecayMeridianSamples.sample_in_image solution buffer
    polar positive unitAxis interiorAngle atFrame rayUnit
  have chord : dist sample (pole axis) ≤ 2*radial := BindingDecayMeridianSamples.chord_le unitAxis radiusMem rayUnit
  have near : sample ∈ ball (pole axis) ballSize := Metric.mem_ball.mpr (chord.trans_lt (by linarith only [ballBound]))
  have estimate := (ballGood near member).trans (mul_le_mul_of_nonneg_left chord tolPos.le)
  have scalarEq : scalar dim sample = radial * ray 2 := by rw [scalar_blocks]; simp only [sample, meridianPoint, LinearIsometryEquiv.apply_symm_apply]; rfl
  rw [scalarEq, abs_mul, abs_of_pos radiusMem.1] at estimate
  have vertical : |ray 2| ≤ 2*tol := (mul_le_mul_iff_right₀ radiusMem.1).mp (by linarith only [estimate])
  have bounds := stripGood radial (by rwa [abs_of_pos radiusMem.1]) angle (Ioo_subset_Icc_self interiorAngle)
  obtain ⟨pointEq, normalEq, _⟩ := polar.samples logq angle interiorAngle atFrame
  have rayEq : ray = Real.cos (height logq angle) • polar.point (radial,angle) +
      Real.sin (height logq angle) • polar.normal (radial,angle) := by
    unfold ray parallelSlice; rw [pointEq, normalEq]
  have sine := sine_error (amp := height logq angle) bounds.1 bounds.2
  rw [← rayEq] at sine
  have small : |height logq angle| ≤ Real.pi/2 := by linarith [gate.1 logq angle signed, Real.pi_gt_three]
  have jordan := Real.mul_abs_le_abs_sin small
  apply (mul_le_mul_iff_right₀ (show 0 < 2/Real.pi by positivity)).mp
  dsimp only [tol] at vertical sine
  linarith only [vertical, sine, jordan]

theorem folded_binding_closed_gate_height_decay : Cartan.Spec.folded_binding_closed_gate_height_decay := by
  intro moving dim large tube
  let param := parameter dim
  have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  obtain ⟨cutoff, cutoffPos, fine⟩ := cartan_folded_smoothed_slice_buffer moving dim large tube
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have buffer := fine rows caps (fun band => (ready.1 band).2.2)
  obtain ⟨polar⟩ := cartan_folded_binding_polar_meridian moving param positive tube rows caps buffer
  intro time _ map height solution gate
  let axis : Vec dim := EuclideanSpace.single ⟨0,by omega⟩ 1
  have unitAxis : ‖axis‖ = 1 := by simp [axis]
  exact decay_of_flat positive buffer polar solution gate unitAxis (fun _ => solution_flat large solution unitAxis)
    (fun logq label signed => FoldedEndpointAngularFrame.parallel_unit tube (fun band => (caps band).1)
      buffer logq signed (height logq label))

end Cartan.Proof
