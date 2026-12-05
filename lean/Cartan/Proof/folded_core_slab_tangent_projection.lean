import Cartan.Spec.folded_core_slab_tangent_projection
import Cartan.Lib.CoreSlabRegularProjection
import Cartan.Lib.FoldedHessianPreparedCoefficients
import Cartan.Lib.FoldedEndpointAngularFrame
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedCoreSlab AngularCylinder
open CoreSlabOrbitCoordinates CoreSlabRayGradient CoreSlabSampleDifferentials FoldedChamberHessianFiber

private theorem label_continuous (field : Field (Vec 3)) (time label : ℝ)
    (reg : ContDiffAt ℝ ∞ (Function.uncurry field) (time,label)) : ContinuousAt (field time) label :=
  reg.continuousAt.comp (f := fun arg : ℝ => (time,arg)) (continuousAt_const.prodMk continuousAt_id)

set_option maxHeartbeats 1200000 in
private theorem closed_chamber_residual {data : MovingData} {rows : BandRows} {param time angle : ℝ}
    {height : Field ℝ} {graph : LevelGraph 6} {reverse : Bool} (rot : FoldedBindingMatrix.Rotation)
    (positive : 0 < param) (radial : Real.exp time ∈ Ioo (1/4 : ℝ) 13) (size : |angle| ≤ 1/2^23)
    (tube : BufferedTube data param) (rowSmooth : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows))
    (samples : Samples (sectionSlice (roundSection data rows)) param height graph reverse)
    (regular : Regular (sectionSlice (roundSection data rows)))
    (budgets : ∀ time label, label ∈ Ioo (0:ℝ) (Real.pi/6) →
      (dataAt (sectionSlice (roundSection data rows)) param time label).WithinBudget)
    (smooth : ChamberSmooth height) (jet : ClosedJet param (roundSection data rows) height) :
    ∀ label ∈ Icc (0:ℝ) (Real.pi/6),
      length (residual graph (sample (sectionSlice (roundSection data rows)) param rot reverse time label angle)) ≤ 1/16 := by
  let points := sectionSlice (roundSection data rows)
  let curve := fun label => sample points param rot reverse time label angle
  let field := fun label => length (residual graph (curve label))
  let chamber := Ioo (0:ℝ) (Real.pi/6)
  have closureEq : closure chamber = Icc (0:ℝ) (Real.pi/6) := closure_Ioo (by positivity : 0 < Real.pi/6).ne
  have principal : MapsTo field chamber (Iic (1/16)) := fun label valid =>
    CoreSlabRegularProjection.regular_bound samples positive radial valid size rot regular (budgets time label valid) smooth jet
  have continuous : ContinuousOn field (closure chamber) := by
    rw [closureEq]
    intro label valid
    have full : label ∈ labels := ⟨by linarith [valid.1,Real.pi_pos], valid.2⟩
    have ptCont := label_continuous points time label (FoldedEndpointAngularFrame.log_slice tube rowSmooth buffer time full).1
    have norCont := label_continuous (sliceNormal points) time label (FoldedEndpointAngularFrame.log_normal tube rowSmooth buffer time full).1
    have parCont : ContinuousAt (fun arg => parallelSlice points time arg angle) label :=
      (ptCont.const_smul (Real.cos angle)).add (norCont.const_smul (Real.sin angle))
    have curveCont : ContinuousAt curve label := continuousAt_const.prodMk ((lift rot reverse).continuous.continuousAt.comp parCont)
    have member : curve label ∈ graph.tube := (samples time radial label valid angle (size.trans_lt (by norm_num)) rot).1
    exact ((continuous_length_at (graph := graph) (point := curve label) member).comp (f := curve) curveCont).continuousWithinAt
  have closed := principal.closure_of_continuousOn continuous
  rw [closureEq,isClosed_Iic.closure_eq] at closed
  intro label valid
  exact closed valid

theorem folded_core_slab_tangent_projection : Cartan.Spec.folded_core_slab_tangent_projection := by
  intro moving dim dimension param tube cylinder
  have positive : 0 < param := by
    have large : (1:ℝ) < (dim:ℝ) := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr large)
  have fineBuffer : FineCenters moving dim (fun rows _ => SectionBuffer (roundSection moving rows)) := by
    obtain ⟨cut,small,fine⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
    refine ⟨cut,small,?_⟩
    intro rows force ready
    exact fine rows (fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩) (fun band => (ready.1 band).2.2)
  have coefficients := FoldedHessianPreparedCoefficients.prepared_coefficients moving dim dimension tube cylinder 1 (by norm_num)
  obtain ⟨cut,small,both⟩ := fineBuffer.and coefficients
  refine ⟨cut,small,?_⟩
  intro rows force ready sectionMap height smooth odd jet graph model point member
  obtain ⟨buffer,_,regular,_,budgets⟩ := both rows force ready
  obtain ⟨time,radial,label,valid,rot,sampleEq⟩ := model.covers point member
  have band : Real.exp time ∈ Ioo (1/4 : ℝ) 13 := ⟨lt_of_lt_of_le (by norm_num) radial.1,
    lt_of_le_of_lt radial.2 (by norm_num)⟩
  have size := jet.1 time label valid
  apply projection_of_close member.1 (by norm_num : (1/16:ℝ) < 1)
  rw [sampleEq]
  have closed (reverse : Bool) (angle : ℝ) (bound : |angle| ≤ 1/2^23) :=
    closed_chamber_residual (reverse := reverse) rot positive band bound tube (fun band => (ready.1 band).1)
      buffer (samples_of_presents model odd reverse) regular budgets smooth jet
  by_cases pos : 0 ≤ label
  · have estimate := closed false _ size label ⟨pos,valid.2⟩
    simpa only [sample_eq,sign,Bool.false_eq_true,ite_false,one_mul] using estimate
  · have inside : -label ∈ Icc (0:ℝ) (Real.pi/6) := ⟨by linarith,by linarith [valid.1]⟩
    have estimate := closed true _ (show |-(height time label)| ≤ 1/2^23 by rwa [abs_neg]) (-label) inside
    simpa only [sample_eq,sign,ite_true,neg_one_mul,neg_neg] using estimate

end Cartan.Proof
