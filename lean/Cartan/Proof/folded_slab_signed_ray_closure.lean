import Cartan.Spec.folded_slab_signed_ray_closure
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Lib.CylinderAntipodalTrace
import Cartan.Lib.SlabRegularRayDifferential
import Cartan.Lib.SlabRaySeam

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded FoldedCoreSlab FoldedCenterPreparation AngularCylinder SharpContinuation
open FoldedSlabTraceCoordinates CoreSlabOrbitCoordinates CylinderAntipodalTrace SlabRegularRayDifferential

private theorem slab_trace_continuous {data : MovingData} {rows : BandRows} {param : ℝ}
    (tube : BufferedTube data param) (smooth : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) {height : Field ℝ} {graph : LevelGraph 6}
    (model : Presents param (roundSection data rows) height graph) {time label angle : ℝ}
    (radial : Real.exp time ∈ Ioo (1/4 : ℝ) 13) (valid : label ∈ labels) (small : |angle| < 1/2^22)
    (rot : FoldedBindingDisk.Rotation) :
    ContinuousAt (fun arg => |rayTrace param (roundSection data rows) graph time arg angle rot|) label := by
  let points := sectionSlice (roundSection data rows)
  let curve := fun arg => sample points param rot false time arg angle
  have fixed (field : Field (Vec 3)) (reg : ContDiffAt ℝ ∞ (Function.uncurry field) (time,label)) :
      ContinuousAt (field time) label :=
    reg.continuousAt.comp (f := fun arg : ℝ => (time,arg)) (continuousAt_const.prodMk continuousAt_id)
  have centerCont := fixed points (FoldedEndpointAngularFrame.log_slice tube smooth buffer time valid).1
  have normalCont := fixed (sliceNormal points) (FoldedEndpointAngularFrame.log_normal tube smooth buffer time valid).1
  have parCont : ContinuousAt (fun arg => parallelSlice points time arg angle) label :=
    (centerCont.const_smul (Real.cos angle)).add (normalCont.const_smul (Real.sin angle))
  have curveCont : ContinuousAt curve label := continuousAt_const.prodMk ((lift rot false).continuous.continuousAt.comp parCont)
  obtain ⟨member,unit,_,_⟩ := model.rays time radial label valid angle small rot
  change curve label ∈ graph.tube at member
  change ‖(curve label).2‖ = 1 at unit
  have gradPos : 0 < length (grad graph.distance (curve label)) :=
    zero_lt_one.trans_le ((graph.angular_unit _ member unit) ▸ angular_le_length _)
  have cont := trace_continuous_at (graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds member))
    gradPos.ne' (radialDrift param (timeAt param time))
  exact (cont.comp (f := curve) curveCont).abs

set_option maxHeartbeats 3200000 in
theorem folded_slab_signed_ray_closure : Cartan.Spec.folded_slab_signed_ray_closure := by
  intro moving dim dimension param tube _
  have positive : 0 < param := by
    have large : (1:ℝ) < (dim:ℝ) := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr large)
  obtain ⟨cutoff,cutoffPos,fine⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  refine ⟨cutoff,cutoffPos,?_⟩
  intro rows force ready sectionMap height graph model time radial offset bound size estimate label valid rot
  have smooth : ∀ band, ContDiff ℝ ∞ (rows band) := fun band => (ready.1 band).1
  have buffer := fine rows (fun band => ⟨smooth band,(ready.1 band).2.1⟩) (fun band => (ready.1 band).2.2)
  let points := sectionSlice sectionMap
  let samples := regularRays points param
  have detect : DeterminesDifferentials samples := detects positive tube smooth buffer
  obtain ⟨swap,reorder⟩ := SlabRaySeam.signed_ray_reorder moving rows param
  have reflected (xx zz aa : ℝ) (rr : FoldedBindingDisk.Rotation) :
      antipode (ray param sectionMap xx zz aa rr) = ray param sectionMap xx (-zz) (-aa) (rr*swap) := by
    simp only [sectionMap, antipode_apply]
    have clock (sectionField : Field (Vec 4)) (scale logq arg amplitude : ℝ) (rotation : FoldedBindingDisk.Rotation) :
        (ray scale sectionField logq arg amplitude rotation).1 = timeAt scale logq := rfl
    simp only [clock]
    exact (reorder xx zz aa rr).symm
  have facts (pos : Point 6) (inside : pos ∈ samples) : pos ∈ graph.tube ∧ ‖pos.2‖ = 1 ∧
      antipode pos ∈ graph.tube ∧ graph.distance (antipode pos) = -graph.distance pos := by
    obtain ⟨xx,hr,zz,hz,aa,ha,rr,rfl⟩ := inside
    have posLabel : zz ∈ labels := ⟨by linarith [Real.pi_pos,hz.1],hz.2.le⟩
    have negLabel : -zz ∈ labels := ⟨neg_le_neg hz.2.le,by linarith [hz.1,Real.pi_pos]⟩
    obtain ⟨pm,pu,pv,_⟩ := model.rays xx hr zz posLabel aa ha rr
    obtain ⟨nm,_,nv,_⟩ := model.rays xx hr (-zz) negLabel (-aa) (by simpa using ha) (rr*swap)
    let pos := ray param sectionMap xx zz aa rr
    change pos ∈ graph.tube ∧ ‖pos.2‖ = 1 ∧ antipode pos ∈ graph.tube ∧ graph.distance (antipode pos) = -graph.distance pos
    rw [show antipode pos = _ from reflected xx zz aa rr]
    exact ⟨pm,pu,nm,nv.trans (congrArg Neg.neg pv.symm)⟩
  have oddTrace {pos : Point 6} (inside : pos ∈ samples) :
      parallelTrace (radialDrift param) graph.distance (antipode pos) = -parallelTrace (radialDrift param) graph.distance pos :=
    odd_parallelTrace detect (fun _ mem => (facts _ mem).2.1)
      (fun _ mem => ⟨graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds (facts _ mem).1),
        graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds (facts _ mem).2.2.1)⟩)
      (fun _ mem => (facts _ mem).2.2.2) _ inside
  have band : Real.exp time ∈ Ioo (1/4 : ℝ) 13 :=
    ⟨lt_of_lt_of_le (by norm_num) radial.1, lt_of_le_of_lt radial.2 (by norm_num)⟩
  have small : |offset| < 1/2^22 := size.trans_lt (by norm_num)
  let wall := Real.pi/6
  have wallPos : 0 < wall := by dsimp [wall]; positivity
  let interior := Ioo (-wall) 0 ∪ Ioo 0 wall
  have limit : label ∈ closure interior := by
    rw [show closure interior = Icc (-wall) 0 ∪ Icc 0 wall by
      rw [show interior = Ioo (-wall) 0 ∪ Ioo 0 wall from rfl, closure_union,
        closure_Ioo (neg_lt_zero.mpr wallPos).ne, closure_Ioo wallPos.ne]]
    rcases le_total label 0 with neg | pos
    · exact Or.inl ⟨valid.1,neg⟩
    · exact Or.inr ⟨pos,valid.2⟩
  have cont := slab_trace_continuous tube smooth buffer model band valid small rot
  apply ContinuousWithinAt.closure_le limit cont.continuousWithinAt continuousWithinAt_const
  intro arg member
  rcases member with neg | pos
  · have opposite : -arg ∈ Ioo (0:ℝ) wall := ⟨neg_pos.mpr neg.2,by linarith [neg.1]⟩
    let rr := rot * swap⁻¹
    let foot := ray param sectionMap time (-arg) (-offset) rr
    have footIn : foot ∈ samples := ⟨time,band,-arg,opposite,-offset,by simpa using small,rr,rfl⟩
    have image : antipode foot = ray param sectionMap time arg offset rot := by
      simpa only [foot,rr,neg_neg,mul_assoc,inv_mul_cancel,mul_one] using reflected time (-arg) (-offset) rr
    change |parallelTrace (radialDrift param) graph.distance (ray param sectionMap time arg offset rot)| ≤ bound
    rw [← image,oddTrace footIn,abs_neg]
    exact estimate (-arg) opposite (-offset) (abs_neg _) rr
  · exact estimate arg pos offset rfl rot

end Cartan.Proof
