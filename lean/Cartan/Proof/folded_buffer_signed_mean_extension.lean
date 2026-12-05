import Cartan.Spec.folded_buffer_signed_mean_extension
import Cartan.Lib.CylinderSignedMeanTransport
import Cartan.Lib.FoldedBufferedMeanRayMotions
import Cartan.Lib.FoldedEndpointAngularFrame

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

set_option maxHeartbeats 1200000

open AngularCylinder FoldedCoreSlab FoldedBufferedMeanRayMotions FoldedCenterPreparation
open CylinderCarrierDifferentialMotion CylinderSignedMeanTransport
open FoldedBindingDisk (Rotation)

private abbrev sampleMean (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (graph : LevelGraph 6)
    (rotation : Rotation) (time label : ℝ) :=
  |weightedMean (radialDrift param) graph.defining (ray param sectionMap time label (height time label) rotation)|

private theorem sample_motion {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    (symmetry : RayMotion param sectionMap) (model : Presents param sectionMap height graph) (positive : 0 < param)
    (odd : ∀ time label, label ∈ SharpContinuation.labels → height time (-label) = -height time label)
    (size : ∀ time label, label ∈ SharpContinuation.labels → |height time label| ≤ 1/2^23)
    {time label : ℝ} (radial : Real.exp time ∈ Ioo (1/3 : ℝ) 12) (valid : label ∈ SharpContinuation.labels)
    (rotation : Rotation) :
    sampleMean param sectionMap height graph (symmetry.turn rotation) time (symmetry.sign * label) =
      sampleMean param sectionMap height graph rotation time label := by
  let pos := ray param sectionMap time label (height time label) rotation
  have member : pos ∈ graph.carrier := (model.atHeight (Ioo_subset_Icc_self radial) valid (size _ _ valid) rotation).1
  have inside : pos ∈ FoldedBufferedMeanRayMotions.interior param := by
    change radialVariable param (timeAt param time) ∈ Ioo _ _
    rwa [time_radius positive]
  have signSq : symmetry.sign * symmetry.sign = 1 := by rcases symmetry.polarity with eqn | eqn <;> simp [eqn]
  have signAbs : |symmetry.sign| = 1 := by rcases symmetry.polarity with eqn | eqn <;> simp [eqn]
  have heightEq : height time (symmetry.sign * label) = symmetry.sign * height time label := by
    rcases symmetry.polarity with eqn | eqn <;> simp [eqn,odd _ _ valid]
  have law := weightedMean_motion (motion_on symmetry model odd size) signSq (interior_open positive) inside member (radialDrift param)
  have identify := symmetry.ray_eq time label (height time label) rotation
  change move symmetry.motion pos = _ at identify
  rw [identify,← heightEq] at law
  exact (congrArg abs law).trans (by rw [abs_mul,signAbs,one_mul])

private theorem buffer_drift_cont {param : ℝ} (positive : 0 < param) (time : ℝ) :
    ContinuousAt (radialDrift param) (timeAt param time) := by
  have radiusCont : Continuous (radialVariable param) := by
    change Continuous (fun arg => radialVariable param arg)
    simp only [radialVariable,if_neg positive.ne']; fun_prop
  unfold radialDrift
  apply ContinuousAt.div
  · exact continuousAt_const.sub (continuousAt_const.mul (radiusCont.continuousAt.pow 2))
  · exact radiusCont.continuousAt.mul (Real.continuous_sqrt.continuousAt.comp ((radiusCont.continuousAt.pow 2).add continuousAt_const))
  · rw [time_radius positive]; positivity

private theorem sample_path_cont {param : ℝ} (positive : 0 < param) (sectionMap : Field (Vec 4))
    (height : Field ℝ) (site : ℝ × ℝ) (rotation : Rotation) (domain : Set (ℝ × ℝ))
    (amp : ContinuousWithinAt (Function.uncurry height) domain site)
    (center : ContinuousAt (Function.uncurry (Folded.sectionSlice sectionMap)) site)
    (normal : ContinuousAt (Function.uncurry (sliceNormal (Folded.sectionSlice sectionMap))) site) :
    ContinuousWithinAt (fun arg : ℝ × ℝ => ray param sectionMap arg.1 arg.2 (height arg.1 arg.2) rotation) domain site := by
  let points := Folded.sectionSlice sectionMap
  let angular := fun arg : ℝ × ℝ => parallelSlice points arg.1 arg.2 (height arg.1 arg.2)
  have orient : ContinuousWithinAt angular domain site :=
    ((Real.continuous_cos.continuousAt.comp_continuousWithinAt amp).smul center.continuousWithinAt).add
      ((Real.continuous_sin.continuousAt.comp_continuousWithinAt amp).smul normal.continuousWithinAt)
  have clock : ContinuousAt (timeAt param) site.1 := (FoldedBracketingRadial.strip_derivative positive site.1).continuousAt
  simp only [ray_pair,BindingLevelRayDifferential.orbit_eq]
  exact (clock.comp (f := Prod.fst) continuousAt_fst).continuousWithinAt.prodMk
    ((BindingLevelRayDifferential.meridianEmbedding rotation).continuous.continuousAt.comp_continuousWithinAt (f := angular) orient)

private theorem sample_cont {param : ℝ} (positive : 0 < param) {moving : MovingData} (tube : Folded.BufferedTube moving param)
    {rows : Folded.BandRows} (cap : SmoothCapRows (Folded.fittedRows moving param) rows)
    (buffer : SectionBuffer (Folded.roundSection moving rows)) {height : Field ℝ} {graph : LevelGraph 6}
    (heightCont : ContinuousOn (Function.uncurry height) (univ ×ˢ SharpContinuation.labels))
    (size : ∀ time label, label ∈ SharpContinuation.labels → |height time label| ≤ 1/2^23)
    (model : Presents param (Folded.roundSection moving rows) height graph) {time label : ℝ}
    (radial : Real.exp time ∈ Icc (1/3 : ℝ) 12) (valid : label ∈ SharpContinuation.labels) (rotation : Rotation) :
    ContinuousWithinAt (Function.uncurry (sampleMean param (Folded.roundSection moving rows) height graph rotation))
      (univ ×ˢ SharpContinuation.labels) (time,label) := by
  let sectionMap := Folded.roundSection moving rows
  let path := fun site : ℝ × ℝ => ray param sectionMap site.1 site.2 (height site.1 site.2) rotation
  let pos := path (time,label)
  have member : pos ∈ graph.carrier := (model.atHeight radial valid (size _ _ valid) rotation).1
  have small : |height time label| < 1/2^22 := (size _ _ valid).trans_lt (by norm_num)
  obtain ⟨_,tangent,across⟩ := ray_differential model (wide radial) valid small rotation
  have nonzero : length (grad graph.defining pos) ≠ 0 := length_ne_of_transverse member tangent across
  have mean : ContinuousAt (weightedMean (radialDrift param) graph.defining) pos :=
    weightedMean_continuousAt (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds member.1)) nonzero
      (buffer_drift_cont positive time)
  let domain : Set (ℝ × ℝ) := univ ×ˢ SharpContinuation.labels
  have regular := fun band => (cap band).1
  have pathCont : ContinuousWithinAt path domain (time,label) := sample_path_cont positive sectionMap height
    (time,label) rotation domain (heightCont _ ⟨mem_univ _,valid⟩)
    (FoldedEndpointAngularFrame.log_slice tube regular buffer time valid).1.continuousAt
    (FoldedEndpointAngularFrame.log_normal tube regular buffer time valid).1.continuousAt
  exact (mean.comp_continuousWithinAt_of_eq (f := path) pathCont rfl).abs

private theorem signed_label {sign label : ℝ} (polarity : sign = 1 ∨ sign = -1) (valid : label ∈ Icc (0:ℝ) (Real.pi/6)) :
    sign * label ∈ SharpContinuation.labels := by
  rcases polarity with rfl | rfl <;> simp only [one_mul,neg_one_mul] <;>
    constructor <;> linarith [valid.1,valid.2,Real.pi_pos]

theorem folded_buffer_signed_mean_extension : Cartan.Spec.folded_buffer_signed_mean_extension := by
  intro moving dim dimension param tube rows cap sectionMap buffer height heightCont odd size graph model bound meridian
  have positive : 0 < param := by
    change 0 < 3 / ((dim : ℝ) - 1)
    have lower : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith)
  let value := sampleMean param sectionMap height graph
  have regularBound {time label : ℝ} (radial : Real.exp time ∈ Ioo (1/3 : ℝ) 12)
      (valid : label ∈ Ioo (0:ℝ) (Real.pi/6)) (rotation : Rotation) : value rotation time label ≤ bound := by
    have full : label ∈ SharpContinuation.labels := ⟨by linarith [valid.1,Real.pi_pos],valid.2.le⟩
    have equality := sample_motion (rotationMotion param sectionMap rotation) model positive odd size radial full 1
    simp only [rotationMotion,one_mul,mul_one] at equality
    exact equality.trans_le (meridian time (Ioo_subset_Icc_self radial) label valid)
  have both {time label : ℝ} (radial : Real.exp time ∈ Ioo (1/3 : ℝ) 12)
      (valid : label ∈ Ioo (0:ℝ) (Real.pi/6)) (rotation : Rotation) {sign : ℝ} (polarity : sign = 1 ∨ sign = -1) :
      value rotation time (sign * label) ≤ bound := by
    rcases polarity with rfl | rfl
    · simpa only [one_mul] using regularBound radial valid rotation
    · let symm := reflectionMotion param moving rows
      let reorder := (reflection_data param moving rows).choose
      let source := rotation * reorder⁻¹
      have full : label ∈ SharpContinuation.labels := ⟨by linarith [valid.1,Real.pi_pos],valid.2.le⟩
      have equality := sample_motion symm model positive odd size radial full source
      change value (source * reorder) time (-1 * label) = value source time label at equality
      rw [show source * reorder = rotation by simp [source]] at equality
      exact equality.trans_le (regularBound radial valid source)
  let box := Ioo (1/3 : ℝ) 12 ×ˢ Ioo (0 : ℝ) (Real.pi/6)
  have closedBound {radius label sign : ℝ} (radial : radius ∈ Icc (1/3 : ℝ) 12)
      (valid : label ∈ Icc (0:ℝ) (Real.pi/6)) (rotation : Rotation) (polarity : sign = 1 ∨ sign = -1) :
      value rotation (Real.log radius) (sign * label) ≤ bound := by
    let coord := fun site : ℝ × ℝ => (Real.log site.1,sign * site.2)
    have radiusPos : 0 < radius := lt_of_lt_of_le (by norm_num) radial.1
    have radialLog : Real.exp (Real.log radius) ∈ Icc (1/3 : ℝ) 12 := by rwa [Real.exp_log radiusPos]
    have regular := sample_cont positive tube cap buffer heightCont size model radialLog (signed_label polarity valid) rotation
    have coords : ContinuousAt coord (radius,label) := by
      dsimp only [coord]; fun_prop (disch := exact radiusPos.ne')
    have maps : MapsTo coord box (univ ×ˢ SharpContinuation.labels) := fun site mem =>
      ⟨mem_univ _,signed_label polarity (Ioo_subset_Icc_self mem.2)⟩
    have dense : (radius,label) ∈ closure box := by
      rw [show box = _ ×ˢ _ from rfl,closure_prod_eq,closure_Ioo (by norm_num : (1/3 : ℝ) ≠ 12),
        closure_Ioo (by linarith [Real.pi_pos] : (0 : ℝ) ≠ Real.pi/6)]
      exact ⟨radial,valid⟩
    apply ContinuousWithinAt.closure_le (f := Function.uncurry (value rotation) ∘ coord)
      dense (regular.comp_of_eq coords.continuousWithinAt maps rfl) continuousWithinAt_const
    intro site mem
    have pos : 0 < site.1 := lt_trans (by norm_num) mem.1.1
    have interiorRadial : Real.exp (Real.log site.1) ∈ Ioo (1/3 : ℝ) 12 := by rw [Real.exp_log pos]; exact mem.1
    exact both interiorRadial mem.2 rotation polarity
  intro point member
  obtain ⟨time,radial,label,valid,rotation,rfl⟩ := model.covers point member
  change value rotation time label ≤ bound
  by_cases nonneg : 0 ≤ label
  · simpa only [one_mul,Real.log_exp] using closedBound radial ⟨nonneg,valid.2⟩ rotation (Or.inl rfl : (1:ℝ) = 1 ∨ _)
  · have flipped : -label ∈ Icc (0:ℝ) (Real.pi/6) := ⟨by linarith,by linarith [valid.1]⟩
    simpa only [neg_one_mul,neg_neg,Real.log_exp] using closedBound radial flipped rotation (Or.inr rfl : (-1:ℝ) = 1 ∨ _)

end Cartan.Proof
