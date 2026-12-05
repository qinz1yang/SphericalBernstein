import Cartan.Lib.FoldedSignedSpeedRayChart
import Cartan.Lib.PhysicalFrameOrbitTransport

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Cartan.FoldedSignedSpeedRaySymmetry

open Folded SharpContinuation FoldedCenterPreparation FoldedGateNormalChart
open FoldedSignedSpeedRayChart FoldedFocalMeridianCoordinates

variable {dim : ℕ} {data : MovingData} {rows : BandRows} {param : ℝ}

theorem neg_mem {label : ℝ} (valid : label ∈ labels) : -label ∈ labels :=
  ⟨neg_le_neg valid.2, by linarith only [valid.1]⟩

theorem tube_seam (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (time label amount : ℝ) : tubeMap data rows param ((time,-label),-amount) =
      FoldedLabelReflection.mirror (tubeMap data rows param ((time,label),amount)) := by
  open FoldedAngularReflectionLaw FoldedTraceMotion FoldedTestPackedPath in
    have law := chart_image positive tube rows cap buffer .seam (p := logInput ((time,label),amount))
      ((FoldedPhysicalParallelCoordinates.timeAxis_sq time).trans_lt (FoldedSquareInverse.logSquare_mem _).2)
    simpa only [tubeMap, comp_apply, logInput, action, axisImage, Mirror.swapAxis, Bool.false_eq_true,
      ite_false, Mirror.label, Mirror.labelOrigin, Mirror.sign, zero_sub, neg_one_mul,
      show ∀ sample, Mirror.seam.linear sample = FoldedLabelReflection.mirror sample from fun _ => rfl] using law

attribute [local irreducible] tubeMap meridianPoint

theorem axis_readings {surface : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)}
    {speed : Vec (dim+6) → ℝ} (hyp : SignedHypersurface dim surface normal) (signed : SignedOn dim surface speed)
    {first second : Vec dim} (equal : ‖first‖ = ‖second‖) (point : Input)
    (firstDiff : DifferentiableAt ℝ (chart data rows param first) point)
    (secondDiff : DifferentiableAt ℝ (chart data rows param second) point)
    (member : chart data rows param first point ∈ Round.inSpace surface) :
    speed (chart data rows param second point) = speed (chart data rows param first point) ∧
      factor (chart data rows param second) normal point = factor (chart data rows param first) normal point := by
  obtain ⟨orthogonal,send⟩ := Polar.exists_axial_orthogonal first second equal
  let motion := Polar.actLinearIsometry 1 orthogonal
  let left := chart data rows param first
  let right := chart data rows param second
  have move (arg : Input) : motion (left arg) = right arg := by
    change act 1 orthogonal (meridianPoint first _) = meridianPoint second _
    rw [FoldedOrbitSymmetries.act_meridian, send, FoldedOrbitSymmetries.act_identity]
  change speed (right point) = speed (left point) ∧ _
  have normalEq : normal (right point) = motion (normal (left point)) :=
    (congrArg normal (move point).symm).trans (hyp.rotated 1 orthogonal _ member)
  have rate : motion (vertical left point) = vertical right point := by
    have moved := motion.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt point.2 (vertical_rate firstDiff)
    exact (moved.congr_of_eventuallyEq (.of_forall fun amount => (move (point.1,amount)).symm)).unique
      (vertical_rate secondDiff)
  refine ⟨(congrArg speed (move point).symm).trans (signed.1 1 orthogonal _ member), ?_⟩
  change ⟪vertical right point,normal (right point)⟫_ℝ = _
  rw [← rate, normalEq, motion.inner_map_map]
  rfl

theorem seam_readings (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {surface : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)} {speed : Vec (dim+6) → ℝ}
    (hyp : SignedHypersurface dim surface normal) (signed : SignedOn dim surface speed)
    {axis : Vec dim} (unit : ‖axis‖ = 1) (time label amount : ℝ) (valid : label ∈ labels)
    (member : chart data rows param axis ((time,label),amount) ∈ Round.inSpace surface)
    (reflectedMem : chart data rows param axis ((time,-label),-amount) ∈ Round.inSpace surface) :
    let ray := chart data rows param axis
    speed (ray ((time,-label),-amount)) = -speed (ray ((time,label),amount)) ∧
      factor ray normal ((time,-label),-amount) = factor ray normal ((time,label),amount) := by
  let ray := chart data rows param axis
  let site := (time,label)
  let other := (time,-label)
  obtain ⟨rotation,reorder⟩ := PhysicalFrameOrbitTransport.uniform_reorder
  let motion := Polar.actLinearIsometry (dim := dim) rotation 1
  let flip := reflection dim
  have move (angle : ℝ) : motion (ray (other,-angle)) = flip (ray (site,angle)) := by
    change act rotation 1 (meridianPoint axis (tubeMap _ _ _ ((time,-label),-angle))) =
      reflection dim (meridianPoint axis (tubeMap _ _ _ ((time,label),angle)))
    rw [tube_seam positive tube cap buffer, reorder]
  have normEq : motion (normal (ray (other,-amount))) = -flip (normal (ray (site,amount))) := by
    calc
      _ = normal (motion (ray (other,-amount))) := (hyp.rotated rotation 1 _ reflectedMem).symm
      _ = _ := (congrArg normal (move amount)).trans (hyp.reflected _ member)
  have left := vertical_rate ((chart_smooth positive tube cap buffer unit (site,amount) valid).differentiableAt (by simp))
  have right := vertical_rate ((chart_smooth positive tube cap buffer unit (other,-amount) (neg_mem valid)).differentiableAt (by simp))
  have backwards : HasDerivAt (fun angle => ray (other,-angle)) (-vertical ray (other,-amount)) amount := by
    simpa only [Function.comp_def, id_eq, neg_one_smul] using right.scomp amount (hasDerivAt_id amount).neg
  have rate : motion (vertical ray (other,-amount)) = -flip (vertical ray (site,amount)) := by
    have moved := motion.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt amount backwards
    have reflected := flip.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt amount left
    have eqn := (moved.congr_of_eventuallyEq (.of_forall fun angle => (move angle).symm)).unique reflected
    change motion (-vertical ray (other,-amount)) = flip (vertical ray (site,amount)) at eqn
    rw [map_neg] at eqn
    exact neg_eq_iff_eq_neg.mp eqn
  constructor
  · calc
      speed (ray (other,-amount)) = speed (motion (ray (other,-amount))) := (signed.1 rotation 1 _ reflectedMem).symm
      _ = _ := (congrArg speed (move amount)).trans (signed.2 _ member)
  · change ⟪vertical ray (other,-amount),normal (ray (other,-amount))⟫_ℝ = _
    rw [← motion.inner_map_map (vertical ray (other,-amount)) (normal _), rate, normEq, inner_neg_neg, flip.inner_map_map]
    rfl

end Cartan.FoldedSignedSpeedRaySymmetry
