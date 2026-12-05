import Cartan.Lib.FoldedPrescribedCylinderPullback
import Cartan.Lib.BindingLevelPhysicalSamples
import Cartan.Lib.FoldedSlabCenterLocation
import Cartan.Lib.FoldedReflectionBinding

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.FoldedPrescribedSignedSamples

open AngularCylinder Cylinder Folded FoldedCenterPreparation FoldedPrescribedCylinderPullback
open BindingCayleyColumns CoreSlabOrbitCoordinates

theorem ambient_smooth {dim : ℕ} (axis : Vec dim) {force : Vec (dim + 6) → ℝ}
    (smooth : ContDiff ℝ ∞ force) (scale : ℝ) : ContDiff ℝ ∞ (ambientForce axis force scale) := by
  have warpSmooth : ContDiff ℝ ∞ (fun point : Point 6 => warp point.1) :=
    (Real.contDiff_cosh.comp contDiff_fst).inv (fun point => (Real.cosh_pos point.1).ne')
  have poleSmooth : ContDiff ℝ ∞ (fun point : Point 6 => Real.tanh point.1) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.contDiff_sinh.comp contDiff_fst).div (Real.contDiff_cosh.comp contDiff_fst) (fun point => (Real.cosh_pos point.1).ne')
  have locSmooth := (joinCLM dim 6).contDiff.comp ((poleSmooth.smul (contDiff_const (c := axis))).prodMk
    (warpSmooth.smul contDiff_snd))
  have smoothLocation : ContDiff ℝ ∞ (fun point : Point 6 => location point.1 point.2 axis) := by
    simpa only [Function.comp_def,joinCLM_apply,location,Pi.smul_apply',warp] using locSmooth
  exact contDiff_const.mul (warpSmooth.mul (smooth.comp smoothLocation))

def raw (time : ℝ) (ray : Vec 3) : Vec 4 :=
  !₂[warp time * ray 0, warp time * ray 1, Real.tanh time, warp time * ray 2]

theorem neg_axis {dim : ℕ} (axis : Vec dim) {force : Vec (dim + 6) → ℝ} (signed : SignedForce dim force)
    (sample : Vec 4) : force (meridianPoint (-axis) sample) = force (meridianPoint axis sample) := by
  obtain ⟨orthogonal,h⟩ := Polar.exists_axial_orthogonal axis (-axis) (norm_neg _).symm
  have motion := FoldedOrbitSymmetries.act_meridian 1 orthogonal axis sample
  rw [h, FoldedOrbitSymmetries.act_identity] at motion
  rw [← motion, signed.2.1]

theorem raw_time {dim : ℕ} (axis : Vec dim) {force : Vec (dim + 6) → ℝ} (signed : SignedForce dim force)
    (time : ℝ) (ray : Vec 3) :
    force (meridianPoint axis (raw (-time) ray)) = force (meridianPoint axis (raw time ray)) := by
  rw [← neg_axis axis signed (raw time ray)]
  congr 1
  unfold meridianPoint
  simp [raw,warp,Real.cosh_neg,Real.tanh_neg]

theorem raw_angle {dim : ℕ} (axis : Vec dim) {force : Vec (dim + 6) → ℝ} (signed : SignedForce dim force)
    (time : ℝ) (ray : Vec 3) :
    force (meridianPoint axis (raw time (-ray))) = -force (meridianPoint axis (raw time ray)) := by
  rw [← signed.2.2, FoldedSignedMeridianExtension.reflection_meridianPoint]
  have eq : raw time (-ray) = FoldedSignedMeridianExtension.reflectSample (raw time ray) := by
    ext index; fin_cases index <;> simp [raw,FoldedSignedMeridianExtension.reflectSample]
  rw [eq]

theorem signed_value {dim : ℕ} (axis : Vec dim) {force : Vec (dim + 6) → ℝ} (signed : SignedForce dim force)
    (scale time : ℝ) (rotation : FoldedBindingDisk.Rotation) (timeNeg angleNeg : Bool) (ray : Vec 3) :
    ambientForce axis force scale (sign timeNeg * time, sign angleNeg • rotate rotation (insertMeridian ray)) =
      (scale * sign angleNeg) * (warp time * force (meridianPoint axis (raw time ray))) := by
  let clock := sign timeNeg * time
  have loc := BindingLevelPhysicalSamples.location_sample axis rotation clock (sign angleNeg • ray)
  change location clock (rotate rotation (insertMeridian (sign angleNeg • ray))) axis =
    act rotation 1 (meridianPoint axis (raw clock (sign angleNeg • ray))) at loc
  rw [map_smul,map_smul] at loc
  change scale * (warp clock * force (location clock _ axis)) = _
  rw [loc, signed.2.1]
  cases timeNeg <;> cases angleNeg <;>
    simp [clock,sign,warp,raw_time axis signed,raw_angle axis signed]

theorem sampled_value {dim : ℕ} {data : MovingData} {param : ℝ} {rows : BandRows} (hp : 0 < param)
    (tube : BufferedTube data param) (buffer : SectionBuffer (roundSection data rows))
    (axis : Vec dim) (force : Vec (dim+6) → ℝ) (logq label angle : ℝ) (hl : label ∈ SharpContinuation.labels) :
    let sectionMap := roundSection data rows
    let time := FoldedCoreSlab.timeAt param logq
    let ray := parallelSlice (sectionSlice sectionMap) logq label angle
    warp time * force (meridianPoint axis (raw time ray)) = sampledForce param sectionMap axis force logq label angle := by
  intro sectionMap time ray
  have pole : FoldedAngularSpliceAssembly.center param sectionMap logq label 2 = FoldedLogMeridianWeights.axis param logq :=
    (congrArg (fun point : Vec 4 => point 2) (FoldedLogMeridianModel.model_eq_sample hp tube buffer 0 logq hl).2).symm
  have poleEq : Real.tanh time = FoldedAngularSpliceAssembly.center param sectionMap logq label 2 :=
    (FoldedSlabCenterLocation.weights hp logq).2.1.trans pole.symm
  have radiusEq : warp time = √(1 - (FoldedAngularSpliceAssembly.center param sectionMap logq label 2)^2) := by
    rw [← poleEq, show 1 - Real.tanh time ^ 2 = warp time ^ 2 by linarith only [warp_sq_add_tanh_sq time], Real.sqrt_sq (warp_pos _).le]
  unfold sampledForce FoldedAngularSpliceAssembly.sample raw
  rw [poleEq,radiusEq]

theorem reordering : ∃ rotation : FoldedBindingDisk.Rotation, ∀ vec : Vec 3,
    rotate rotation (insertMeridian vec) = -insertMeridian (FoldedOrbitGapReflection.mirror vec) := by
  let perm := Equiv.swap (0 : Fin 3) 1
  obtain ⟨rotation, action⟩ := Polar.exists_rotation_permuting_diagonal perm
  refine ⟨rotation, fun vec => ?_⟩
  let sample : Vec 4 := !₂[vec 0,vec 1,0,vec 2]
  have block : conjugate rotation (frame !₂[vec 0,vec 1,0,0,0]) =
      -frame !₂[vec 0,-vec 1,0,0,0] := by
    apply Subtype.ext
    change rotation.val * (frame !₂[sample 0, sample 1,0,0,0]).val * rotation.valᵀ =
      -(frame !₂[(FoldedLabelReflection.mirror sample) 0,(FoldedLabelReflection.mirror sample) 1,0,0,0]).val
    rw [Polar.section_frame_diagonal sample, Polar.section_frame_diagonal (FoldedLabelReflection.mirror sample), action, Matrix.diagonal_neg]
    congr 1
    funext index
    fin_cases index <;> norm_num [perm,Polar.eigenvalues,FoldedLabelReflection.mirror,Equiv.swap_apply_def] <;> ring
  rw [rotate_insert, FoldedBindingDisk.rotatedMatrix,block,map_neg,frame.symm_apply_apply]
  rw [show FoldedOrbitGapReflection.mirror vec = !₂[vec 0,-vec 1,-vec 2] from rfl]
  ext index; fin_cases index <;> simp [insertMeridian]

end Cartan.FoldedPrescribedSignedSamples
