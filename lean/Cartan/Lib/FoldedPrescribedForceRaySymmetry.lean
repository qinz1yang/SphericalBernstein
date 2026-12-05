import Cartan.Lib.FoldedPrescribedCylinderPullback
import Cartan.Lib.BindingLevelPhysicalSamples
import Cartan.Lib.PhysicalFrameOrbitTransport
import Cartan.Lib.FoldedEndpointSignedGraph
import Cartan.Lib.CylinderLocationCoordinates

noncomputable section

open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.FoldedPrescribedForceRaySymmetry

open AngularCylinder Folded FoldedSharpLevelCoordinates FoldedCenterPreparation FoldedPrescribedCylinderPullback
open FoldedGraphDiagonal (Rotation)

variable {dim : ℕ} {force : Vec (dim+6) → ℝ}

theorem ambient_continuous (signed : SignedForce dim force) (axis : Vec dim) (scale : ℝ) :
    Continuous (ambientForce axis force scale) := by
  have warpCont : Continuous (fun point : Point 6 => (Real.cosh point.1)⁻¹) :=
    (Real.continuous_cosh.comp continuous_fst).inv₀ fun point => (Real.cosh_pos point.1).ne'
  have clock : Continuous (fun point : Point 6 => Real.tanh point.1) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp continuous_fst).div (Real.continuous_cosh.comp continuous_fst) fun point => (Real.cosh_pos point.1).ne'
  have loc : Continuous (fun point : Point 6 => Cylinder.location point.1 point.2 axis) :=
    (Cylinder.joinL dim 6).continuous.comp ((clock.smul continuous_const).prodMk (warpCont.smul continuous_snd))
  exact continuous_const.mul (warpCont.mul (signed.1.continuous.comp loc))

private def sample (time : ℝ) (ray : Vec 3) : Vec 4 :=
  !₂[Cylinder.warp time * ray 0,Cylinder.warp time * ray 1,Real.tanh time,Cylinder.warp time * ray 2]

theorem at_ray (signed : SignedForce dim force) (axis : Vec dim) (scale : ℝ) (sectionMap : Field (Vec 4))
    (time logq label amplitude : ℝ) (rotation : Rotation) :
    ambientForce axis force scale (time,orbitRay sectionMap rotation logq label amplitude) =
      scale * ((Real.cosh time)⁻¹ * force (meridianPoint axis (sample time (parallelSlice (sectionSlice sectionMap) logq label amplitude)))) := by
  let ray := parallelSlice (sectionSlice sectionMap) logq label amplitude
  have placed : Cylinder.location time (orbitRay sectionMap rotation logq label amplitude) axis =
      act rotation 1 (meridianPoint axis (sample time ray)) := BindingLevelPhysicalSamples.location_sample axis rotation time ray
  change scale * ((Real.cosh time)⁻¹ * force (Cylinder.location time _ axis)) = _
  rw [placed,signed.2.1]

theorem rotated (signed : SignedForce dim force) (axis : Vec dim) (scale : ℝ) (sectionMap : Field (Vec 4))
    (time logq label amplitude : ℝ) (first second : Rotation) :
    ambientForce axis force scale (time,orbitRay sectionMap first logq label amplitude) =
      ambientForce axis force scale (time,orbitRay sectionMap second logq label amplitude) := by
  rw [at_ray signed,at_ray signed]

theorem reflected (signed : SignedForce dim force) (axis : Vec dim) (scale : ℝ) (moving : MovingData) (rows : BandRows)
    (time logq label amplitude : ℝ) (first second : Rotation) :
    ambientForce axis force scale (time,orbitRay (roundSection moving rows) first logq (-label) (-amplitude)) =
      -ambientForce axis force scale (time,orbitRay (roundSection moving rows) second logq label amplitude) := by
  let ray := parallelSlice (sectionSlice (roundSection moving rows)) logq label amplitude
  obtain ⟨swap,reorder⟩ := PhysicalFrameOrbitTransport.uniform_reorder
  have eqn := (signed.2.1 swap 1 (meridianPoint axis (FoldedLabelReflection.mirror (sample time ray)))).symm
  rw [← reorder axis (sample time ray),signed.2.2] at eqn
  have sampleEq : sample time (FoldedOrbitGapReflection.mirror ray) = FoldedLabelReflection.mirror (sample time ray) := by
    change sample time !₂[ray 0,-ray 1,-ray 2] = _
    ext index
    fin_cases index <;> simp [sample,FoldedLabelReflection.mirror]
  rw [at_ray signed,at_ray signed,FoldedEndpointSignedGraph.parallel_reflect]
  change scale * (_ * force (meridianPoint axis (sample time (FoldedOrbitGapReflection.mirror ray)))) = _
  rw [sampleEq,eqn]; ring

theorem reversed (signed : SignedForce dim force) (axis : Vec dim) (scale : ℝ) (sectionMap : Field (Vec 4))
    (time logq label amplitude : ℝ) (rotation : Rotation) :
    ambientForce axis force scale (-time,orbitRay sectionMap rotation logq label amplitude) =
      ambientForce axis force scale (time,orbitRay sectionMap rotation logq label amplitude) := by
  let ray := parallelSlice (sectionSlice sectionMap) logq label amplitude
  have pointEq : meridianPoint axis (sample (-time) ray) = meridianPoint (-axis) (sample time ray) := by
    unfold meridianPoint
    congr 1
    simp [sample,Cylinder.warp,Real.cosh_neg,Real.tanh_neg,neg_smul,smul_neg]
  obtain ⟨orthogonal,moved⟩ := Polar.exists_axial_orthogonal axis (-axis) (norm_neg axis).symm
  have same := signed.2.1 1 orthogonal (meridianPoint axis (sample time ray))
  rw [FoldedOrbitSymmetries.act_meridian,moved,FoldedOrbitSymmetries.act_identity] at same
  rw [at_ray signed,at_ray signed,Real.cosh_neg]
  change scale * (_ * force (meridianPoint axis (sample (-time) ray))) = _
  rw [pointEq,same]

end Cartan.FoldedPrescribedForceRaySymmetry
