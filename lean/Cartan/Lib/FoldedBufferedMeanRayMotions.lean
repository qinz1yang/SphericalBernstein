import Cartan.Lib.CylinderCarrierDifferentialMotion
import Cartan.Lib.BindingLevelRayDifferential
import Cartan.Lib.FoldedCoreSlabModel
import Cartan.Lib.FoldedLevelRayMotions
import Cartan.Lib.FoldedBracketingRadial
import Cartan.Lib.PhysicalFrameOrbitTransport

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.FoldedBufferedMeanRayMotions

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open AngularCylinder FoldedCoreSlab CylinderCarrierDifferentialMotion
open FoldedSharpLevelCoordinates (orbitRay)
open FoldedBindingDisk (Rotation)

def interior (param : ℝ) : Set (Point 6) := {point | radialVariable param point.1 ∈ Ioo (1/3) 12}

theorem interior_open {param : ℝ} (positive : 0 < param) : IsOpen (interior param) := by
  apply isOpen_Ioo.preimage
  change Continuous (fun point : Point 6 => radialVariable param point.1)
  simp only [radialVariable,if_neg positive.ne']; fun_prop

theorem time_radius {param : ℝ} (positive : 0 < param) (logq : ℝ) :
    radialVariable param (timeAt param logq) = Real.exp logq := FoldedBracketingRadial.radius_time positive logq

theorem wide {logq : ℝ} (radial : Real.exp logq ∈ Icc (1/3 : ℝ) 12) :
    Real.exp logq ∈ Ioo (1/4 : ℝ) 13 :=
  ⟨lt_of_lt_of_le (by norm_num) radial.1,lt_of_le_of_lt radial.2 (by norm_num)⟩

theorem ray_pair (param : ℝ) (sectionMap : Field (Vec 4)) (logq label angle : ℝ) (rotation : Rotation) :
    ray param sectionMap logq label angle rotation = (timeAt param logq,orbitRay sectionMap rotation logq label angle) := rfl

private theorem lift_orbit_eq (motion : Vec 6 ≃ₗᵢ[ℝ] Vec 6) (param : ℝ) (sectionMap : Field (Vec 4))
    (time leftLabel rightLabel leftAngle rightAngle : ℝ) (left right : Rotation)
    (eqn : motion (orbitRay sectionMap left time leftLabel leftAngle) = orbitRay sectionMap right time rightLabel rightAngle) :
    move motion (ray param sectionMap time leftLabel leftAngle left) = ray param sectionMap time rightLabel rightAngle right :=
  Prod.ext rfl eqn

structure RayMotion (param : ℝ) (sectionMap : Field (Vec 4)) where
  motion : Vec 6 ≃ₗᵢ[ℝ] Vec 6
  sign : ℝ
  polarity : sign = 1 ∨ sign = -1
  turn : Rotation → Rotation
  ray_eq : ∀ logq label angle rotation, move motion (ray param sectionMap logq label angle rotation) =
    ray param sectionMap logq (sign * label) (sign * angle) (turn rotation)

def rotationMotion (param : ℝ) (sectionMap : Field (Vec 4)) (rotation : Rotation) : RayMotion param sectionMap where
  motion := (FoldedLevelRayMotions.rotate rotation).toLinearIsometryEquiv rfl
  sign := 1
  polarity := Or.inl rfl
  turn := (rotation * ·)
  ray_eq := by
    intro logq label angle frame
    simp only [one_mul]
    apply Prod.ext
    · rfl
    · exact FoldedLevelRayMotions.rotate_orbit ..

private theorem insert_meridian (vec : Vec 3) : FoldedLevelRayMotions.insert vec =
    Folded.meridianPoint (0 : Vec 0) !₂[vec 0,vec 1,0,vec 2] := by
  apply (coordinates 0).injective
  rw [Folded.meridianPoint,LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · ext index; exact Fin.elim0 index
  · rfl

def flip : Vec 6 ≃ₗᵢ[ℝ] Vec 6 := reflection 0

private theorem flip_insert {reorder : Rotation}
    (permutes : ∀ (sample : Vec 4), reflection 0 (Folded.meridianPoint (0 : Vec 0) sample) =
      act reorder 1 (Folded.meridianPoint (0 : Vec 0) (FoldedLabelReflection.mirror sample)))
    (vec : Vec 3) (rotation : Rotation) :
    flip (FoldedLevelRayMotions.rotate rotation (FoldedLevelRayMotions.insert vec)) =
      FoldedLevelRayMotions.rotate (rotation * reorder) (FoldedLevelRayMotions.insert (FoldedOrbitGapReflection.mirror vec)) := by
  change reflection 0 (act (dim := 0) rotation 1 _) = act (dim := 0) (rotation * reorder) 1 _
  rw [insert_meridian,insert_meridian,Polar.reflection_act,permutes,Polar.act_act,one_mul]
  rfl

theorem reflection_data (param : ℝ) (moving : MovingData) (rows : Folded.BandRows) :
    ∃ reorder : Rotation, ∀ logq label angle rotation,
      move flip (ray param (Folded.roundSection moving rows) logq label angle rotation) =
        ray param (Folded.roundSection moving rows) logq (-label) (-angle) (rotation * reorder) := by
  obtain ⟨reorder,permutes⟩ := PhysicalFrameOrbitTransport.uniform_reorder
  refine ⟨reorder, fun logq label angle rotation => ?_⟩
  apply lift_orbit_eq
  simp only [FoldedLevelRayMotions.orbit_as_rotate,FoldedEndpointSignedGraph.parallel_reflect moving rows logq label angle]
  exact flip_insert (permutes (0 : Vec 0)) _ rotation

def reflectionMotion (param : ℝ) (moving : MovingData) (rows : Folded.BandRows) :
    RayMotion param (Folded.roundSection moving rows) where
  motion := flip
  sign := -1
  polarity := Or.inr rfl
  turn := (· * (reflection_data param moving rows).choose)
  ray_eq := by
    simpa only [neg_one_mul] using (reflection_data param moving rows).choose_spec

variable {param logq label angle : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}

theorem ray_differential (model : Presents param sectionMap height graph) (radial : Real.exp logq ∈ Ioo (1/4 : ℝ) 13)
    (valid : label ∈ SharpContinuation.labels) (small : |angle| < 1/2^22) (rotation : Rotation) :
    let path := fun amp => ray param sectionMap logq label amp rotation
    let velocity : Point 6 := (0,orbitRay sectionMap rotation logq label (angle + Real.pi/2))
    HasDerivAt path velocity angle ∧ IsCylTangent (path angle) velocity ∧
      fderiv ℝ graph.defining (path angle) velocity = 1 := by
  intro path velocity
  have jet : HasDerivAt path velocity angle := (hasDerivAt_const angle (timeAt param logq)).prodMk
    (BindingLevelRayDifferential.amp_deriv ..)
  have near := continuous_abs.continuousAt.eventually_lt continuousAt_const small
  have smooth := (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds
    (model.rays logq radial label valid angle small rotation).1)).differentiableAt (by simp)
  have unit : (fun amp => ‖orbitRay sectionMap rotation logq label amp‖ ^ 2) =ᶠ[𝓝 angle] fun _ => (1 : ℝ) := by
    filter_upwards [near] with amp inside
    have equal := (model.rays logq radial label valid amp inside rotation).2.1
    change ‖orbitRay sectionMap rotation logq label amp‖ = 1 at equal
    rw [equal,one_pow]
  have orth := (BindingLevelRayDifferential.amp_deriv sectionMap rotation logq label angle).norm_sq.unique
    ((hasDerivAt_const angle (1 : ℝ)).congr_of_eventuallyEq unit)
  have eqn : (graph.defining ∘ path) =ᶠ[𝓝 angle] fun amp => amp - height logq label := by
    filter_upwards [near] with amp inside using (model.rays logq radial label valid amp inside rotation).2.2.2
  refine ⟨jet,?_,(smooth.hasFDerivAt.comp_hasDerivAt angle jet).unique
    (((hasDerivAt_id angle).sub_const (height logq label)).congr_of_eventuallyEq eqn)⟩
  change 2 * ⟪(path angle).2,velocity.2⟫_ℝ = 0 at orth
  change ⟪(path angle).2,velocity.2⟫_ℝ = 0
  linarith

theorem motion_on (symmetry : RayMotion param sectionMap) (model : Presents param sectionMap height graph)
    (odd : ∀ time label, label ∈ SharpContinuation.labels → height time (-label) = -height time label)
    (size : ∀ time label, label ∈ SharpContinuation.labels → |height time label| ≤ 1/2^23) :
    MotionOn graph (interior param) symmetry.motion symmetry.sign := by
  intro point inside member
  have buffered : point ∈ bufferCarrier param graph := ⟨member,Ioo_subset_Icc_self inside⟩
  obtain ⟨time,radial,label,valid,rotation,rfl⟩ := model.covers point buffered
  let angle := height time label
  let path := fun amp => ray param sectionMap time label amp rotation
  let velocity : Point 6 := (0,orbitRay sectionMap rotation time label (angle + Real.pi/2))
  have small : |angle| < 1/2^22 := (size time label valid).trans_lt (by norm_num)
  have absSign : |symmetry.sign| = 1 := by rcases symmetry.polarity with pos | neg <;> simp [*]
  have signedValid : symmetry.sign * label ∈ SharpContinuation.labels := by
    rcases symmetry.polarity with pos | neg
    · simpa only [pos,one_mul] using valid
    · rw [neg,neg_one_mul]; exact ⟨neg_le_neg valid.2,by linarith [valid.1]⟩
  have signedHeight : height time (symmetry.sign * label) = symmetry.sign * angle := by
    rcases symmetry.polarity with pos | neg <;> simp [*,angle]
  have moveSmall {amp : ℝ} (bound : |amp| < 1/2^22) : |symmetry.sign * amp| < 1/2^22 := by
    rwa [abs_mul,absSign,one_mul]
  have target : move symmetry.motion (path angle) ∈ graph.carrier := by
    rw [show move symmetry.motion (path angle) = _ from symmetry.ray_eq time label angle rotation, ← signedHeight]
    exact (model.atHeight radial signedValid (size _ _ signedValid) _).1
  obtain ⟨jet,tangent,transverse⟩ := ray_differential model (wide radial) valid small rotation
  refine ⟨target,velocity,tangent,transverse,?_⟩
  have equal : (fun amp => graph.defining (move symmetry.motion (path amp))) =ᶠ[𝓝 angle]
      fun amp => symmetry.sign * amp - height time (symmetry.sign * label) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const small] with amp bound
    rw [show move symmetry.motion (path amp) = _ from symmetry.ray_eq time label amp rotation]
    exact (model.rays time (wide radial) _ signedValid _ (moveSmall bound) _).2.2.2
  have smooth := (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds target.1)).differentiableAt (by simp)
  have moved := (move symmetry.motion).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt angle jet
  have slope : HasDerivAt (fun amp => symmetry.sign * amp - height time (symmetry.sign * label)) symmetry.sign angle := by
    simpa using (((hasDerivAt_id angle).const_mul symmetry.sign).sub_const (height time (symmetry.sign * label)))
  exact (smooth.hasFDerivAt.comp_hasDerivAt angle moved).unique (slope.congr_of_eventuallyEq equal)

end Cartan.FoldedBufferedMeanRayMotions
