import Cartan.Lib.FoldedBufferedMeanRayMotions
import Cartan.Lib.CylinderSignedMeanTransport
import Cartan.Lib.BindingLevelPhysicalSamples

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.FoldedPositiveSheetMeanMotions

open AngularCylinder FoldedCoreSlab FoldedSharpLevelCoordinates SharpContinuation
open CylinderCarrierDifferentialMotion CylinderSignedMeanTransport FoldedBufferedMeanRayMotions
open FoldedBindingDisk (Rotation)

variable {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}

theorem read_ray (pres : Presentation param sectionMap height graph) (positive : 0 < param)
    (logq : ℝ) {label amplitude : ℝ} (valid : label ∈ labels) (small : |amplitude| < 1 / 2 ^ 22) (rotation : Rotation) :
    let point := ray param sectionMap logq label amplitude rotation
    point ∈ graph.tube ∧ ‖point.2‖ = 1 ∧ graph.distance point = amplitude ∧ graph.defining point = amplitude - height logq label :=
  pres.on_ray logq label valid amplitude small rotation _ (abs_of_pos (BindingLevelPhysicalSamples.strip_positive positive logq))

theorem carrier_ray (pres : Presentation param sectionMap height graph) (positive : 0 < param)
    (logq : ℝ) {label : ℝ} (valid : label ∈ labels) (small : |height logq label| < 1 / 2 ^ 22) (rotation : Rotation) :
    ray param sectionMap logq label (height logq label) rotation ∈ graph.carrier := by
  obtain ⟨inside,unit,_,read⟩ := read_ray pres positive logq valid small rotation
  exact ⟨inside,unit,read.trans (sub_self _)⟩

theorem positive_cover (pres : Presentation param sectionMap height graph) {point : Point 6}
    (member : point ∈ graph.carrier) (pos : 0 < point.1) :
    ∃ logq label rotation, label ∈ labels ∧ point = ray param sectionMap logq label (height logq label) rotation := by
  obtain ⟨logq,label,amplitude,rotation,valid,small,clock,angle⟩ := pres.covers point member.1 member.2.1 pos.ne'
  have read := (pres.on_ray logq label valid amplitude small rotation point.1 clock).2.2.2
  rw [← angle,Prod.mk.eta,member.2.2] at read
  have amp : amplitude = height logq label := sub_eq_zero.mp read.symm
  rw [abs_of_pos pos] at clock
  exact ⟨logq,label,rotation,valid,Prod.ext clock (amp ▸ angle)⟩

theorem amplitude_transverse (pres : Presentation param sectionMap height graph) (positive : 0 < param)
    {logq label amplitude : ℝ} (valid : label ∈ labels) (small : |amplitude| < 1/2^22) (rotation : Rotation) :
    let path := fun angle => ray param sectionMap logq label angle rotation
    let velocity : Point 6 := (0,orbitRay sectionMap rotation logq label (amplitude + Real.pi/2))
    HasDerivAt path velocity amplitude ∧ IsCylTangent (path amplitude) velocity ∧
      fderiv ℝ graph.defining (path amplitude) velocity = 1 := by
  intro path velocity
  have spatial := BindingLevelRayDifferential.amp_deriv sectionMap rotation logq label amplitude
  have jet : HasDerivAt path velocity amplitude := (hasDerivAt_const amplitude (timeAt param logq)).prodMk spatial
  have nearby := continuous_abs.continuousAt.eventually_lt continuousAt_const small
  have normEq : (fun angle => ‖orbitRay sectionMap rotation logq label angle‖ ^ 2) =ᶠ[𝓝 amplitude] fun _ => (1 : ℝ) := by
    filter_upwards [nearby] with angle ha
    have unit : ‖orbitRay sectionMap rotation logq label angle‖ = 1 := (read_ray pres positive logq valid ha rotation).2.1
    rw [unit,one_pow]
  have orth := spatial.norm_sq.unique ((hasDerivAt_const amplitude (1 : ℝ)).congr_of_eventuallyEq normEq)
  have eqn : graph.defining ∘ path =ᶠ[𝓝 amplitude] fun angle => angle - height logq label := by
    filter_upwards [nearby] with angle ha using (read_ray pres positive logq valid ha rotation).2.2.2
  have diff := (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds (read_ray pres positive logq valid small rotation).1)).differentiableAt (by simp)
  refine ⟨jet,?_,(diff.hasFDerivAt.comp_hasDerivAt amplitude jet).unique (((hasDerivAt_id amplitude).sub_const _).congr_of_eventuallyEq eqn)⟩
  change 2 * ⟪(path amplitude).2,velocity.2⟫_ℝ = 0 at orth
  change ⟪(path amplitude).2,velocity.2⟫_ℝ = 0
  linarith

theorem positive_motion (pres : Presentation param sectionMap height graph) (positive : 0 < param)
    (odd : ∀ logq label, label ∈ labels → height logq (-label) = -height logq label)
    (size : ∀ logq label, label ∈ labels → |height logq label| ≤ 1/2^23)
    (symmetry : RayMotion param sectionMap) : MotionOn graph {point | 0 < point.1} symmetry.motion symmetry.sign := by
  intro point pos member
  obtain ⟨logq,label,rotation,valid,rfl⟩ := positive_cover pres member pos
  let angle := height logq label
  let path := fun amp => ray param sectionMap logq label amp rotation
  let velocity : Point 6 := (0,orbitRay sectionMap rotation logq label (angle + Real.pi/2))
  have small : |angle| < 1/2^22 := (size logq label valid).trans_lt (by norm_num)
  have signedValid : symmetry.sign * label ∈ labels := by
    rcases symmetry.polarity with eqn | eqn
    · simpa only [eqn,one_mul] using valid
    · rw [eqn,neg_one_mul]; exact ⟨neg_le_neg valid.2,by linarith [valid.1]⟩
  have signedHeight : height logq (symmetry.sign * label) = symmetry.sign * angle := by
    rcases symmetry.polarity with eqn | eqn <;> simp [eqn,angle,odd _ _ valid]
  have moveSmall {amp : ℝ} (ha : |amp| < 1/2^22) : |symmetry.sign * amp| < 1/2^22 := by
    rcases symmetry.polarity with eqn | eqn <;> simpa [eqn] using ha
  have target : move symmetry.motion (path angle) ∈ graph.carrier := by
    rw [show move symmetry.motion (path angle) = _ from symmetry.ray_eq ..,← signedHeight]
    exact carrier_ray pres positive logq signedValid ((size _ _ signedValid).trans_lt (by norm_num)) _
  obtain ⟨jet,tangent,transverse⟩ := amplitude_transverse (logq := logq) pres positive valid small rotation
  refine ⟨target,velocity,tangent,transverse,?_⟩
  have eqn : (fun amp => graph.defining (move symmetry.motion (path amp))) =ᶠ[𝓝 angle]
      fun amp => symmetry.sign * amp - height logq (symmetry.sign * label) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const small] with amp bound
    rw [show move symmetry.motion (path amp) = _ from symmetry.ray_eq ..]
    exact (read_ray pres positive logq signedValid (moveSmall bound) _).2.2.2
  have diff := (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds target.1)).differentiableAt (by simp)
  have moved := (move symmetry.motion).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt angle jet
  have slope : HasDerivAt (fun amp => symmetry.sign * amp - height logq (symmetry.sign * label)) symmetry.sign angle := by
    simpa using (((hasDerivAt_id angle).const_mul symmetry.sign).sub_const (height logq (symmetry.sign * label)))
  exact (diff.hasFDerivAt.comp_hasDerivAt angle moved).unique (slope.congr_of_eventuallyEq eqn)

theorem mean_motion (pres : Presentation param sectionMap height graph) (positive : 0 < param)
    (odd : ∀ logq label, label ∈ labels → height logq (-label) = -height logq label)
    (size : ∀ logq label, label ∈ labels → |height logq label| ≤ 1/2^23)
    (symmetry : RayMotion param sectionMap) (logq : ℝ) {label : ℝ} (valid : label ∈ labels) (rotation : Rotation) :
    weightedMean (radialDrift param) graph.defining (ray param sectionMap logq (symmetry.sign * label)
      (height logq (symmetry.sign * label)) (symmetry.turn rotation)) =
    symmetry.sign * weightedMean (radialDrift param) graph.defining (ray param sectionMap logq label (height logq label) rotation) := by
  let point := ray param sectionMap logq label (height logq label) rotation
  have member : point ∈ graph.carrier := carrier_ray pres positive logq valid ((size _ _ valid).trans_lt (by norm_num)) rotation
  have inside : point ∈ {pos : Point 6 | 0 < pos.1} := BindingLevelPhysicalSamples.strip_positive positive logq
  have signSq : symmetry.sign * symmetry.sign = 1 := by rcases symmetry.polarity with eqn | eqn <;> simp [eqn]
  have law := weightedMean_motion (positive_motion pres positive odd size symmetry) signSq
    (isOpen_lt continuous_const continuous_fst) inside member (radialDrift param)
  have heightEq : height logq (symmetry.sign * label) = symmetry.sign * height logq label := by
    rcases symmetry.polarity with eqn | eqn <;> simp [eqn,odd _ _ valid]
  rw [show move symmetry.motion point = _ from symmetry.ray_eq ..,← heightEq] at law
  exact law

end Cartan.FoldedPositiveSheetMeanMotions
