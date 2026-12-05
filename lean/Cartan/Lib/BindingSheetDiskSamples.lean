import Cartan.Lib.BindingSheetRadiusHeight
import Cartan.Lib.FoldedLiftedGraphSamples
import Cartan.Lib.BindingGateMatrixDisk
import Cartan.Lib.BindingLevelRayDifferential
import Cartan.Lib.CylinderLocationCoordinates

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.BindingSheetDiskSamples

open Folded FoldedCenterPreparation SharpContinuation FoldedBindingCollar AngularCylinder
open FoldedBindingDisk (Rotation)
open FoldedEndpointRadialWeights (source_entry logRadius)
open BindingSheetRadiusHeight (logAt logAt_radius radius_logAt)
open FoldedBindingScalarReadout (capPoint)

def block (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (radial label : ℝ)
    (rotation : Rotation) : Vec 6 :=
  radial • FoldedSharpLevelCoordinates.orbitRay sectionMap rotation (logAt param radial) label (height (logAt param radial) label)

theorem block_norm {moving : MovingData} {param : ℝ} (tube : BufferedTube moving param) {rows : BandRows}
    (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection moving rows))
    (height : Field ℝ) {radial label : ℝ} (nonneg : 0 ≤ radial) (valid : label ∈ labels) (rotation : Rotation) :
    ‖block param (roundSection moving rows) height radial label rotation‖ = radial := by
  rw [block, norm_smul, Real.norm_eq_abs, abs_of_nonneg nonneg, BindingLevelRayDifferential.orbit_eq,
    LinearIsometry.norm_map, FoldedEndpointAngularFrame.parallel_unit tube regular buffer _ valid, mul_one]

private theorem sample_eq {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) (height : Field ℝ) {beta label time : ℝ}
    (inside : beta ∈ Ioo 0 (Real.pi/2)) (valid : label ∈ labels)
    (level : (roundSection moving rows beta label 2)^2 = FoldedSlice.targetLevel time)
    {dim : ℕ} (axis : Vec dim) (rotation : Rotation) :
    act rotation 1 (meridianPoint axis (physicalAngularGraph param (roundSection moving rows) height beta label)) =
      capPoint axis (block param (roundSection moving rows) height (radiusAt param time) label rotation) := by
  let clock := stripTime param (Real.exp time)
  have warpEq : Cylinder.warp clock = radiusAt param time := BindingLevelPhysicalSamples.warp_time positive time
  have unitBlock := block_norm tube (fun band => (caps band).1) buffer height
    (BindingCollarRadiusCalculus.radius_pos positive time).le valid rotation
  have frontEq : √(1 - ‖block param (roundSection moving rows) height (radiusAt param time) label rotation‖^2) = Real.tanh clock := by
    rw [unitBlock, ← warpEq, show 1 - Cylinder.warp clock^2 = Real.tanh clock^2 by linarith [Cylinder.warp_sq_add_tanh_sq clock],
      Real.sqrt_sq (Cylinder.tanh_pos_of_time (BindingLevelPhysicalSamples.strip_positive positive time)).le]
  rw [← FoldedLiftedGraphSamples.meridian_location height positive axis rotation beta label time
    (FoldedMeridianUndilation.roundSection_unit moving rows tube valid) (source_entry buffer inside valid) level]
  unfold capPoint
  rw [frontEq, block, logAt_radius positive, ← warpEq]
  rfl

theorem samples_iff {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) (height : Field ℝ) {dim : ℕ} (point : Vec (dim+6)) :
    point ∈ Round.inSpace (FoldedEndpointOrbitClosure.samples dim (physicalAngularGraph param (roundSection moving rows) height)) ↔
      ∃ radial ∈ Ioo (0:ℝ) 1, ∃ label ∈ labels, ∃ rotation : Rotation, ∃ axis : Vec dim, ‖axis‖ = 1 ∧
        point = capPoint axis (block param (roundSection moving rows) height radial label rotation) := by
  constructor
  · rintro ⟨sp, ⟨beta,inside,label,valid,axis,unit,rotation,eqn⟩, rfl⟩
    let entry := roundSection moving rows beta label 2
    let time := logRadius entry
    have value : entry ∈ Ioo 0 1 := source_entry buffer inside valid
    have level : entry ^ 2 = FoldedSlice.targetLevel time := by
      change entry ^ 2 = FoldedSquareInverse.logSquare time
      rw [← FoldedPhysicalParallelCoordinates.timeAxis_sq, FoldedTestPackedPath.axis_log value]
    exact ⟨_, FoldedMeridianSampling.radius_range positive time, label, valid, rotation, axis, unit,
      eqn.trans (sample_eq positive tube caps buffer height inside valid level axis rotation)⟩
  · rintro ⟨radial, rad, label, valid, rotation, axis, unit, rfl⟩
    let time := logAt param radial
    have radEq : radiusAt param time = radial := radius_logAt positive rad
    obtain ⟨inside,_,level⟩ := FoldedSquareInverse.sectionBeta_facts buffer time valid
    have sample := sample_eq positive tube caps buffer height inside valid level axis rotation
    rw [radEq] at sample
    let target := capPoint axis (block param (roundSection moving rows) height radial label rotation)
    have blockSize := block_norm tube (fun band => (caps band).1) buffer height rad.1.le valid rotation
    have square : 0 ≤ 1 - radial^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr rad.2.le) (by linarith [rad.1] : 0 ≤ 1+radial)]
    have targetUnit : ‖target‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [show target = Round.join _ _ from rfl, Cylinder.norm_join_sq', norm_smul, unit, mul_one, Real.norm_eq_abs,
        sq_abs, blockSize, Real.sq_sqrt square]; ring
    let sp : Sphere (dim+5) := ⟨target, mem_sphere_zero_iff_norm.mpr targetUnit⟩
    exact ⟨sp, ⟨_, inside, label, valid, axis, unit, rotation, sample.symm⟩, rfl⟩

end Cartan.BindingSheetDiskSamples
