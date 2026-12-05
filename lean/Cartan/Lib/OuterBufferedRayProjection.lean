import Cartan.Lib.FoldedOuterMeridian
import Cartan.Lib.FoldedAngularRayIsolation
import Cartan.Lib.FoldedSheetOrbitLocalization
import Cartan.Lib.FoldedLiftedGraphSamples
import Cartan.Lib.FoldedPhysicalRayReadout

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Cartan.OuterBufferedRayProjection

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open AngularCylinder
open Folded SharpContinuation FoldedCenterPreparation FoldedDoubledRayAtlas
open FoldedSharpLevelCoordinates FoldedLogMeridianModel FoldedLogOrbitPatches
open FoldedPhysicalRayReadout FoldedSheetOrbitLocalization FoldedOuterMeridian Cylinder

variable {dim : ℕ} {moving : MovingData} {rows : BandRows}
local notation "sectionMap" => roundSection moving rows
local notation "param" => parameter dim

def project (point : Sphere (dim + 5)) := projection dim point.val

theorem norm_partition (point : Sphere (dim + 5)) :
    ‖axialPart dim point.val‖ ^ 2 + pointRadius point ^ 2 = 1 := by
  rw [pointRadius, ← norm_join_sq', join_axialPart_nonaxial', mem_sphere_zero_iff_norm.mp point.property, one_pow]

theorem continuous_projection {point : Sphere (dim + 5)} (pos : 0 < pointRadius point) :
    ContinuousAt project point := by
  have inside : (raw dim point.val).1 < 1 := by
    change ‖axialPart dim point.val‖ < 1
    nlinarith [norm_partition point, sq_pos_of_pos pos, norm_nonneg (axialPart dim point.val)]
  exact (projection_lipschitz inside).continuousAt.comp continuous_subtype_val.continuousAt

theorem model_location (positive : 0 < param) (tube : BufferedTube moving param)
    (buffer : SectionBuffer sectionMap) (height : Field ℝ) (axis : Vec dim)
    (rotation : FoldedBindingDisk.Rotation) (logq : ℝ) {label : ℝ} (valid : label ∈ labels) :
    location (stripTime param (Real.exp logq)) (orbitRay sectionMap rotation logq label (height logq label)) axis =
      act rotation 1 (meridianPoint axis (model param sectionMap height logq label)) := by
  obtain ⟨inside, _, level⟩ := FoldedSquareInverse.sectionBeta_facts buffer logq valid
  rw [(model_eq_sample positive tube buffer height logq valid).2]
  exact FoldedLiftedGraphSamples.meridian_location height positive axis rotation _ label logq
    (FoldedMeridianUndilation.roundSection_unit moving rows tube valid)
    (FoldedEndpointRadialWeights.source_entry buffer inside valid) level

theorem projected_sample (positive : 0 < param) (tube : BufferedTube moving param)
    (buffer : SectionBuffer sectionMap) (height : Field ℝ) {site : ℝ × ℝ} (valid : site.2 ∈ labels)
    {point : Sphere (dim + 5)} (member : point ∈ meridianOrbit dim (uncurry (model param sectionMap height) site)) :
    ∃ rotation, project point = (stripTime param (Real.exp site.1),
      orbitRay sectionMap rotation site.1 site.2 (height site.1 site.2)) := by
  obtain ⟨axis, unit, rotation, placed⟩ := member
  refine ⟨rotation, ?_⟩
  change point.val = act rotation 1 (meridianPoint axis (model param sectionMap height site.1 site.2)) at placed
  rw [project, placed, ← model_location positive tube buffer height axis rotation site.1 valid,
    projection_location unit, abs_of_pos (BindingLevelPhysicalSamples.strip_positive positive _)]

attribute [local irreducible] roundSection orbitRay meridianPoint model FoldedAngularSpliceAssembly.sample

theorem hit_of_projection (positive : 0 < param) (tube : BufferedTube moving param)
    (buffer : SectionBuffer sectionMap) {ray : RayMap} (forward : Forward param sectionMap ray)
    (chart : Coordinates ray) {point : Sphere (dim + 5)} {cut : ℝ} (cutPos : 0 < cut)
    (above : cut < pointRadius point) (away : axialPart dim point.val ≠ 0) (member : project point ∈ chart.tube) :
    ∃ logq ∈ logZone dim cut, ∃ label ∈ labels, ∃ amount : ℝ, |amount| ≤ 1 / 2 ^ 18 ∧
      point ∈ rayOrbit dim sectionMap logq label amount := by
  have inside : pointRadius point ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨cutPos.trans above, ?_⟩
    nlinarith [norm_partition point, sq_pos_of_pos (norm_pos_iff.mpr away), norm_nonneg (Round.nonaxial dim point.val)]
  obtain ⟨⟨time, angle, axis⟩, ⟨timePos, angleUnit, axisUnit, locationEq⟩, _⟩ := location_existsUnique dim point inside
  have projected : project point = (time, angle) := by
    rw [project, ← locationEq, projection_location axisUnit, abs_of_pos timePos]
  rw [projected] at member
  obtain ⟨label, valid, rotation, amount, width, angleEq⟩ := chart.covers (time, angle) member angleUnit
  obtain ⟨logq, clock⟩ := FoldedLiftedGraphSamples.signed_clock positive timePos.ne'
  have rayEq : angle = orbitRay sectionMap rotation logq label amount :=
    angleEq.trans (forward.regular logq label valid rotation time clock amount width)
  let constantHeight : Field ℝ := fun _ _ => amount
  rw [abs_of_pos timePos] at clock
  have onModel : point ∈ meridianOrbit dim (model param sectionMap constantHeight logq label) := by
    refine ⟨axis, axisUnit, rotation, ?_⟩
    exact locationEq.symm.trans ((congrArg₂ (fun t ang => location t ang axis) clock rayEq).trans
      (model_location positive tube buffer constantHeight axis rotation logq valid))
  have radial : pointRadius point = FoldedBindingCollar.radiusAt param logq :=
    orbit_radius («sectionMap» := sectionMap) (height := constantHeight) (site := (logq,label)) positive onModel
  have inZone : logq ∈ logZone dim cut := above.trans_eq radial
  refine ⟨logq, inZone, label, valid, amount, width.le.trans (by norm_num), ?_⟩
  change point ∈ meridianOrbit dim (FoldedAngularSpliceAssembly.sample param sectionMap logq label (constantHeight logq label))
  rwa [FoldedAngularRayIsolation.sample_model positive tube buffer valid constantHeight]

end Cartan.OuterBufferedRayProjection
