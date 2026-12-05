import Cartan.Lib.BindingLevelRayDifferential
import Cartan.Lib.DefiningCylinderLiftMean
import Cartan.Lib.FoldedDefiningMeridianRays
import Cartan.Lib.FoldedEndpointPrincipalMeridian
import Cartan.Lib.FoldedEndpointOrbitTangents
import Cartan.Lib.FoldedOrbitSymmetries

noncomputable section

open Set Filter Topology Function
open scoped InnerProductSpace ContDiff

namespace Cartan.FoldedPrescribedRegularSamples

open Folded FoldedCenterPreparation SharpContinuation AngularCylinder Round FoldedCoreSlab
open FoldedSharpLevelCoordinates BindingLevelRayDifferential DefiningCylinderLiftMean CylinderSlabPackedTrace

attribute [local irreducible] roundSection sectionSlice sectionBeta parallelSlice

theorem signed_label {label : ℝ} (inside : label ∈ Ioo (0 : ℝ) (Real.pi/6)) : label ∈ labels :=
  ⟨by linarith only [inside.1, Real.pi_pos],inside.2.le⟩

theorem packed_graph {moving : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube moving param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection moving rows))
    {height : Field ℝ} {graph : LevelGraph 6} (pres : Presentation param (roundSection moving rows) height graph)
    {time label : ℝ} (valid : label ∈ labels) (small : |height time label| < 1/2^22) (rotation : FoldedBindingDisk.Rotation) :
    let pos := ray param (roundSection moving rows) time label (height time label) rotation
    pack pos ∈ Cylinder.levels (region graph) (defining graph) := by
  intro pos
  let sectionMap := roundSection moving rows
  let clock := timeAt param time
  have clockPos : 0 < clock := (FoldedSlabCenterLocation.weights positive time).1
  have clockEq : |clock| = stripTime param (Real.exp time) := abs_of_pos clockPos
  obtain ⟨mem,unit,_,reads⟩ := pres.on_ray time label valid _ small rotation clock clockEq
  have shiftUnit : ‖orbitRay sectionMap rotation time label (height time label + Real.pi/2)‖ = 1 := by
    rw [orbit_eq,LinearIsometry.norm_map]
    exact FoldedEndpointAngularFrame.parallel_unit tube regular buffer time valid _
  have nonzero := (at_ray pres time valid small rotation clockEq shiftUnit).2
  apply pack_level (pos := pos) ⟨mem,unit,reads.trans (sub_self _)⟩ clockPos
  intro zero
  change length (grad graph.defining pos) ≠ 0 at nonzero
  simp [zero,length,pairing] at nonzero

theorem graph_orbits {dim : ℕ} {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) {height : Field ℝ} {graph : LevelGraph 6}
    (pres : Presentation param (roundSection moving rows) height graph) (gate : ClosedJet param (roundSection moving rows) height)
    (site : ℝ × ℝ) (inside : interior site.1 site.2) :
    FoldedEndpointOrbitTangents.ContainsOrbit (lifted dim graph)
      (uncurry (physicalAngularGraph param (roundSection moving rows) height) site) := by
  let sectionMap := roundSection moving rows
  let time := FoldedEndpointRadialWeights.logRadius (sectionMap site.1 site.2 2)
  have valid := signed_label inside.2
  intro dir unit rotation
  let pos := ray param sectionMap time site.2 (height time site.2) rotation
  have coords := FoldedLogMeridianModel.sample_eq positive tube buffer height inside.1 valid
  change physicalAngularGraph param sectionMap height site.1 site.2 = FoldedLogMeridianModel.model param sectionMap height time site.2 at coords
  change act rotation 1 (meridianPoint dir (physicalAngularGraph param sectionMap height site.1 site.2)) ∈ _
  rw [coords,FoldedDefiningMeridianRays.graph_location positive]
  have small := (gate.1 time site.2 valid).trans_lt (by norm_num : (1/2^23 : ℝ) < 1/2^22)
  refine ⟨pack pos,packed_graph positive tube regular buffer pres valid small rotation,dir,unit,?_⟩
  simp only [pack,Cylinder.axial_appendReal,Cylinder.horizontal_appendReal,pos]

theorem sample_location {dim : ℕ} {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (buffer : SectionBuffer (roundSection moving rows))
    (height : Field ℝ) (time : ℝ) {label : ℝ} (valid : label ∈ labels) (dir : Vec dim) :
    let sectionMap := roundSection moving rows
    let pos := ray param sectionMap time label (height time label) 1
    meridianPoint dir (physicalAngularGraph param sectionMap height (sectionBeta sectionMap time label) label) =
      Cylinder.location pos.1 pos.2 dir := by
  intro sectionMap pos
  rw [← (FoldedLogMeridianModel.model_eq_sample positive tube buffer height time valid).2,
    ← FoldedOrbitSymmetries.act_identity (meridianPoint dir _),FoldedDefiningMeridianRays.graph_location positive]

theorem sample_continuous {param : ℝ} (positive : 0 < param) {sectionMap : Field (Vec 4)}
    {height : Field ℝ} {graph : LevelGraph 6} (pres : Presentation param sectionMap height graph)
    (rotation : FoldedBindingDisk.Rotation) {site : ℝ × ℝ} (inside : site.2 ∈ Ioo (0 : ℝ) (Real.pi/6)) :
    ContinuousAt (fun arg : ℝ × ℝ => ray param sectionMap arg.1 arg.2 (uncurry height arg) rotation) site := by
  have clock := (FoldedLevelRayCalculus.clock_rate positive site.1).continuousAt.comp (x := site) continuousAt_fst
  have chamber := (isOpen_univ.prod isOpen_Ioo).mem_nhds (show site ∈ univ ×ˢ Ioo (0 : ℝ) (Real.pi/6) from ⟨trivial,inside⟩)
  have angular := pres.meridian_regular.continuousOn.continuousAt chamber
  exact clock.prodMk ((meridianEmbedding rotation).continuous.continuousAt.comp angular)

end Cartan.FoldedPrescribedRegularSamples
