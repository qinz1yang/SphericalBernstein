import Cartan.Spec.folded_buffer_meridian_mean_conversion
import Cartan.Lib.DefiningCylinderLiftMean
import Cartan.Lib.FoldedDefiningMeridianRays
import Cartan.Lib.FoldedOrbitSamplePatchMean
import Cartan.Lib.FoldedEulerLocalModel
import Cartan.Lib.FoldedEndpointPrincipalMeridian

noncomputable section

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace

namespace Cartan.Proof

open AngularCylinder Folded FoldedCenterPreparation FoldedCoreSlab SharpContinuation Round
open CylinderSlabPackedTrace DefiningCylinderLiftMean FoldedDefiningMeridianRays

set_option maxHeartbeats 2200000

attribute [local irreducible] roundSection sectionSlice sectionBeta parallelSlice FoldedBindingDisk.rotatedMatrix

private theorem signed_label {label : ℝ} (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) : label ∈ labels :=
  ⟨by linarith only [inside.1,Real.pi_pos],inside.2.le⟩

private theorem packed_sample {param : ℝ} (positive : 0 < param) {sectionMap : Field (Vec 4)}
    {height : Field ℝ} {graph : LevelGraph 6} (model : Presents param sectionMap height graph)
    {time label : ℝ} (band : Real.exp time ∈ Ioo (1/4 : ℝ) 13) (valid : label ∈ labels)
    (small : |height time label| < 1 / 2 ^ 22) (rotation : FoldedBindingDisk.Rotation) :
    pack (ray param sectionMap time label (height time label) rotation) ∈ Cylinder.levels (region graph) (defining graph) := by
  obtain ⟨member,unit,_,reads⟩ := model.rays time band label valid _ small rotation
  apply pack_level ⟨member,unit,reads.trans (sub_self _)⟩ (FoldedSlabCenterLocation.weights positive time).1
  exact gradient_ne model band valid small rotation

private theorem graph_orbit {dim : ℕ} {param : ℝ} (positive : 0 < param) {moving : MovingData}
    (tube : BufferedTube moving param) {rows : BandRows} (buffer : SectionBuffer (roundSection moving rows))
    {height : Field ℝ} {graph : LevelGraph 6} (model : Presents param (roundSection moving rows) height graph)
    {site : ℝ × ℝ} (inside : interior site.1 site.2)
    (band : Real.exp (FoldedEndpointGraphChart.coordinates (roundSection moving rows) site).1 ∈ Ioo (1/4 : ℝ) 13)
    (small : |uncurry height (FoldedEndpointGraphChart.coordinates (roundSection moving rows) site)| < 1/2^22) :
    FoldedEndpointOrbitTangents.ContainsOrbit (lifted dim graph)
      (uncurry (physicalAngularGraph param (roundSection moving rows) height) site) := by
  let sectionMap := roundSection moving rows
  let time := (FoldedEndpointGraphChart.coordinates sectionMap site).1
  have valid := signed_label inside.2
  intro dir unit rotation
  let pos := ray param sectionMap time site.2 (height time site.2) rotation
  have coords := FoldedLogMeridianModel.sample_eq positive tube buffer height inside.1 valid
  change physicalAngularGraph param sectionMap height site.1 site.2 = FoldedLogMeridianModel.model param sectionMap height time site.2 at coords
  change act rotation 1 (meridianPoint dir (physicalAngularGraph param sectionMap height site.1 site.2)) ∈ _
  rw [coords,graph_location positive]
  refine ⟨pack pos,packed_sample positive model band valid small rotation,dir,unit,?_⟩
  simp only [pack,Cylinder.axial_appendReal,Cylinder.horizontal_appendReal,pos]

private theorem mean_at_graph {size : ℕ} (large : 2 ≤ size+1) {moving : MovingData} {rows : BandRows}
    (param : ℝ) (paramEq : param = parameter (size+1)) (positive : 0 < param) (tube : BufferedTube moving param)
    (regularRows : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection moving rows))
    {height : Field ℝ} (smooth : ChamberSmooth height) {graph : LevelGraph 6}
    (model : Presents param (roundSection moving rows) height graph) (time label : ℝ)
    (band : Real.exp time ∈ Ioo (1/4 : ℝ) 13) (hl : label ∈ Ioo (0 : ℝ) (Real.pi/6))
    (small : |height time label| ≤ 1/2^23) :
    let sectionMap := roundSection moving rows
    let pos := ray param sectionMap time label (height time label) 1
    |weightedMean (radialDrift param) graph.defining pos| =
      |FoldedContactNormalVariation.parallelWeight param sectionMap time label 0 *
        FoldedContactNormalVariation.graphTrace (size+1) sectionMap height time label| := by
  intro sectionMap pos
  let beta := sectionBeta sectionMap time label
  let site : ℝ × ℝ := (beta,label)
  let coord := FoldedEndpointGraphChart.coordinates sectionMap
  let physical := physicalAngularGraph param sectionMap height
  let dir := axis (0 : Fin (size+1))
  have dirUnit : ‖dir‖ = 1 := by simp [dir,axis]
  have valid := signed_label hl
  obtain ⟨betaIn,entryPos,level⟩ := FoldedSquareInverse.sectionBeta_facts buffer time valid
  have inside : interior site.1 site.2 := ⟨betaIn,hl⟩
  have coordEq : coord site = (time,label) := Prod.ext (FoldedLogMeridianModel.log_of_level entryPos level) rfl
  have coordCont : ContinuousAt coord site :=
    (FoldedEndpointGraphChart.chart_smooth positive tube regularRows buffer (site := site) inside.1 valid 0).1.continuousAt
  have coordLimit : Tendsto coord (𝓝 site) (𝓝 (time,label)) := coordEq ▸ coordCont.tendsto
  have nearDomain : (univ ×ˢ Ioo (0 : ℝ) (Real.pi/6)) ∈ 𝓝 (time,label) :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial,hl⟩
  have short : |height time label| < 1 / 2^22 := small.trans_lt (by norm_num)
  obtain ⟨clip,clipSmooth,clipBound,agree⟩ := FoldedEulerLocalModel.bounded_germ smooth (site := (time,label)) ⟨trivial,hl⟩ small
  let clipped := physicalAngularGraph param sectionMap clip
  have germSite : ∀ᶠ arg : ℝ × ℝ in 𝓝 site, interior arg.1 arg.2 := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside
  have same : uncurry physical =ᶠ[𝓝 site] uncurry clipped := by
    filter_upwards [germSite,coordLimit.eventually agree] with arg ha sameHeight
    have dataAt := FoldedEndpointGraphChart.sample_data tube regularRows buffer arg ha.1 (signed_label ha.2)
    rw [show uncurry physical arg = _ from FoldedEndpointGraphChart.graph_sample sectionMap height arg positive dataAt.1 dataAt.2.1,
      show uncurry clipped arg = _ from FoldedEndpointGraphChart.graph_sample sectionMap clip arg positive dataAt.1 dataAt.2.1]
    exact congrArg (fun value => FoldedEndpointGraphChart.tubeChart param sectionMap (arg,value)) sameHeight
  have packed : pack pos ∈ Cylinder.levels (region graph) (defining graph) := packed_sample positive model band valid short 1
  let target := Cylinder.liftAt (pack pos) dir
  have inLift : target ∈ lifted (size+1) graph := ⟨pack pos,packed,dir,dirUnit,rfl⟩
  obtain ⟨patch,atPoint⟩ := (patches (size+1) large graph).2 target inLift
  have sampleEq := (FoldedLogMeridianModel.model_eq_sample positive tube buffer height time valid).2
  have targetEq : meridianPoint dir (uncurry clipped site) = target := by
    rw [← same.self_of_nhds]
    change meridianPoint dir (physicalAngularGraph param sectionMap height beta label) = _
    rw [← sampleEq, ← FoldedOrbitSymmetries.act_identity (meridianPoint dir _),graph_location positive]
    simp only [target,Cylinder.liftAt,pack,Cylinder.axial_appendReal,Cylinder.horizontal_appendReal,pos,sectionMap]
  have radialNear : ∀ᶠ arg : ℝ × ℝ in 𝓝 (time,label), Real.exp arg.1 ∈ Ioo (1/4 : ℝ) 13 :=
    (Real.continuous_exp.comp continuous_fst).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds band)
  have smallNear : ∀ᶠ arg in 𝓝 (time,label), |uncurry height arg| < 1 / 2^22 :=
    (smooth.contDiffAt nearDomain).continuousAt.abs.eventually_lt continuousAt_const short
  have localOrbit : ∀ᶠ arg in 𝓝 site, FoldedEndpointOrbitTangents.ContainsOrbit (lifted (size+1) graph) (uncurry clipped arg) := by
    filter_upwards [germSite,coordLimit.eventually radialNear,coordLimit.eventually smallNear,same] with arg ha hb hh he
    rw [← he]; exact graph_orbit positive tube buffer model ha hb hh
  have bound (xx zz : ℝ) (_ : zz ∈ labels) := clipBound xx zz
  obtain ⟨diff,rank⟩ := FoldedEndpointPrincipalMeridian.immersed_graph positive tube regularRows buffer clipSmooth bound (site := site) inside
  have reg := FoldedEndpointPrincipalMeridian.regular positive tube regularRows buffer clipSmooth bound
  have unitNear : ∀ᶠ arg in 𝓝 site, ‖uncurry clipped arg‖ = 1 := germSite.mono fun arg ha => (reg arg.1 arg.2 ha).2.1
  obtain ⟨_,_,_,axisPos,gaps⟩ := reg site.1 site.2 inside
  obtain ⟨normal,hn,meanEq⟩ := FoldedOrbitSamplePatchMean.local_patch_mean (size := size) (surface := lifted (size+1) graph) (physical := clipped) inside
    (diff.of_le (by simp)) rank unitNear axisPos gaps LinearIsometry.id localOrbit (targetEq.symm ▸ atPoint)
  have conversion := weighted_mean (size+1) large packed dirUnit atPoint hn
  rw [unpack_pack,meanEq,← FoldedOrbitSamplePatchMean.geometry_germ same] at conversion
  have driftEq : radialDrift param pos.1 = Cylinder.drift (size+1) pos.1 :=
    paramEq ▸ FoldedSlabCenterLocation.drift_eq _ large (FoldedSlabCenterLocation.weights positive time).1
  have clockEq : axial (pack pos) = pos.1 := Cylinder.axial_appendReal ..
  have meanDrift : weightedMean (radialDrift param) graph.defining pos = weightedMean (Cylinder.drift (size+1)) graph.defining pos := by
    simp only [weightedMean,driftEq]
  rw [meanDrift,zero_weight positive tube buffer time label valid]
  rw [clockEq,show pos.1 = timeAt param time from rfl] at conversion
  simpa only [physical,site,beta,FoldedContactNormalVariation.graphTrace,← paramEq] using conversion

theorem folded_buffer_meridian_mean_conversion : Cartan.Spec.folded_buffer_meridian_mean_conversion := by
  intro moving dim dimension
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube rows cap sectionMap buffer height smooth graph model time radial label inside small
    have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < size+1 by omega)))
    exact mean_at_graph (by omega) param rfl positive tube (fun band => (cap band).1) buffer smooth model time label
      ⟨lt_of_lt_of_le (by norm_num) radial.1,lt_of_le_of_lt radial.2 (by norm_num)⟩ inside small

end Cartan.Proof
