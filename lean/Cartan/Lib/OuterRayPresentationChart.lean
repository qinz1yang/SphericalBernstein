import Cartan.Lib.FoldedOuterMeridian
import Cartan.Lib.FoldedGateChamberOrientation
import Cartan.Lib.FoldedSignedSpeedRaySymmetry
import Cartan.Lib.SphericalPatchRayPairing

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.OuterRayPresentationChart

open Folded SharpContinuation FoldedCenterPreparation FoldedShortAngularCover FoldedGateNormalChart
open FoldedSignedSpeedRayChart FoldedFocalMeridianCoordinates

variable {data : MovingData} {rows : BandRows} {param : ℝ} {dim : ℕ}

theorem sample_eq_tube (positive : 0 < param) (tube : BufferedTube data param)
    (buffer : SectionBuffer (roundSection data rows)) (time : ℝ) {label : ℝ} (valid : label ∈ labels)
    (amount : ℝ) : FoldedAngularSpliceAssembly.sample param (roundSection data rows) time label amount =
      tubeMap data rows param ((time,label),amount) := by
  let sectionMap := roundSection data rows
  let beta := sectionBeta sectionMap time label
  obtain ⟨hb,pos,level⟩ := FoldedSquareInverse.sectionBeta_facts buffer time valid
  have read := FoldedLogMeridianModel.log_of_level pos level
  let fixed : Field ℝ := fun _ _ => amount
  have equal : FoldedAngularSpliceAssembly.sample param sectionMap time label amount =
      physicalAngularGraph param sectionMap fixed beta label := by
    dsimp only [FoldedAngularSpliceAssembly.sample, FoldedAngularSpliceAssembly.center, physicalAngularGraph,fixed]
    rw [show Real.log (sectionMap beta label 2 / √(1 - sectionMap beta label 2 ^ 2)) = time from read]
  exact equal.trans (((FoldedLogMeridianModel.model_eq_sample positive tube buffer fixed time valid).2).symm.trans
    (model_eq_tube positive tube buffer fixed (time,label) valid))

attribute [local irreducible] roundSection physicalAngularGraph meridianPoint tubeMap

variable {base : Set (Sphere (dim+5))} {height : Field ℝ}

theorem chart_member (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (cap : SmoothCapRows (fittedRows data (parameter dim)) rows) (buffer : SectionBuffer (roundSection data rows))
    (pres : Presentation dim (roundSection data rows) base height) (site : ℝ × ℝ) (valid : site.2 ∈ labels)
    {vector : Vec dim} (unit : ‖vector‖ = 1) :
    chart data rows (parameter dim) vector (graphSite height site) ∈ Round.inSpace base := by
  let point := FoldedTestPackedPath.meridian data rows (parameter dim) height site
  obtain ⟨beta,hb,equal⟩ := FoldedTestPackedPath.sample_beta positive tube buffer height site valid
  have length : ‖meridianPoint vector point‖ = 1 :=
    ((PhysicalGraphPlacement.meridian vector unit).norm_map point).trans
      (FoldedTestPackedPath.meridian_unit positive tube cap buffer height site valid)
  let target : Sphere (dim+5) := ⟨meridianPoint vector point, mem_sphere_zero_iff_norm.mpr length⟩
  have member : target ∈ graphRange dim (roundSection data rows) height := by
    apply subset_closure
    refine ⟨beta,hb,site.2,valid,vector,unit,1,?_⟩
    rw [equal,FoldedOrbitSymmetries.act_identity]
  refine ⟨target,pres.image ▸ member,?_⟩
  change meridianPoint vector point = meridianPoint vector (tubeMap _ _ _ (graphSite height site))
  rw [tube_graphSite]

theorem normal_in_meridian {size : ℕ} {base : Set (Sphere (size+1+5))} {normal}
    (positive : 0 < parameter (size+1)) (tube : BufferedTube data (parameter (size+1)))
    (cap : SmoothCapRows (fittedRows data (parameter (size+1))) rows) (buffer : SectionBuffer (roundSection data rows))
    (pres : Presentation (size+1) (roundSection data rows) base height)
    (surface : SignedHypersurface (size+1) base normal) (time : ℝ) {label : ℝ}
    (inside : label ∈ Ioo (0:ℝ) (Real.pi/6)) :
    let place := FoldedGateChamberOrientation.place size
    let focus := place (tubeMap data rows (parameter (size+1)) ((time,label),height time label))
    ∃ vec : Vec 4, ‖vec‖ = 1 ∧ normal focus = place vec := by
  let param := parameter (size+1)
  let sectionMap := roundSection data rows
  let physical := physicalAngularGraph param sectionMap height
  let place := FoldedGateChamberOrientation.place size
  let beta := sectionBeta sectionMap time label
  let site := (beta,label)
  have large (clock lab : ℝ) (hl : lab ∈ labels) : |height clock lab| ≤ 1/2^18 :=
    (pres.jet.1 clock lab hl).trans (by norm_num)
  have valid : label ∈ labels := ⟨by linarith [inside.1, Real.pi_pos],inside.2.le⟩
  obtain ⟨hb,modelEq⟩ := FoldedLogMeridianModel.model_eq_sample positive tube buffer height time valid
  have here : interior site.1 site.2 := ⟨hb,inside⟩
  have eqn : tubeMap data rows param ((time,label),height time label) = physical beta label :=
    (model_eq_tube positive tube buffer height (time,label) valid).symm.trans modelEq
  have regular := FoldedEndpointPrincipalMeridian.regular positive tube (fun band => (cap band).1) buffer pres.smoothHeight large
  have immersed := FoldedEndpointPrincipalMeridian.immersed_graph positive tube (fun band => (cap band).1) buffer pres.smoothHeight large here
  have contains (arg : ℝ × ℝ) (inter : interior arg.1 arg.2) :
      FoldedEndpointOrbitTangents.ContainsOrbit (Round.inSpace base) (uncurry physical arg) := by
    intro vector unit rotation
    have un := (FoldedGraphTargets.target_norm rotation vector unit (uncurry physical arg)).trans (regular _ _ inter).2.1
    let target : Sphere (size+1+5) := ⟨_,mem_sphere_zero_iff_norm.mpr un⟩
    refine ⟨target,?_,rfl⟩
    rw [← pres.image]
    exact subset_closure ⟨arg.1,inter.1,arg.2,⟨by linarith [inter.2.1,Real.pi_pos],inter.2.2.le⟩,vector,unit,rotation,rfl⟩
  have member : place (uncurry physical site) ∈ Round.inSpace base := by
    change meridianPoint (FoldedGateChamberOrientation.baseAxis size) (uncurry physical site) ∈ _
    simpa only [FoldedOrbitSymmetries.act_identity] using
      contains site here (FoldedGateChamberOrientation.baseAxis size) (FoldedGateChamberOrientation.baseAxis_unit size) 1
  obtain ⟨patch,atPatch⟩ := surface.closed.2.2 _ member
  have near : FoldedGateChamberOrientation.chamber ∈ 𝓝 site := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds here
  have orient := (FoldedPrincipalMeridianMean.trace (physical := physical) here (immersed.1.of_le (by simp)) immersed.2
    (by filter_upwards [near] with arg good using (regular arg.1 arg.2 good).2.1) (regular _ _ here).2.2.2.1
    (regular _ _ here).2.2.2.2 contains atPatch).1
  let vec := compactNormal physical beta label
  have un : ‖vec‖ = 1 := (place.norm_map vec).symm.trans orient.1
  have choice := RoundPatchNormalLine.unit_unique (fun _ hv => RoundVar.norm_of_mem_inSpace hv) atPatch orient (surface.unit.2 _ _ atPatch)
  dsimp only
  rw [eqn]
  rcases choice with same | flip
  · exact ⟨vec,un,same⟩
  · exact ⟨-vec,by simpa using un,flip.trans (place.map_neg vec).symm⟩

theorem factor_continuous {normal} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (cap : SmoothCapRows (fittedRows data (parameter dim)) rows) (buffer : SectionBuffer (roundSection data rows))
    (pres : Presentation dim (roundSection data rows) base height) (surface : SignedHypersurface dim base normal)
    {axis : Vec dim} (unit : ‖axis‖ = 1) (time : ℝ) :
    ContinuousOn (fun label => factor (chart data rows (parameter dim) axis) normal (graphSite height (time,label))) labels := by
  let ray := chart data rows (parameter dim) axis
  let source := fun label => graphSite height (time,label)
  have hc : ContinuousOn source labels := (continuous_const.prodMk continuous_id).continuousOn.prodMk
    (pres.continuousHeight.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hl => ⟨trivial,hl⟩))
  have nc := (SphericalPatchRayPairing.smoothOn_of_smoothAlong surface.closed.2.2 surface.unit.1).continuousOn
  intro label valid
  have sm := chart_smooth positive tube cap buffer unit (source label) valid
  have located : ContinuousWithinAt (fun lab => ray (source lab)) labels label := sm.continuousAt.comp_continuousWithinAt (hc label valid)
  have into : MapsTo (fun lab => ray (source lab)) labels (Round.inSpace base) :=
    fun lab hl => chart_member positive tube cap buffer pres (time,lab) hl unit
  exact ((vertical_smooth sm).continuousAt.comp_continuousWithinAt (hc label valid)).inner
    ((nc _ (into valid)).comp (f := fun lab => ray (source lab)) located into)

end Cartan.OuterRayPresentationChart
