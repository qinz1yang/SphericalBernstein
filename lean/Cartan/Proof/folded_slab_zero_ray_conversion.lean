import Cartan.Spec.folded_slab_zero_ray_conversion
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Lib.CylinderSlabLiftMean
import Cartan.Lib.FoldedOrbitSamplePatchMean
import Cartan.Lib.FoldedSlabCenterGradient
import Cartan.Lib.FoldedSlabCenterLocation
import Cartan.Lib.FoldedEndpointPrincipalMeridian
import Cartan.Lib.FoldedSeedMeridian

noncomputable section

open Set Function Filter Topology
open scoped InnerProductSpace ContDiff

set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

namespace Cartan.Proof

open Folded FoldedCoreSlab FoldedCenterPreparation AngularCylinder SharpContinuation
open CylinderSlabPackedTrace CylinderSlabLiftMean FoldedSlabCenterLocation
open FoldedSlabTraceCoordinates Round

attribute [local irreducible] roundSection sectionSlice sectionBeta parallelSlice FoldedBindingDisk.rotatedMatrix

private theorem slab_label {label : ℝ} (hl : label ∈ Ioo (0 : ℝ) (Real.pi/6)) : label ∈ labels :=
  ⟨by linarith [hl.1, Real.pi_pos],hl.2.le⟩

private theorem center_in_lift {dim : ℕ} {moving : MovingData} {rows : BandRows} {param : ℝ}
    (positive : 0 < param) (tube : BufferedTube moving param) (buffer : SectionBuffer (roundSection moving rows))
    {height : Field ℝ} {graph : LevelGraph 6} (model : Presents param (roundSection moving rows) height graph)
    {site : ℝ × ℝ} (inside : interior site.1 site.2)
    (band : Real.exp (FoldedEndpointGraphChart.coordinates (roundSection moving rows) site).1 ∈ Ioo (1/4 : ℝ) 13) :
    FoldedEndpointOrbitTangents.ContainsOrbit (surface dim graph) (physicalAngularGraph param (roundSection moving rows) 0 site.1 site.2) := by
  let sectionMap := roundSection moving rows
  let time := (FoldedEndpointGraphChart.coordinates sectionMap site).1
  have valid := slab_label inside.2
  intro dir unit rotation
  let pos := ray param sectionMap time site.2 0 rotation
  have coordinates := FoldedLogMeridianModel.sample_eq positive tube buffer (0 : Field ℝ) inside.1 valid
  change physicalAngularGraph param sectionMap 0 site.1 site.2 = FoldedLogMeridianModel.model param sectionMap 0 time site.2 at coordinates
  rw [coordinates,model_location positive]
  obtain ⟨member,sphere,zero,_⟩ := model.rays time band site.2 valid 0 (by norm_num) rotation
  change pos ∈ graph.tube at member
  change ‖pos.2‖ = 1 at sphere
  change graph.distance pos = 0 at zero
  have clockPositive : 0 < pos.1 := (weights positive time).1
  have packed : pack pos ∈ Cylinder.levels (domain graph) (equation graph) := @CylinderSlabLiftMean.pack_mem graph pos member clockPositive sphere zero
  refine ⟨pack pos,packed,dir,unit,?_⟩
  simp only [pack,Cylinder.axial_appendReal,Cylinder.horizontal_appendReal,pos]

private theorem center_ray_at {size : ℕ} (large : 2 ≤ size+1) {moving : MovingData} {rows : BandRows}
    (param : ℝ) (paramEq : param = parameter (size+1)) (positive : 0 < param) (tube : BufferedTube moving param)
    (smoothRows : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection moving rows))
    {height : Field ℝ} {graph : LevelGraph 6} (model : Presents param (roundSection moving rows) height graph)
    (time label : ℝ) (band : Real.exp time ∈ Ioo (1/4 : ℝ) 13) (hl : label ∈ Ioo (0 : ℝ) (Real.pi/6))
    (rotation : FoldedBindingDisk.Rotation) :
    |rayTrace param (roundSection moving rows) graph time label 0 rotation| =
      |weightedCenter (size+1) param (roundSection moving rows) time label| := by
  let sectionMap := roundSection moving rows
  let points := sectionSlice sectionMap
  let pos := ray param sectionMap time label 0 rotation
  let beta := sectionBeta sectionMap time label
  let site : ℝ × ℝ := (beta,label)
  let physical := physicalAngularGraph param sectionMap 0
  let center := dilatedSection param sectionMap
  let dir := axis (0 : Fin (size+1))
  let motion := Polar.actLinearIsometry (dim := size+1) rotation 1
  have dirUnit : ‖dir‖ = 1 := by simp [dir,axis]
  have valid := slab_label hl
  obtain ⟨betaIn,entryPos,level⟩ := FoldedSquareInverse.sectionBeta_facts buffer time valid
  have inside : interior site.1 site.2 := ⟨betaIn,hl⟩
  have clockPos : 0 < pos.1 := (weights positive time).1
  obtain ⟨member,sphere,zero,_⟩ := model.rays time band label valid 0 (by norm_num) rotation
  change pos ∈ graph.tube at member
  change ‖pos.2‖ = 1 at sphere
  change graph.distance pos = 0 at zero
  have packed : pack pos ∈ Cylinder.levels (domain graph) (equation graph) := @CylinderSlabLiftMean.pack_mem graph pos member clockPos sphere zero
  let target := Cylinder.liftAt (pack pos) dir
  have inLift : target ∈ surface (size+1) graph := ⟨pack pos,packed,dir,dirUnit,rfl⟩
  obtain ⟨patch,atPoint⟩ := (patches (size+1) large graph).2 target inLift
  have sampleEq := (FoldedLogMeridianModel.model_eq_sample positive tube buffer (0 : Field ℝ) time valid).2
  have targetEq : motion (meridianPoint dir (uncurry physical site)) = target := by
    change act rotation 1 (meridianPoint dir (physicalAngularGraph param sectionMap 0 beta label)) = _
    rw [← sampleEq,model_location positive]
    simp only [target,Cylinder.liftAt,pack,Cylinder.axial_appendReal,Cylinder.horizontal_appendReal,pos,sectionMap]
  have germSite : ∀ᶠ arg : ℝ × ℝ in 𝓝 site, interior arg.1 arg.2 := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside
  have same : uncurry physical =ᶠ[𝓝 site] uncurry center := germSite.mono fun arg harg =>
    FoldedSeedMeridian.zero_graph_eq positive buffer harg.1 (slab_label harg.2)
      (FoldedMeridianUndilation.roundSection_unit moving rows tube (slab_label harg.2))
  have chartSmooth := (FoldedEndpointGraphChart.chart_smooth positive tube smoothRows buffer (site := site) inside.1 valid 0).1
  have coordEq : (FoldedEndpointGraphChart.coordinates sectionMap site).1 = time :=
    FoldedLogMeridianModel.log_of_level entryPos level
  have expCont : ContinuousAt (fun arg => Real.exp (FoldedEndpointGraphChart.coordinates sectionMap arg).1) site :=
    Real.continuous_exp.continuousAt.comp chartSmooth.continuousAt.fst
  have nearBand : ∀ᶠ arg in 𝓝 site, Real.exp (FoldedEndpointGraphChart.coordinates sectionMap arg).1 ∈ Ioo (1/4 : ℝ) 13 :=
    expCont.eventually_mem (isOpen_Ioo.mem_nhds (by simpa only [coordEq] using band))
  have localOrbit : ∀ᶠ arg in 𝓝 site, FoldedEndpointOrbitTangents.ContainsOrbit (motion ⁻¹' surface (size+1) graph) (uncurry physical arg) := by
    filter_upwards [germSite,nearBand] with arg interiorArg radialArg
    intro vector unit turn
    change act rotation 1 (act turn 1 (meridianPoint vector (uncurry physical arg))) ∈ surface (size+1) graph
    rw [Polar.act_act,one_mul]
    exact center_in_lift positive tube buffer model interiorArg radialArg vector unit (rotation * turn)
  have smoothHeight : ChamberSmooth (0 : Field ℝ) := contDiffOn_const
  have smallHeight : ∀ clock ang, ang ∈ labels → |(0 : Field ℝ) clock ang| ≤ 1/2^18 := by intros; norm_num
  obtain ⟨diff,rank⟩ := FoldedEndpointPrincipalMeridian.immersed_graph positive tube smoothRows buffer smoothHeight smallHeight (site := site) inside
  have regular := FoldedEndpointPrincipalMeridian.regular positive tube smoothRows buffer smoothHeight smallHeight
  have unitNear : ∀ᶠ arg in 𝓝 site, ‖uncurry physical arg‖ = 1 := germSite.mono fun arg good => (regular arg.1 arg.2 good).2.1
  obtain ⟨_,_,_,axisPos,gaps⟩ := regular site.1 site.2 inside
  obtain ⟨normal,unitNormalAt,meanEq⟩ := FoldedOrbitSamplePatchMean.local_patch_mean (physical := physical)
    inside (diff.of_le (by simp)) rank unitNear axisPos gaps motion localOrbit (targetEq.symm ▸ atPoint)
  have conversion := absolute_mean (size+1) large packed dirUnit atPoint unitNormalAt
  rw [unpack_pack,meanEq,FoldedOrbitSamplePatchMean.geometry_germ same] at conversion
  have driftEq : radialDrift param pos.1 = Cylinder.drift (size+1) pos.1 := paramEq ▸ drift_eq _ large clockPos
  have first : rayTrace param sectionMap graph time label 0 rotation = parallelTrace (Cylinder.drift (size+1)) graph.distance pos := by
    change parallelTrace (radialDrift param) graph.distance pos = _
    simp only [parallelTrace,weightedMean,driftEq]
  have normalUnit := (FoldedEndpointAngularFrame.log_normal tube smoothRows buffer time valid).2.1
  change ‖sliceNormal points time label‖ = 1 at normalUnit
  have magnitude : length (grad graph.distance pos) = √(1 + (measureSlice points param time label).speed ^ 2) := by
    rw [FoldedSlabCenterGradient.gradient positive tube smoothRows buffer model band valid rotation,length]
    change √((-(measureSlice points param time label).speed) * (-(measureSlice points param time label).speed) +
      ⟪CoreSlabOrbitCoordinates.lift rotation false (sliceNormal points time label),CoreSlabOrbitCoordinates.lift rotation false (sliceNormal points time label)⟫_ℝ) = _
    rw [CoreSlabOrbitCoordinates.lift_inner,real_inner_self_eq_norm_sq,normalUnit]
    congr 1; ring
  have radiusEq : Cylinder.warp (axial (pack pos)) = √(1 - (center beta label 2) ^ 2) := by
    rw [pack,Cylinder.axial_appendReal]
    change Cylinder.warp (timeAt param time) = _
    rw [model_radius positive sectionMap time label,sampleEq]
    exact congrArg (fun vec : Vec 4 => √(1 - vec 2 ^ 2)) same.self_of_nhds
  rw [first]
  rw [magnitude,radiusEq] at conversion
  change |parallelTrace (Cylinder.drift (size+1)) graph.distance pos| =
    |√(1 + (measureSlice points param time label).speed ^ 2) * √(1 - (center beta label 2) ^ 2) *
      (physicalGeometry (size+1) center site.1 site.2).trace|
  exact conversion

theorem folded_slab_zero_ray_conversion : Cartan.Spec.folded_slab_zero_ray_conversion := by
  intro moving dim dimension
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube _
    have large : 2 ≤ size+1 := by omega
    have pos : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < size+1 by omega)))
    obtain ⟨cut,small,fine⟩ := cartan_folded_smoothed_slice_buffer moving (size+1) dimension tube
    refine ⟨cut,small,?_⟩
    intro rows force ready sectionMap height graph model time radial label valid rotation
    have buffer := fine rows (fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩) (fun band => (ready.1 band).2.2)
    exact center_ray_at large param rfl pos tube (fun band => (ready.1 band).1) buffer model time label
      ⟨lt_of_lt_of_le (by norm_num) radial.1,lt_of_le_of_lt radial.2 (by norm_num)⟩ valid rotation

end Cartan.Proof
