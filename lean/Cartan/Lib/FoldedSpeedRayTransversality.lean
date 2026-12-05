import Cartan.Lib.FoldedGateSpeedTransfer
import Cartan.Lib.SlabMeridianConormal
import Cartan.Lib.RoundFrameTangentProjection

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

set_option maxRecDepth 4500
set_option maxHeartbeats 1400000

namespace Cartan.FoldedSpeedRayTransversality

open Folded SharpContinuation FoldedCenterPreparation FoldedGateNormalChart
open FoldedFocalMeridianCoordinates FoldedLogMeridianModel

attribute [local irreducible] roundSection sectionBeta physicalAngularGraph model tubeMap FoldedTestPackedPath.meridian

abbrev placement (size : ℕ) := PhysicalGraphPlacement.meridian (Round.axis (0 : Fin (size+1)))
  (by simp [Round.axis])

def physicalRay {size : ℕ} (sectionMap : Field (Vec 4)) (site : ℝ × ℝ) (amount : ℝ) :=
  placement size (model (parameter (size+1)) sectionMap (fun _ _ => amount) site.1 site.2)

theorem model_tube {data : MovingData} {rows : BandRows} {param : ℝ} (hp : 0 < param)
    (tube : BufferedTube data param) (buffer : SectionBuffer (roundSection data rows))
    (site : ℝ × ℝ) (hl : site.2 ∈ labels) (height : Field ℝ) :
    model param (roundSection data rows) height site.1 site.2 = tubeMap data rows param (site,uncurry height site) := by
  let sectionMap := roundSection data rows
  let beta := sectionBeta sectionMap site.1 site.2
  obtain ⟨hb,eqn⟩ := model_eq_sample hp tube buffer height site.1 hl
  obtain ⟨_,pos,sq⟩ := FoldedSquareInverse.sectionBeta_facts buffer site.1 hl
  have compare := FoldedTestPackedPath.graph_eq hp tube buffer height hb hl
  dsimp only at compare
  rw [log_of_level pos sq] at compare
  exact eqn.trans (compare.trans (by unfold tubeMap FoldedTestPackedPath.meridian; rfl))

theorem ray_member {size : ℕ} {data : MovingData} {rows : BandRows} {force phase map height}
    (hp : 0 < parameter (size+1)) (tube : BufferedTube data (parameter (size+1)))
    (cap : SmoothCapRows (fittedRows data (parameter (size+1))) rows) (buffer : SectionBuffer (roundSection data rows))
    (sol : Solution (size+1) (roundSection data rows) force phase map height) {site : ℝ × ℝ} (hl : site.2 ∈ labels) :
    physicalRay (size := size) (roundSection data rows) site (uncurry height site) ∈ Round.inSpace (range map) := by
  have inc := contains hp tube cap buffer sol site hl (Round.axis (0 : Fin (size+1))) (by simp [Round.axis]) 1
  rw [FoldedOrbitSymmetries.act_identity] at inc
  unfold physicalRay
  rw [model_tube hp tube buffer site hl]
  change meridianPoint _ (tubeMap _ _ _ (site, uncurry height site)) ∈ _
  unfold tubeMap logInput
  unfold FoldedTestPackedPath.meridian FoldedTestPackedPath.input at inc
  exact inc

theorem conormal_detects {dim : ℕ} {surface : Set (Sphere (dim+1))} {point velocity normal : Vec (dim+2)}
    {patch : Round.Patch dim (dim+2)} (chart : patch.At (Round.inSpace surface) point)
    (unit : Round.NormalAt patch normal) (radial : ⟪velocity,point⟫_ℝ = 0)
    {equation : Vec (dim+2) → ℝ} (diff : DifferentiableAt ℝ equation point)
    (vanishes : ∀ᶠ vec in 𝓝 point, vec ∈ Round.inSpace surface → equation vec = 0)
    (transverse : fderiv ℝ equation point velocity ≠ 0) : ⟪velocity,normal⟫_ℝ ≠ 0 := by
  intro perpendicular
  apply transverse
  have chartD := chart.smoothAt.differentiableAt (by simp)
  have sphere := chart.locally_mem.mono fun _ hit => RoundVar.norm_of_mem_inSpace hit
  have proj := FrameTangentProjection.tangentPart_eq (patch.chart patch.base) normal velocity
    (PatchCoordinates.frame_independent chart) (by rw [real_inner_self_eq_norm_sq, sphere.self_of_nhds]; norm_num)
    (by rw [real_inner_self_eq_norm_sq,unit.1]; norm_num) unit.2.1
    (fun idx => Round.tangent_orthogonal_to_radius chartD sphere (Round.axis idx)) unit.2.2
  simp only [FrameTangentProjection.project, chart.1, radial, perpendicular, zero_smul, sub_zero] at proj
  have chain := diff.hasFDerivAt
  rw [← chart.1] at chain
  have germ : equation ∘ patch.chart =ᶠ[𝓝 patch.base] fun _ => 0 :=
    chart.locally_mem.mp ((chart.1 ▸ chartD.continuousAt.tendsto : Tendsto patch.chart (𝓝 patch.base) (𝓝 point)).eventually vanishes)
  have zero := ((chain.comp patch.base chartD.hasFDerivAt).congr_of_eventuallyEq germ.symm).fderiv
  rw [fderiv_fun_const] at zero
  have frameZero (idx : Fin dim) : fderiv ℝ equation point (Round.first patch.chart patch.base idx) = 0 := by
    simpa only [chart.1,ContinuousLinearMap.comp_apply,Pi.zero_apply,zero_apply,Round.first] using
      congrArg (fun op : Vec dim →L[ℝ] ℝ => op (Round.axis idx)) zero.symm
  rw [← proj, Round.tangentPart, map_sum]
  simp only [map_smul, frameZero, smul_zero, Finset.sum_const_zero]

theorem positive_coefficient {size : ℕ} {data : MovingData} {rows : BandRows} {force phase map height}
    (hp : 0 < parameter (size+1)) (tube : BufferedTube data (parameter (size+1)))
    (cap : SmoothCapRows (fittedRows data (parameter (size+1))) rows) (buffer : SectionBuffer (roundSection data rows))
    (sol : Solution (size+1) (roundSection data rows) force phase map height)
    (gate : ClosedJet (parameter (size+1)) (roundSection data rows) height) {normal}
    (signed : SignedHypersurface (size+1) (range map) normal) (time : ℝ) {label : ℝ}
    (hl : label ∈ Icc 0 (Real.pi/6)) :
    let ray := physicalRay (size := size) (roundSection data rows) (time,label)
    ⟪deriv ray (height time label), normal (ray (height time label))⟫_ℝ ≠ 0 := by
  let site := (time,label)
  let amount := height time label
  let chart := tubeMap data rows (parameter (size+1))
  let curve := fun val => placement size (chart (site,val))
  have valid : label ∈ labels := ⟨by linarith [hl.1,Real.pi_pos],hl.2⟩
  have eqn : physicalRay (size := size) (roundSection data rows) site = curve :=
    funext fun val => congrArg (placement size) (model_tube hp tube buffer site valid (fun _ _ => val))
  change ⟪deriv (physicalRay (size := size) _ site) amount, normal (physicalRay (size := size) _ site amount)⟫_ℝ ≠ 0
  rw [eqn]
  have src := ((placement size).toContinuousLinearMap.contDiff.contDiffAt.comp (site,amount) (tube_smooth hp tube cap buffer (site,amount) valid))
  let lift := fun val : ℝ => (site,val)
  have line : HasDerivAt lift (0,1) amount := (hasDerivAt_const amount site).prodMk (hasDerivAt_id amount)
  have curveD := (src.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt amount line
  have member : curve amount ∈ Round.inSpace (range map) := eqn ▸ ray_member hp tube cap buffer sol (site := site) valid
  obtain ⟨patch,here⟩ := signed.closed.2.2 _ member
  obtain ⟨equation,smooth,zero,transverse⟩ := SlabMeridianConormal.transverse_equation hp tube cap buffer sol gate time hl
  have ed : DifferentiableAt ℝ equation (curve amount) := smooth.differentiableAt (by simp)
  apply conormal_detects here (signed.unit.2 _ _ here) _ ed zero
  · change fderiv ℝ equation (curve amount) (deriv curve amount) ≠ 0
    change HasDerivAt curve _ amount at curveD
    rw [curveD.deriv]
    change fderiv ℝ (equation ∘ ((placement size).toContinuousLinearMap ∘ chart)) (site,amount) (0,1) ≠ 0 at transverse
    rwa [fderiv_comp (site,amount) ed (src.differentiableAt (by simp))] at transverse
  · have unitRay : ∀ val, ‖curve val‖ = 1 := fun val => ((placement size).norm_map _).trans
      (by simpa only [chart,tubeMap,logInput,comp_apply,FoldedTestPackedPath.meridian,FoldedTestPackedPath.input,uncurry] using FoldedTestPackedPath.meridian_unit hp tube cap buffer (fun _ _ => val) site valid)
    have same : (fun val => ⟪curve val,curve val⟫_ℝ) = fun _ => (1:ℝ) :=
      funext fun val => by rw [real_inner_self_eq_norm_sq, unitRay]; norm_num
    change HasDerivAt curve _ amount at curveD
    have pair := (curveD.inner ℝ curveD).deriv
    rw [same,deriv_const,real_inner_comm (curve amount)] at pair
    change ⟪deriv curve amount, curve amount⟫_ℝ = 0
    rw [real_inner_comm,curveD.deriv]; linarith only [pair]

end Cartan.FoldedSpeedRayTransversality
