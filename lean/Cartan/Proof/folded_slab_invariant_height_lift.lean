import Cartan.Spec.folded_slab_invariant_height_lift
import Cartan.Lib.SlabRayPhysicalHeight

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

set_option maxHeartbeats 1700000
set_option maxRecDepth 4200

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedSlabRayCoordinates SlabOrbitLabelReader
  FoldedFocalMeridianCoordinates SlabRayPhysicalHeight

private theorem vertical_deriv {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {equation : Space × ℝ → ℝ} {site : Space} {offset : ℝ} (smooth : ContDiffAt ℝ ∞ equation (site,offset)) :
    deriv (fun amount => equation (site,amount)) offset = fderiv ℝ equation (site,offset) (0,1) :=
  ((smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt offset
    ((hasDerivAt_const offset site).prodMk (hasDerivAt_id offset))).deriv

private theorem smooth_scalar_height {site : Base} {height : Base → ℝ} {equation : Source → ℝ}
    (smooth : ContDiffAt ℝ ∞ equation (site,height site)) (cont : ContinuousAt height site)
    (level : ∀ᶠ point in 𝓝 site, equation (point,height point) = equation (site,height site))
    (vertical : deriv (fun amount => equation (site,amount)) (height site) ≠ 0) : ContDiffAt ℝ ∞ height site := by
  let partialMap := fderiv ℝ equation (site,height site) ∘L ContinuousLinearMap.inr ℝ Base ℝ
  have along : HasFDerivAt (fun amount => equation (site,amount)) partialMap (height site) :=
    (smooth.differentiableAt (by simp)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right ..)
  have invertible : partialMap.IsInvertible :=
    ⟨_, (along.differentiableAt.hasDerivAt.hasFDerivAt_equiv vertical).unique along⟩
  have graphCont : ContinuousAt (fun point => (point,height point)) site := continuousAt_id.prodMk cont
  apply (smooth.contDiffAt_implicitFunction (by simp) invertible).congr_of_eventuallyEq
  filter_upwards [graphCont.tendsto.eventually (smooth.eventually_apply_eq_iff_implicitFunction (by simp) invertible),level]
    with point unique equal using (unique.mp equal).symm

attribute [local irreducible] evaluate tubeMap roundSection meridianPoint act matrixDirection labelOf

private theorem positive_ray_smooth {size : ℕ} {data : MovingData} {rows : BandRows}
    (positive : 0 < parameter (size+1)) (tube : BufferedTube data (parameter (size+1)))
    (cap : SmoothCapRows (fittedRows data (parameter (size+1))) rows) (buffer : SectionBuffer (roundSection data rows))
    (chart : Chart (parameter (size+1)) (roundSection data rows)) {force phase map height}
    (solution : Solution (size+1) (roundSection data rows) force phase map height)
    (gate : ClosedJet (parameter (size+1)) (roundSection data rows) height)
    {time : ℝ} (strip : Real.exp time ∈ Ioo (1/4) 13) (label : ℝ) (positiveLabel : label ∈ Icc 0 (Real.pi/6)) :
    ContDiffAt ℝ ∞ (lift height) (time,matrixDirection label 1) := by
  let param := parameter (size+1)
  let vector := Round.axis (0 : Fin (size+1))
  have unit : ‖vector‖ = 1 := by simp [vector,Round.axis]
  let place := PhysicalGraphPlacement.meridian vector unit
  let mer := tubeMap data rows param
  let physical := evaluate chart vector
  let site : Base := (time,matrixDirection label 1)
  let amount := height time label
  have valid : label ∈ labels := ⟨by linarith [positiveLabel.1,Real.pi_pos],positiveLabel.2⟩
  have matrixUnit := matrixDirection_norm label 1
  have inBase : site ∈ base := ⟨strip,norm_ne_zero_iff.mp (matrixUnit.trans_ne one_ne_zero)⟩
  have rep : direction site.2 = matrixDirection label 1 := by simp [site,direction,matrixUnit]
  have value : lift height site = amount := by simp [lift,site,labelOf_ray valid,amount]
  have small : |amount| < 1/2^22 := (gate.1 time label valid).trans_lt (by norm_num)
  have inside : amount ∈ Ioo (-(1/2^22)) (1/2^22) := abs_lt.mp small
  have same : ∀ᶠ offset in 𝓝 amount, physical (site,offset) = place (mer ((time,label),offset)) := by
    filter_upwards [isOpen_Ioo.mem_nhds inside] with offset ho
    exact (evaluate_ray positive chart vector (time := time) (matrix := site.2) strip valid (abs_lt.mpr ho) 1 rep).trans
      (FoldedOrbitSymmetries.act_identity _)
  obtain ⟨ambient,ambientReg,ambientZero,transverse⟩ := SlabMeridianConormal.transverse_equation positive tube cap buffer solution gate time positiveLabel
  let equation := ambient ∘ physical
  have physicalReg : ContDiffAt ℝ ∞ physical (site,amount) := evaluate_smooth chart vector ⟨inBase,inside⟩
  have regAt : ContDiffAt ℝ ∞ ambient (physical (site,amount)) := same.self_of_nhds.symm ▸ ambientReg
  have smooth : ContDiffAt ℝ ∞ equation (site,amount) := regAt.comp _ physicalReg
  have packedReg : ContDiffAt ℝ ∞ mer ((time,label),amount) := tube_smooth positive tube cap buffer ((time,label),amount) valid
  have placedReg : ContDiffAt ℝ ∞ (place ∘ mer) ((time,label),amount) :=
    place.toContinuousLinearMap.contDiff.contDiffAt.comp (f := mer) ((time,label),amount) packedReg
  have merReg : ContDiffAt ℝ ∞ (ambient ∘ place ∘ mer) ((time,label),amount) :=
    ambientReg.comp (f := place ∘ mer) ((time,label),amount) placedReg
  have vertical : deriv (fun offset => equation (site,offset)) amount ≠ 0 := by
    have equal : (fun offset => equation (site,offset)) =ᶠ[𝓝 amount] fun offset => (ambient ∘ place ∘ mer) ((time,label),offset) :=
      same.mono fun _ hs => congrArg ambient hs
    rw [equal.deriv_eq,vertical_deriv merReg]
    exact transverse
  have cont := lift_continuousAt solution.continuousHeight inBase.2
  have graphCont : ContinuousAt (fun point => (point,lift height point)) site := continuousAt_id.prodMk cont
  have limit : Tendsto (fun point => physical (point,lift height point)) (𝓝 site) (𝓝 (place (mer ((time,label),amount)))) := by
    rw [← same.self_of_nhds, ← value]
    exact (show ContinuousAt physical (site,lift height site) by rw [value]; exact physicalReg.continuousAt).tendsto.comp graphCont.tendsto
  have zero : ∀ᶠ point in 𝓝 site, equation (point,lift height point) = 0 := by
    filter_upwards [isOpen_base.mem_nhds inBase, limit.eventually ambientZero] with point member vanishes
    exact vanishes (graph_mem positive tube cap buffer chart solution gate unit member)
  apply smooth_scalar_height (equation := equation) (value.symm ▸ smooth) cont
    (zero.mono fun _ hs => hs.trans zero.self_of_nhds.symm)
  rwa [value]

theorem folded_slab_invariant_height_lift : Cartan.Spec.folded_slab_invariant_height_lift := by
  intro data dim large
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube _ rows cap sectionMap buffer chart force phase _ map height solution gate
    have positive : 0 < parameter (size+1) := div_pos (by norm_num)
      (sub_pos.mpr (by exact_mod_cast (show 1 < size+1 by omega)))
    refine ⟨lift height, ?_, ?_⟩
    · rintro ⟨time,matrix⟩ member
      exact (regular_of_positive_rays solution.odd time
        (positive_ray_smooth positive tube cap buffer chart solution gate member.1) member.2).contDiffWithinAt
    · intro time _ label valid rotation
      simp [lift,labelOf_ray valid]

end Cartan.Proof
