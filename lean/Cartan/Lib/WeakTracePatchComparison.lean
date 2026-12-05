import Cartan.Lib.SchauderAtlasIntrinsicGeometry

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Cartan.WeakTracePatchComparison

open PhysicalSchauderAtlas

private theorem pullback_ae {dim : ℕ} {source target : Set (Vec dim)}
    {forward backward : Vec dim → Vec dim} (sourceMeas : MeasurableSet source)
    (targetMeas : MeasurableSet target) (maps : MapsTo forward source target)
    (inverse : LeftInvOn backward forward source) (regular : DifferentiableOn ℝ backward target)
    {property : Vec dim → Prop} (almost : ∀ᵐ point ∂volume.restrict target, property point) :
    ∀ᵐ point ∂volume.restrict source, property (forward point) := by
  rw [ae_iff, Measure.restrict_apply' targetMeas] at almost
  rw [ae_iff, Measure.restrict_apply' sourceMeas]
  apply measure_mono_null (t := backward '' ({point | ¬ property point} ∩ target))
  · intro point hp
    exact ⟨forward point, ⟨hp.1, maps hp.2⟩, inverse hp.2⟩
  · exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (regular.mono inter_subset_right) almost

theorem signed_overlap {dim amb : ℕ} {carrier : Set (Vec amb)}
    (left right : Patch dim amb carrier) (motion : Vec amb ≃ₗᵢ[ℝ] Vec amb)
    (preserves : MapsTo motion carrier carrier) (character : ℝ)
    (sequence : ℕ → Vec amb → ℝ)
    (signed : ∀ index point, point ∈ carrier → sequence index (motion point) = character * sequence index point)
    {leftValue rightValue : Vec dim → ℝ}
    (leftCont : ContinuousOn leftValue (ball dim 1)) (rightCont : ContinuousOn rightValue (ball dim 1))
    (leftLimit : ∀ᵐ point ∂volume.restrict (ball dim 1),
      Tendsto (fun index => sequence index (left.chart point)) atTop (𝓝 (leftValue point)))
    (rightLimit : ∀ᵐ point ∂volume.restrict (ball dim 1),
      Tendsto (fun index => sequence index (right.chart point)) atTop (𝓝 (rightValue point)))
    {site other : Vec dim} (siteMem : site ∈ ball dim 1) (otherMem : other ∈ ball dim 1)
    (matched : motion (left.chart site) = right.chart other) : rightValue other = character * leftValue site := by
  let unit := ball dim 1
  have inside : unit ⊆ ball dim 3 := Metric.ball_subset_ball (by norm_num)
  let moved (point : Vec dim) := motion (left.chart point)
  let project (point : Vec amb) := right.project (point - right.origin)
  let forward (point : Vec dim) := project (moved point)
  let backward (point : Vec dim) := left.project (motion.symm (right.chart point) - left.origin)
  have movedCont : ContinuousOn moved unit :=
    motion.continuous.comp_continuousOn (left.regular.continuousOn.mono inside)
  have projectCont : Continuous project := right.project.continuous.comp (continuous_id.sub continuous_const)
  have forwardCont : ContinuousOn forward unit := projectCont.comp_continuousOn movedCont
  obtain ⟨region, regionOpen, imageEq⟩ := right.image
  let overlap := unit ∩ moved ⁻¹' (region ∩ project ⁻¹' unit)
  have overlapOpen : IsOpen overlap := movedCont.isOpen_inter_preimage Metric.isOpen_ball
    (regionOpen.inter (Metric.isOpen_ball.preimage projectCont))
  have subsetUnit : overlap ⊆ unit := inter_subset_left
  have targetMem : MapsTo forward overlap unit := fun _ hp => hp.2.2
  have inCarrier {point} (hp : point ∈ unit) : left.chart point ∈ carrier :=
    SchauderShortGraphPatchGeometry.chart_mem left (inside hp)
  have recover (point) (hp : point ∈ overlap) : right.chart (forward point) = moved point := by
    have inImage : moved point ∈ right.chart '' ball dim 3 := by
      rw [imageEq]
      exact ⟨preserves (inCarrier hp.1), hp.2.1⟩
    obtain ⟨coord, hc, eqn⟩ := inImage
    change right.chart (right.project (moved point - right.origin)) = moved point
    rw [← eqn, right.leftInverse coord hc]
  have inverse : LeftInvOn backward forward overlap := by
    intro point hp
    change left.project (motion.symm (right.chart (forward point)) - left.origin) = point
    rw [recover point hp]
    change left.project (motion.symm (motion (left.chart point)) - left.origin) = point
    rw [motion.symm_apply_apply, left.leftInverse point (inside hp.1)]
  have backwardDiff : DifferentiableOn ℝ backward unit :=
    left.project.differentiable.comp_differentiableOn
      ((motion.symm.toContinuousLinearEquiv.differentiable.comp_differentiableOn
        ((right.regular.differentiableOn (by decide)).mono inside)).sub_const _)
  have rightAE := pullback_ae overlapOpen.measurableSet Metric.isOpen_ball.measurableSet
    targetMem inverse backwardDiff rightLimit
  have leftAE := ae_restrict_of_ae_restrict_of_subset subsetUnit leftLimit
  have agree : EqOn (fun point => rightValue (forward point)) (fun point => character * leftValue point)
      overlap := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ overlapOpen
      (rightCont.comp (forwardCont.mono subsetUnit) targetMem) (continuousOn_const.mul (leftCont.mono subsetUnit))
    filter_upwards [leftAE, rightAE, ae_restrict_mem overlapOpen.measurableSet] with point hl hr hp
    apply tendsto_nhds_unique hr
    have each (index) : sequence index (right.chart (forward point)) = character * sequence index (left.chart point) :=
      (congrArg (sequence index) (recover point hp)).trans (signed index _ (inCarrier hp.1))
    change Tendsto (fun index => sequence index (right.chart (forward point))) atTop (𝓝 (character * leftValue point))
    simp only [each]
    exact tendsto_const_nhds.mul hl
  have forwardEq : forward site = other := by
    change right.project (motion (left.chart site) - right.origin) = other
    rw [matched, right.leftInverse other (inside otherMem)]
  have regionMem : moved site ∈ region := by
    have member := mem_image_of_mem right.chart (inside otherMem)
    rw [imageEq] at member
    change motion (left.chart site) ∈ region
    rw [matched]
    exact member.2
  have siteOverlap : site ∈ overlap := ⟨siteMem, regionMem, show forward site ∈ unit from forwardEq ▸ otherMem⟩
  simpa only [forwardEq] using agree siteOverlap

end Cartan.WeakTracePatchComparison
