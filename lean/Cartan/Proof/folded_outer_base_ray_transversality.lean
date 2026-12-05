import Cartan.Spec.folded_outer_base_ray_transversality
import Cartan.Lib.OuterPrincipalRayPairing

noncomputable section

open Set Function
open scoped InnerProductSpace

namespace Cartan.Proof

open Folded SharpContinuation FoldedShortAngularCover FoldedGateNormalChart FoldedOuterMeridian
open FoldedSignedSpeedRayChart FoldedBindingContactGerms OuterRayPresentationChart

theorem folded_outer_base_ray_transversality : Cartan.Spec.folded_outer_base_ray_transversality := by
  intro moving dim large
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube rows cap sectionMap buffer base height normal pres surface cut cutPos
    have positive : 0 < param := by
      change 0 < 3 / (((size+1 : ℕ) : ℝ) - 1)
      apply div_pos (by norm_num)
      have greater : 1 < size+1 := by omega
      exact sub_pos.mpr (by exact_mod_cast greater)
    let initial := FoldedGateChamberOrientation.baseAxis size
    have unit := FoldedGateChamberOrientation.baseAxis_unit size
    let ray := chart moving rows param initial
    let top := √param / cut
    obtain ⟨lower,pos,principal⟩ := OuterPrincipalRayPairing.lower_on_strip positive tube cap buffer pres surface top
    have zeroSigned : SignedOn (size+1) base (fun _ => (0:ℝ)) := ⟨by simp,by simp⟩
    refine ⟨lower,pos,?_⟩
    intro time zone label valid axis unitAxis
    let value := fun lab => factor ray normal (graphSite height (time,lab))
    have upper : Real.exp time < top := OuterRayRadialCoordinates.exp_bound positive cutPos zone
    have closedHalf (lab : ℝ) (hl : lab ∈ Icc 0 wall) : lower ≤ |value lab| := by
      have hw : 0 < wall := by unfold wall; positivity
      have hit : lab ∈ closure (Ioo 0 wall) := by rwa [closure_Ioo hw.ne]
      have allowed : lab ∈ labels := ⟨by change -wall ≤ lab; linarith [hl.1],hl.2⟩
      have cont := factor_continuous positive tube cap buffer pres surface unit time
      exact ContinuousWithinAt.closure_le (f := fun _ => lower) (g := fun angle => |value angle|) hit
        continuousWithinAt_const (((cont lab allowed).abs).mono (fun _ h => OuterRayRadialCoordinates.open_label h))
        (fun _ h => principal time upper _ h)
    have atLabel : lower ≤ |value label| := by
      by_cases nonneg : 0 ≤ label
      · exact closedHalf label ⟨nonneg,valid.2⟩
      · have other := FoldedSignedSpeedRaySymmetry.neg_mem valid
        have half : -label ∈ Icc 0 wall := ⟨by linarith,other.2⟩
        have odd := pres.odd time label valid
        have posMem := chart_member positive tube cap buffer pres (time,label) valid unit
        have negMem := chart_member positive tube cap buffer pres (time,-label) other unit
        change ray ((time,-label),height time (-label)) ∈ Round.inSpace base at negMem
        rw [odd] at negMem
        have same := (FoldedSignedSpeedRaySymmetry.seam_readings positive tube cap buffer surface zeroSigned unit time label
          (height time label) valid posMem negMem).2
        have values : value (-label) = value label := by
          change factor ray normal ((time,-label),height time (-label)) = _
          rw [odd]; exact same
        exact values ▸ closedHalf (-label) half
    let source := graphSite height (time,label)
    let otherRay := chart moving rows param axis
    have cs := chart_smooth positive tube cap buffer unit source valid
    have os := chart_smooth positive tube cap buffer unitAxis source valid
    have same := (FoldedSignedSpeedRaySymmetry.axis_readings surface zeroSigned (unit.trans unitAxis.symm)
      source (cs.differentiableAt (by simp)) (os.differentiableAt (by simp))
      (chart_member positive tube cap buffer pres (time,label) valid unit)).2
    have eqRay : (fun amount => meridianPoint axis (FoldedAngularSpliceAssembly.sample param sectionMap time label amount)) =
        fun amount => otherRay ((time,label),amount) := funext fun amount =>
      congrArg (meridianPoint axis) (sample_eq_tube positive tube buffer time valid amount)
    have rate : deriv (fun amount => otherRay ((time,label),amount)) (height time label) = vertical otherRay source :=
      (vertical_rate (ray := otherRay) (os.differentiableAt (by simp))).deriv
    have focus : meridianPoint axis (FoldedAngularSpliceAssembly.sample param sectionMap time label (height time label)) =
        otherRay source := congrFun eqRay (height time label)
    dsimp only
    rw [eqRay,rate,focus,real_inner_comm]
    change lower ≤ |factor otherRay normal source|
    rw [same]
    exact atLabel

end Cartan.Proof
