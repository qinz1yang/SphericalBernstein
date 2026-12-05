import Cartan.Spec.folded_gate_signed_speed_ray_lift
import Cartan.Lib.FoldedSignedSpeedRaySymmetry
import Cartan.Lib.FoldedSignedSpeedRayDivision

noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Cartan.Proof

open Folded SharpContinuation FoldedSignedSpeedRayChart FoldedSignedSpeedRaySymmetry FoldedSignedSpeedRayDivision

attribute [local irreducible] FoldedFocalMeridianCoordinates.tubeMap meridianPoint FoldedLogMeridianModel.model

theorem folded_gate_signed_speed_ray_lift : Cartan.Spec.folded_gate_signed_speed_ray_lift := by
  intro data dim large
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube rows cap sectionMap buffer force phase map height solution gate normal hyp speed physical signed
    have positive : 0 < parameter (size+1) :=
      div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < size+1 by omega)))
    let axis := Round.axis (0 : Fin (size+1))
    have axisUnit : ‖axis‖ = 1 := by simp [axis,Round.axis]
    let ray := chart data rows param axis
    have member (site : Site) (valid : site.2 ∈ labels) : ray (graphSite height site) ∈ Round.inSpace (range map) :=
      chart_mem positive tube cap buffer solution axisUnit site valid
    have parity (logq label : ℝ) (valid : label ∈ labels) :
        speed (ray (graphSite height (logq,-label))) = -speed (ray (graphSite height (logq,label))) ∧
        factor ray normal (graphSite height (logq,-label)) = factor ray normal (graphSite height (logq,label)) := by
      have flip : graphSite height (logq,-label) = ((logq,-label),-height logq label) :=
        Prod.ext rfl (solution.odd logq label valid)
      have other := member (logq,-label) (neg_mem valid)
      rw [flip] at other ⊢
      exact seam_readings positive tube cap buffer hyp signed axisUnit logq label (height logq label) valid
        (member (logq,label) valid) other
    have nonzero (site : Site) (valid : site.2 ∈ labels) : factor ray normal (graphSite height site) ≠ 0 := by
      obtain ⟨logq,label⟩ := site
      rcases le_total 0 label with pos | neg
      · exact factor_ne_on_half positive tube cap buffer solution gate hyp logq label ⟨pos, valid.2⟩
      · rw [← (parity logq label valid).2]
        exact factor_ne_on_half positive tube cap buffer solution gate hyp logq (-label) ⟨neg_nonneg.mpr neg, (neg_mem valid).2⟩
    obtain ⟨smooth,cont⟩ := quotient_regular hyp physical solution.continuousHeight solution.smoothHeight
      (fun site valid => chart_smooth positive tube cap buffer axisUnit (graphSite height site) valid) member nonzero
    refine ⟨quotient ray height normal speed, smooth, cont, ?_, ?_⟩
    · intro logq label valid
      obtain ⟨odd,even⟩ := parity logq label valid
      change speed (ray (graphSite height (logq,-label))) / factor ray normal (graphSite height (logq,-label)) = _
      rw [odd,even,neg_div]; rfl
    · intro logq label valid vector unit
      let site : Site := (logq,label)
      let source := graphSite height site
      let other := chart data rows param vector
      have atBase : DifferentiableAt ℝ ray source := (chart_smooth positive tube cap buffer axisUnit source valid).differentiableAt (by simp)
      have atOther : DifferentiableAt ℝ other source := (chart_smooth positive tube cap buffer unit source valid).differentiableAt (by simp)
      have values := axis_readings hyp signed (axisUnit.trans unit.symm) source atBase atOther (member site valid)
      have graphEq : meridianPoint vector (FoldedLogMeridianModel.model param sectionMap height logq label) = other source :=
        congrArg (meridianPoint vector) (model_eq_tube positive tube buffer height site valid)
      have rayEq : (fun angle : ℝ => meridianPoint vector (FoldedLogMeridianModel.model param sectionMap
          (fun _ _ => angle) logq label)) = fun angle => other (site,angle) :=
        funext fun angle => congrArg (meridianPoint vector) (model_eq_tube positive tube buffer (fun _ _ => angle) site valid)
      have rate : deriv (fun angle => other (site,angle)) (height logq label) = vertical other source :=
        (vertical_rate atOther).deriv
      dsimp only
      rw [graphEq, rayEq, rate]
      change speed (other source) = speed (ray source) / factor ray normal source * factor other normal source
      rw [values.1, values.2, div_mul_cancel₀ _ (nonzero site valid)]

end Cartan.Proof
