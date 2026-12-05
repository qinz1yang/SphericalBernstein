import Cartan.Lib.FoldedBindingCollar
import Cartan.Lib.ScalarElliptic.Moser.UnitBallApproximationCore.Profiles

noncomputable section

namespace Cartan.Proof.BindingTransition

open FoldedBindingCollar

def profile (param scale logq : ℝ) : ℝ :=
  Real.smoothTransition (2 - radiusAt param logq / scale)

private theorem radiusCoefficient {param weight denom radius : ℝ}
    (denomPos : 0 < denom) (radiusPos : 0 < radius) (square : radius ^ 2 = param / denom) :
    (0 * denom - param * (weight * 2)) / denom ^ 2 / (2 * radius) = -radius * (weight / denom) := by
  rw [← (eq_div_iff denomPos.ne').mp square]
  field_simp [denomPos.ne', radiusPos.ne']
  ring

theorem radiusDerivative {param : ℝ} (paramPos : 0 < param) (logq : ℝ) :
    ∃ slope, HasDerivAt (radiusAt param) slope logq ∧ |slope| ≤ radiusAt param logq := by
  let weight := Real.exp (2 * logq)
  let denom := param + weight
  let radius := radiusAt param logq
  have weightPos : 0 < weight := Real.exp_pos _
  have denomPos : 0 < denom := add_pos paramPos weightPos
  have ratioPos := div_pos paramPos denomPos
  have radiusPos : 0 < radius := Real.sqrt_pos.2 ratioPos
  have square : radius ^ 2 = param / denom := Real.sq_sqrt ratioPos.le
  have expDeriv : HasDerivAt (fun arg : ℝ => Real.exp (2 * arg)) (weight * 2) logq := by
    simpa [weight] using ((hasDerivAt_id logq).const_mul (2 : ℝ)).exp
  have denDeriv : HasDerivAt (fun arg : ℝ => param + Real.exp (2 * arg)) (weight * 2) logq :=
    expDeriv.const_add param
  have rootDeriv := ((hasDerivAt_const logq param).div denDeriv denomPos.ne').sqrt ratioPos.ne'
  change HasDerivAt (radiusAt param) ((0 * denom - param * (weight * 2)) / denom ^ 2 / (2 * radius)) logq at rootDeriv
  rw [radiusCoefficient denomPos radiusPos square] at rootDeriv
  refine ⟨_, rootDeriv, ?_⟩
  rw [abs_mul, abs_neg, abs_of_pos radiusPos, abs_of_pos (div_pos weightPos denomPos)]
  exact mul_le_of_le_one_right radiusPos.le ((div_le_one denomPos).2 (le_add_of_nonneg_left paramPos.le))

theorem profileJet {param scale logq : ℝ} (paramPos : 0 < param) (scalePos : 0 < scale)
    (inside : radiusAt param logq ≤ 2 * scale) :
    DifferentiableAt ℝ (profile param scale) logq ∧
      |deriv (profile param scale) logq| ≤ 2 * (DeGiorgi.Mst : ℝ) := by
  obtain ⟨slope, radiusDeriv, slopeBound⟩ := radiusDerivative paramPos logq
  let arg := 2 - radiusAt param logq / scale
  have transition := (Real.smoothTransition.contDiff.differentiable_one arg).hasDerivAt
  have cutoff : HasDerivAt (profile param scale) (deriv Real.smoothTransition arg * -(slope / scale)) logq :=
    transition.comp logq ((radiusDeriv.div_const scale).const_sub 2)
  refine ⟨cutoff.differentiableAt, ?_⟩
  have transitionBound : |deriv Real.smoothTransition arg| ≤ (DeGiorgi.Mst : ℝ) :=
    DeGiorgi.smoothTransition_nnnorm_deriv_le arg
  rw [cutoff.deriv, abs_mul, abs_neg, abs_div, abs_of_pos scalePos, mul_comm (2 : ℝ)]
  exact mul_le_mul transitionBound ((div_le_iff₀ scalePos).2 (slopeBound.trans inside))
    (div_nonneg (abs_nonneg _) scalePos.le) DeGiorgi.Mst.coe_nonneg

end Cartan.Proof.BindingTransition
