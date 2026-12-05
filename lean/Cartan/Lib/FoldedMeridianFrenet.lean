import Cartan.Lib.FoldedRoundSectionRegularity

noncomputable section

open Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedMeridianFrenet

def normal (curve : ℝ → Vec 3) (label : ℝ) := direction (crossVec (curve label) (deriv curve label))

private theorem inner_dot (left right : Vec 3) : ⟪left, right⟫_ℝ = left.ofLp ⬝ᵥ right.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

theorem cross_smooth {Dom : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    {left right : Dom → Vec 3} {site : Dom} (hl : ContDiffAt ℝ ∞ left site) (hr : ContDiffAt ℝ ∞ right site) :
    ContDiffAt ℝ ∞ (fun arg => crossVec (left arg) (right arg)) site := by
  have lc := (contDiffAt_piLp 2).mp hl
  have rc := (contDiffAt_piLp 2).mp hr
  apply (contDiffAt_piLp 2).mpr
  intro index
  fin_cases index <;> simp [crossVec, cross_apply] <;> fun_prop (disch := assumption)

private theorem normal_left (curve : ℝ → Vec 3) (label : ℝ) : ⟪curve label, normal curve label⟫_ℝ = 0 := by
  rw [normal, direction, real_inner_smul_right, inner_dot]
  simp [crossVec, dot_self_cross]

private theorem normal_right (curve : ℝ → Vec 3) (label : ℝ) : ⟪deriv curve label, normal curve label⟫_ℝ = 0 := by
  rw [normal, direction, real_inner_smul_right, inner_dot]
  simp [crossVec, dot_cross_self]

theorem perp_unit_of_germ {curve : ℝ → Vec 3} {label : ℝ} (smooth : DifferentiableAt ℝ curve label)
    (unitCurve : ∀ᶠ arg in 𝓝 label, ‖curve arg‖ = 1) : ⟪curve label, deriv curve label⟫_ℝ = 0 := by
  have eq : (fun arg => ⟪curve arg, curve arg⟫_ℝ) =ᶠ[𝓝 label] fun _ => (1 : ℝ) := by
    filter_upwards [unitCurve] with arg unit
    rw [real_inner_self_eq_norm_sq, unit, one_pow]
  have zero := eq.deriv_eq
  rw [deriv_inner_apply ℝ smooth smooth, deriv_const, real_inner_comm (curve label) (deriv curve label)] at zero
  linarith

theorem cross_ne_zero {left right : Vec 3} (leftUnit : ‖left‖ = 1) (perp : ⟪left, right⟫_ℝ = 0)
    (rightNe : right ≠ 0) : crossVec left right ≠ 0 := by
  intro zero
  have square : ⟪crossVec left right, crossVec left right⟫_ℝ =
      ⟪left, left⟫_ℝ * ⟪right, right⟫_ℝ - ⟪left, right⟫_ℝ * ⟪right, left⟫_ℝ := by
    simp only [inner_dot, crossVec, cross_dot_cross]
  rw [zero, inner_zero_right, perp, zero_mul, sub_zero, real_inner_self_eq_norm_sq, leftUnit, one_pow, one_mul] at square
  exact rightNe (inner_self_eq_zero.mp square.symm)

theorem normal_smooth {curve : ℝ → Vec 3} {label : ℝ} (smooth : ContDiffAt ℝ ∞ curve label)
    (nonzero : crossVec (curve label) (deriv curve label) ≠ 0) : ContDiffAt ℝ ∞ (normal curve) label := by
  have tangent : ContDiffAt ℝ ∞ (deriv curve) label := by
    simpa only [fderiv_apply_one_eq_deriv] using (smooth.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
  exact FoldedRoundSectionRegularity.direction_smooth (cross_smooth smooth tangent) nonzero

private theorem full_frame {left right test : Vec 3} (crossNe : crossVec left right ≠ 0)
    (pl : ⟪test, left⟫_ℝ = 0) (pr : ⟪test, right⟫_ℝ = 0) (pn : ⟪test, direction (crossVec left right)⟫_ℝ = 0) :
    test = 0 := by
  rw [direction, real_inner_smul_right] at pn
  have pc := (mul_eq_zero.mp pn).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr crossNe))
  rw [inner_dot] at pl pr pc
  have vanish : crossVec test (crossVec left right) = 0 := by
    apply WithLp.ofLp_injective 2
    change crossProduct test.ofLp (crossProduct left.ofLp right.ofLp) = 0
    rw [cross_cross_eq_smul_sub_smul', pr, dotProduct_comm left.ofLp test.ofLp, pl, zero_smul, zero_smul, sub_zero]
  have square : ⟪crossVec test (crossVec left right), crossVec test (crossVec left right)⟫_ℝ =
      ⟪test, test⟫_ℝ * ⟪crossVec left right, crossVec left right⟫_ℝ -
      ⟪test, crossVec left right⟫_ℝ * ⟪crossVec left right, test⟫_ℝ := by
    simp only [inner_dot, crossVec, WithLp.ofLp_toLp, cross_dot_cross]
  have pc' : ⟪test, crossVec left right⟫_ℝ = 0 := (inner_dot _ _).trans pc
  rw [vanish, inner_zero_right, pc', zero_mul, sub_zero] at square
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp square.symm).resolve_right (inner_self_ne_zero.mpr crossNe))

theorem normal_deriv {curve : ℝ → Vec 3} {label : ℝ} (smooth : ContDiffAt ℝ ∞ curve label)
    (unitCurve : ∀ᶠ arg in 𝓝 label, ‖curve arg‖ = 1) (speed : deriv curve label ≠ 0) :
    deriv (normal curve) label = -(⟪deriv (deriv curve) label, normal curve label⟫_ℝ / ‖deriv curve label‖ ^ 2) •
      deriv curve label := by
  have dcurve := smooth.differentiableAt (by simp)
  have perp := perp_unit_of_germ dcurve unitCurve
  have crossNe := cross_ne_zero unitCurve.self_of_nhds perp speed
  have ns := normal_smooth smooth crossNe
  have dn := ns.differentiableAt (by simp)
  have ts : ContDiffAt ℝ ∞ (deriv curve) label := by
    simpa only [fderiv_apply_one_eq_deriv] using (smooth.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
  have crossNear := (cross_smooth smooth ts).continuousAt.eventually_ne crossNe
  have nUnit : ∀ᶠ arg in 𝓝 label, ‖normal curve arg‖ = 1 := by
    filter_upwards [crossNear] with arg nz
    simp [normal, direction, norm_smul, nz]
  have nperp := perp_unit_of_germ dn nUnit
  have leftDer := deriv_inner_apply ℝ dcurve dn
  rw [funext (normal_left curve), deriv_const, normal_right, add_zero] at leftDer
  have rightDer := deriv_inner_apply ℝ (ts.differentiableAt (by simp)) dn
  rw [funext (normal_right curve), deriv_const] at rightDer
  apply sub_eq_zero.mp
  apply full_frame crossNe
  · rw [inner_sub_left, real_inner_smul_left, real_inner_comm (curve label), ← leftDer,
      real_inner_comm (curve label), perp, mul_zero, sub_zero]
  · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, neg_mul, div_mul_cancel₀ _
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr speed)), real_inner_comm (deriv curve label) (deriv (normal curve) label)]
    linarith only [rightDer]
  · change ⟪_ - _, normal curve label⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, normal_right, mul_zero, sub_zero, real_inner_comm (normal curve label), nperp]

end Cartan.FoldedMeridianFrenet
