import Mathlib

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Cartan.ScalarImplicitGraphHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def vertical (field : E × ℝ → ℝ) (site : E × ℝ) := fderiv ℝ field site (0,1)

private theorem hessNorm (func : E → ℝ) (pos : E) :
    ‖fderiv ℝ (fderiv ℝ func) pos‖ = ‖iteratedFDeriv ℝ 2 func pos‖ :=
  (norm_iteratedFDeriv_one (𝕜 := ℝ) (x := pos) (fderiv ℝ func)).symm.trans (norm_iteratedFDeriv_fderiv (n := 1))

private theorem vertical_apply (linear : E × ℝ →L[ℝ] ℝ) (height : ℝ) :
    linear (0,height) = height * linear (0,1) := by
  rw [← smul_eq_mul, ← map_smul]
  simp

private theorem first_identity {field : E × ℝ → ℝ} {graph : E → ℝ} {base : E}
    (reg : DifferentiableAt ℝ field (base,graph base)) (smooth : DifferentiableAt ℝ graph base)
    (zero : (fun pos => field (pos,graph pos)) =ᶠ[𝓝 base] fun _ => 0) (dir : E) :
    fderiv ℝ field (base,graph base) (dir,fderiv ℝ graph base dir) = 0 := by
  have jet := reg.hasFDerivAt.comp base ((hasFDerivAt_id base).prodMk smooth.hasFDerivAt)
  have same := jet.unique ((hasFDerivAt_const 0 base).congr_of_eventuallyEq zero)
  exact congrArg (fun linear : E →L[ℝ] ℝ => linear dir) same

theorem hessian_bound {field : E × ℝ → ℝ} {graph : E → ℝ} {base : E} {bound : ℝ}
    (reg : ContDiffAt ℝ 2 field (base,graph base)) (smooth : ContDiffAt ℝ 2 graph base)
    (zero : (fun pos => field (pos,graph pos)) =ᶠ[𝓝 base] fun _ => 0)
    (rise : 1/2 ≤ vertical field (base,graph base))
    (first : ‖fderiv ℝ field (base,graph base)‖ ≤ bound)
    (second : ‖iteratedFDeriv ℝ 2 field (base,graph base)‖ ≤ bound) :
    ‖iteratedFDeriv ℝ 2 graph base‖ ≤ 2 * bound * (1 + 2 * bound) ^ 2 := by
  let site := (base,graph base)
  let linear := fderiv ℝ field site
  let lift := fun pos : E => (pos,graph pos)
  let tangent := fun dir : E => (dir,fderiv ℝ graph base dir)
  have nonneg : 0 ≤ bound := (norm_nonneg _).trans first
  have vert : 1/2 ≤ linear (0,1) := rise
  have vertPos : 0 < linear (0,1) := by linarith
  have diff := smooth.differentiableAt (by decide)
  have liftJet := (hasFDerivAt_id base).prodMk diff.hasFDerivAt
  have split (dir : E) : linear (dir,0) + fderiv ℝ graph base dir * linear (0,1) = 0 := by
    rw [← vertical_apply, ← map_add]
    simpa [linear, site, Prod.mk_add_mk] using first_identity (reg.differentiableAt (by decide)) diff zero dir
  have grad (dir : E) : ‖fderiv ℝ graph base dir‖ ≤ 2 * bound * ‖dir‖ := by
    have eqn := congrArg abs (eq_neg_of_add_eq_zero_left (split dir))
    rw [abs_neg, abs_mul, abs_of_pos vertPos] at eqn
    have hb := linear.le_opNorm (dir,0)
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at hb
    rw [Real.norm_eq_abs, eqn] at hb
    rw [Real.norm_eq_abs]
    nlinarith only [hb, mul_le_mul_of_nonneg_right first (norm_nonneg dir),
      mul_le_mul_of_nonneg_left vert (abs_nonneg (fderiv ℝ graph base dir))]
  have tang (dir : E) : ‖tangent dir‖ ≤ (1 + 2 * bound) * ‖dir‖ := by
    rw [show ‖tangent dir‖ = max ‖dir‖ ‖fderiv ℝ graph base dir‖ from rfl, max_le_iff]
    constructor
    · nlinarith only [mul_nonneg nonneg (norm_nonneg dir)]
    · nlinarith only [grad dir, norm_nonneg dir]
  rw [← hessNorm graph base]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro dir
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro other
  have graphPart := ((smooth.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have fieldPart := ((reg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have rule := (fieldPart.comp base liftJet).clm_apply ((hasFDerivAt_const other base).prodMk
    (graphPart.clm_apply (hasFDerivAt_const other base)))
  have nearG := smooth.eventually (by decide : (2 : ℕ∞ω) ≠ ∞)
  have nearF := liftJet.continuousAt.tendsto.eventually (reg.eventually (by decide : (2 : ℕ∞ω) ≠ ∞))
  have zeroD : (fun pos => fderiv ℝ field (lift pos) (other,fderiv ℝ graph pos other)) =ᶠ[𝓝 base]
      fun _ => 0 := by
    filter_upwards [nearG, nearF, eventually_eventually_nhds.mpr zero] with pos hg hf hz
    exact first_identity (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)) hz other
  have eqn := congrArg (fun op : E →L[ℝ] ℝ => op dir)
    (rule.unique ((hasFDerivAt_const 0 base).congr_of_eventuallyEq zeroD))
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply] at eqn
  change linear (0,fderiv ℝ (fderiv ℝ graph) base dir other) +
    fderiv ℝ (fderiv ℝ field) site (tangent dir) (tangent other) = 0 at eqn
  rw [vertical_apply] at eqn
  have magn := congrArg abs (eq_neg_of_add_eq_zero_left eqn)
  rw [abs_mul, abs_neg, abs_of_pos vertPos] at magn
  have upper : ‖fderiv ℝ (fderiv ℝ field) site (tangent dir) (tangent other)‖ ≤
      bound * ((1+2*bound)*‖dir‖) * ((1+2*bound)*‖other‖) := by
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ field) site (tangent dir)‖ * ‖tangent other‖ := ContinuousLinearMap.le_opNorm ..
         _ ≤ (‖fderiv ℝ (fderiv ℝ field) site‖ * ‖tangent dir‖) * ‖tangent other‖ := by
           gcongr; exact ContinuousLinearMap.le_opNorm ..
         _ ≤ _ := by rw [hessNorm]; gcongr <;> first | exact second | apply tang
  rw [Real.norm_eq_abs] at upper ⊢
  nlinarith only [upper, magn, mul_le_mul_of_nonneg_left vert (abs_nonneg (fderiv ℝ (fderiv ℝ graph) base dir other))]

end Cartan.ScalarImplicitGraphHessian
