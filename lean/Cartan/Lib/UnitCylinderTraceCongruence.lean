import Cartan.Lib.AngularBochnerRegularity

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.UnitCylinderTraceCongruence

open AngularCylinder

variable {size : ℕ} {point velocity : Point size} {domain : Set (Point size)}

private theorem tangent_curve (unit : ‖point.2‖ = 1) (tangential : IsCylTangent point velocity) :
    ∃ curve : ℝ → Point size, curve 0 = point ∧ HasDerivAt curve velocity 0 ∧
      ∀ᶠ step in 𝓝 0, ‖(curve step).2‖ = 1 := by
  let line := fun step : ℝ => point.2 + step • velocity.2
  have origin : line 0 = point.2 := by simp [line]
  have jet : HasDerivAt line velocity.2 0 := by
    simpa [line] using (((hasDerivAt_id (0 : ℝ)).smul_const velocity.2).const_add point.2)
  have radius : ‖line 0‖ = 1 := origin ▸ unit
  have nz : line 0 ≠ 0 := norm_ne_zero_iff.mp (radius.trans_ne one_ne_zero)
  have flat : HasDerivAt (fun step => ‖line step‖ ^ 2) 0 0 := by
    simpa only [origin, show ⟪point.2, velocity.2⟫_ℝ = 0 from tangential, mul_zero] using jet.norm_sq
  have normJet : HasDerivAt (fun step => ‖line step‖) 0 0 := by
    simpa only [Real.sqrt_sq (norm_nonneg _), zero_div] using flat.sqrt (by simp [radius])
  have normalized : HasDerivAt (fun step => ‖line step‖⁻¹ • line step) velocity.2 0 := by
    simpa [radius, Pi.smul_apply, Pi.inv_apply] using! (normJet.inv (by simp [radius])).smul jet
  let curve := fun step : ℝ => (point.1 + step * velocity.1, ‖line step‖⁻¹ • line step)
  refine ⟨curve, by simp [curve, origin, unit], ?_, ?_⟩
  · simpa only [curve, id_eq, one_mul, Prod.mk.eta] using!
      ((((hasDerivAt_id (0 : ℝ)).mul_const velocity.1).const_add point.1).prodMk normalized)
  · filter_upwards [jet.continuousAt.eventually_ne nz] with step nonzero
    exact norm_smul_inv_norm (𝕜 := ℝ) nonzero

theorem tangent_derivative_eq {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {first second : Point size → Target} (opened : IsOpen domain) (member : point ∈ domain)
    (unit : ‖point.2‖ = 1) (tangential : IsCylTangent point velocity)
    (left : DifferentiableAt ℝ first point) (right : DifferentiableAt ℝ second point)
    (equal : ∀ site ∈ domain, ‖site.2‖ = 1 → first site = second site) :
    fderiv ℝ first point velocity = fderiv ℝ second point velocity := by
  obtain ⟨curve, origin, jet, sphere⟩ := tangent_curve unit tangential
  have near := jet.continuousAt.eventually_mem (opened.mem_nhds (origin ▸ member))
  have agreement : first ∘ curve =ᶠ[𝓝 0] second ∘ curve := by
    filter_upwards [near, sphere] with step inside onSphere using equal _ inside onSphere
  exact (left.hasFDerivAt.comp_hasDerivAt_of_eq 0 jet origin.symm).unique
    ((right.hasFDerivAt.comp_hasDerivAt_of_eq 0 jet origin.symm).congr_of_eventuallyEq agreement)

theorem parallelTrace_eq {first second : Point size → ℝ} (opened : IsOpen domain)
    (left : ContDiffOn ℝ ∞ first domain) (right : ContDiffOn ℝ ∞ second domain)
    (equal : ∀ site ∈ domain, ‖site.2‖ = 1 → first site = second site)
    (drift : ℝ → ℝ) (member : point ∈ domain) (unit : ‖point.2‖ = 1) :
    parallelTrace drift first point = parallelTrace drift second point := by
  have gradients (site : Point size) (inside : site ∈ domain) (onSphere : ‖site.2‖ = 1) :
      grad first site = grad second site := by
    have smooth₁ := (left.contDiffAt (opened.mem_nhds inside)).differentiableAt (by simp)
    have smooth₂ := (right.contDiffAt (opened.mem_nhds inside)).differentiableAt (by simp)
    have tangentDiff := (grad_mem onSphere first).sub (grad_mem onSphere second)
    apply sub_eq_zero.mp
    apply eq_zero_of_dot_self
    rw [dot_sub_left, dot_grad smooth₁ tangentDiff, dot_grad smooth₂ tangentDiff,
      tangent_derivative_eq opened inside onSphere tangentDiff smooth₁ smooth₂ equal, sub_self]
  have gradEq := gradients point member unit
  have leftJet := (gradSmoothAt (left.contDiffAt (opened.mem_nhds member))).differentiableAt (by simp)
  have rightJet := (gradSmoothAt (right.contDiffAt (opened.mem_nhds member))).differentiableAt (by simp)
  have hess (firstVec secondVec : Point size) : hessian first point firstVec secondVec =
      hessian second point firstVec secondVec := by
    unfold hessian
    rw [tangent_derivative_eq opened member unit (tangent_mem unit firstVec) leftJet rightJet gradients]
  simp only [parallelTrace, weightedMean, levelProjection, unitNormal, gradEq, hess]

end Cartan.UnitCylinderTraceCongruence
