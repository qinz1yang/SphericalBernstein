import Cartan.Proof.folded_binding_open_euler_order.Basic
import Cartan.Lib.RegularLevelTangentCurves

noncomputable section

open Filter Topology

namespace Cartan.BindingOpenEuler

theorem affine_second {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {field : Space → ℝ} {point velocity : Space} (smooth : ContDiffAt ℝ 2 field point)
    {curve : ℝ → Space} (start : curve 0 = point) (line : ∀ step, HasDerivAt curve velocity step) :
    deriv (deriv (fun step => field (curve step))) 0 = Hess field point velocity velocity := by
  subst point
  have germ : deriv (fun step => field (curve step)) =ᶠ[𝓝 0] fun step => fderiv ℝ field (curve step) velocity := by
    filter_upwards [(line 0).continuousAt.tendsto (smooth.eventually (by decide))] with step good
    change ContDiffAt ℝ 2 field (curve step) at good
    exact ((good.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt step (line step)).deriv
  rw [germ.deriv_eq]
  have diff := (smooth.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  exact (((ContinuousLinearMap.apply ℝ ℝ velocity).hasFDerivAt.comp _ diff.hasFDerivAt).comp_hasDerivAt 0 (line 0)).deriv

theorem maximum_jets {upper lower : Plane → ℝ} {site : Plane}
    (upperSmooth : ContDiffAt ℝ 2 upper site) (lowerSmooth : ContDiffAt ℝ 2 lower site)
    (maximum : IsLocalMax (upper - lower) site) :
    fderiv ℝ upper site = fderiv ℝ lower site ∧
    ∀ velocity, (Hess upper site - Hess lower site) velocity velocity ≤ 0 := by
  have eqFirst := maximum.fderiv_eq_zero
  rw [fderiv_sub (upperSmooth.differentiableAt (by decide)) (lowerSmooth.differentiableAt (by decide))] at eqFirst
  refine ⟨sub_eq_zero.mp eqFirst, ?_⟩
  intro velocity
  let curve := fun step : ℝ => site + step • velocity
  have start : curve 0 = site := by simp [curve]
  have line (step : ℝ) : HasDerivAt curve velocity step := by
    simpa [curve] using (((hasDerivAt_id' step).smul_const velocity).const_add site)
  have maxLine : IsLocalMax ((upper - lower) ∘ curve) 0 := by
    apply IsLocalMax.comp_continuous _ (line 0).continuousAt
    rwa [start]
  have low := RegularLevel.second_deriv_nonpos maxLine ((start ▸ (upperSmooth.sub lowerSmooth).continuousAt).comp (line 0).continuousAt)
  have germ : fderiv ℝ (upper - lower) =ᶠ[𝓝 site] fun pos => fderiv ℝ upper pos - fderiv ℝ lower pos := by
    filter_upwards [upperSmooth.eventually (by decide), lowerSmooth.eventually (by decide)] with pos hu hv
    exact fderiv_sub (hu.differentiableAt (by decide)) (hv.differentiableAt (by decide))
  have highDiff := (upperSmooth.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have lowDiff := (lowerSmooth.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  change deriv (deriv (fun step => (upper - lower) (curve step))) 0 ≤ 0 at low
  rw [affine_second (field := upper - lower) (upperSmooth.sub lowerSmooth) start line] at low
  simpa only [Hess, germ.fderiv_eq, fderiv_fun_sub highDiff lowDiff] using low

end Cartan.BindingOpenEuler
