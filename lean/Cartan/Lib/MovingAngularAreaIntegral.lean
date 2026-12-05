import Cartan.Lib.AngularAreaRegularity
import Cartan.Lib.CompactParameterHessian

noncomputable section

open Set Filter MeasureTheory Topology Cartan.Round
open scoped ContDiff InnerProductSpace

namespace Cartan.Angular

variable {dim : ℕ} {domain : Set (Parameter dim)} {position normal : Family dim}
  {weight : ℝ → ℝ} {height : Parameter dim → ℝ}

theorem coefficient_off_support {point : Parameter dim} (hp : point ∉ tsupport height) :
    coefficient position normal height point = 0 := by
  have heq := (notMem_tsupport_iff_eventuallyEq.mp hp)
  have hzero : height point = 0 := heq.eq_of_nhds
  have hz : slice height point.1 =ᶠ[𝓝 point.2] (fun _ => 0) :=
    heq.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have ht : (fun t => height (t,point.2)) =ᶠ[𝓝 point.1] (fun _ => 0) :=
    heq.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  simp [coefficient, first, velocity, hzero, hz.fderiv_eq (𝕜 := ℝ), ht.deriv_eq]

theorem areaChange_hessian_of_pointwise (ho : IsOpen domain) (hr : RegularFamily domain position normal)
    (hw : Continuous weight) (hh : ContDiff ℝ ∞ height) (hk : HasCompactSupport height)
    (hsub : tsupport height ⊆ domain)
    (hpoint : ∀ point ∈ tsupport height, HasDerivAt
      (deriv (fun amp => productArea (fun x => displaced position normal height (amp,x)) point))
      (coefficient position normal height point) 0) :
    HasDerivAt (deriv (areaChange domain position normal weight height))
      (∫ point in domain, weight point.1 * coefficient position normal height point) 0 := by
  let field := fun q : ℝ × Parameter dim =>
    productArea (fun x => displaced position normal height (q.1,x)) q.2 - productArea position q.2
  have hs (p) (hp : p ∈ tsupport height) : ContDiffAt ℝ 2 field (0,p) := by
    have hpos := metric_det_pos ((hr.2.2 p (hsub hp)).2.1)
    apply ContDiffAt.of_le _ (show 2 ≤ (∞ : ℕ∞ω) by decide)
    apply ContDiffAt.sub
    · exact contDiffAt_productArea (p := (0,p)) (contDiffAt_displaced ho hr hh (hsub hp)) (by simpa only [displaced_zero] using hpos)
    · exact contDiffAt_productArea (field := fun q => position q.2)
        ((hr.1.contDiffAt (ho.mem_nhds (hsub hp))).comp _ contDiffAt_snd) hpos
  have hrestrict : areaChange domain position normal weight height =
      fun amp => ∫ p in tsupport height, weight p.1 * field (amp,p) := by
    funext amp
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet hsub
    intro point hp
    have heq : (fun x => displaced position normal height (amp,x)) =ᶠ[𝓝 point] position := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp.2] with y hy
      simp [displaced, normalPoint, show height y = 0 from hy]
    change weight point.1 * (productArea (fun x => displaced position normal height (amp,x)) point - productArea position point) = 0
    rw [productArea_congr_nhds heq, sub_self, mul_zero]
  rw [hrestrict, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet hsub
    (fun p hp => by rw [coefficient_off_support hp.2, mul_zero])]
  apply Cartan.Variation.hasDerivAt_deriv_weighted_setIntegral hk ((hw.comp continuous_fst).continuousOn) hs
  intro point hp
  simpa only [field, deriv_sub_const_fun] using hpoint point hp

end Cartan.Angular
