import Cartan.Proof.folded_binding_open_euler_order.Basic
import Cartan.Lib.FoldedContactEulerGerms

noncomputable section

open Filter Topology Function

namespace Cartan.BindingOpenEuler

open FoldedContactFrameCalculus FoldedContactEulerGerms

private def jetDerivative (field : Plane → ℝ) (site : Plane) : Plane →L[ℝ] Jet :=
  (ContinuousLinearMap.id ℝ Plane).prod ((fderiv ℝ field site).prod
    (((ContinuousLinearMap.apply ℝ ℝ radial).comp (Hess field site)).prod
      ((ContinuousLinearMap.apply ℝ ℝ angular).comp (Hess field site))))

private theorem jet_derivative {field : Plane → ℝ} {site : Plane} (smooth : ContDiffAt ℝ 2 field site) :
    HasFDerivAt (firstJet field) (jetDerivative field site) site := by
  have diff := (smooth.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  exact (hasFDerivAt_id site).prodMk ((smooth.differentiableAt (by decide)).hasFDerivAt.prodMk
    (((ContinuousLinearMap.apply ℝ ℝ radial).hasFDerivAt.comp site diff.hasFDerivAt).prodMk
      ((ContinuousLinearMap.apply ℝ ℝ angular).hasFDerivAt.comp site diff.hasFDerivAt)))

private theorem momentum_at {field : Field ℝ} {site : Plane} {points : Field (Vec 3)} {param : ℝ}
    (diff : DifferentiableAt ℝ (uncurry field) site)
    (density : DifferentiableAt ℝ (raw points param) (firstJet (uncurry field) site)) (axis : Fin 2) :
    momentum axis points param field site.1 site.2 =
      fderiv ℝ (raw points param) (firstJet (uncurry field) site) (vertical (axisVector axis)) := by
  let slope := (firstJet (uncurry field) site).2.2
  fin_cases axis
  · simp only [momentum, partial_eq diff]
    have input := (hasDerivAt_const slope.1 site).prodMk ((hasDerivAt_const slope.1 (uncurry field site)).prodMk
      ((hasDerivAt_id' slope.1).prodMk (hasDerivAt_const slope.1 slope.2)))
    exact (density.hasFDerivAt.comp_hasDerivAt slope.1 input).deriv
  · simp only [momentum, partial_eq diff]
    have input := (hasDerivAt_const slope.2 site).prodMk ((hasDerivAt_const slope.2 (uncurry field site)).prodMk
      ((hasDerivAt_const slope.2 slope.1).prodMk (hasDerivAt_id' slope.2)))
    exact (density.hasFDerivAt.comp_hasDerivAt slope.2 input).deriv

theorem momentum_derivative {field : Field ℝ} {site : Plane} {points : Field (Vec 3)} {param : ℝ}
    (smooth : ContDiffAt ℝ 2 (uncurry field) site)
    (density : ContDiffAt ℝ 2 (raw points param) (firstJet (uncurry field) site)) (axis : Fin 2) :
    derivAxis axis (momentum axis points param field) site.1 site.2 =
      Hess (raw points param) (firstJet (uncurry field) site)
        (axisVector axis, fderiv ℝ (uncurry field) site (axisVector axis), slopeRow (uncurry field) site (axisVector axis))
        (vertical (axisVector axis)) := by
  have jetDiff := jet_derivative smooth
  have germ : uncurry (momentum axis points param field) =ᶠ[𝓝 site] fun pos =>
      fderiv ℝ (raw points param) (firstJet (uncurry field) pos) (vertical (axisVector axis)) := by
    filter_upwards [smooth.eventually (by decide), jetDiff.continuousAt.tendsto (density.eventually (by decide))] with pos hu hd
    change ContDiffAt ℝ 2 (raw points param) (firstJet (uncurry field) pos) at hd
    exact momentum_at (hu.differentiableAt (by decide)) (hd.differentiableAt (by decide)) axis
  have outer := (density.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have chain := ((ContinuousLinearMap.apply ℝ ℝ (vertical (axisVector axis))).hasFDerivAt.comp _
    (outer.hasFDerivAt.comp site jetDiff)).congr_of_eventuallyEq germ
  rw [partial_eq chain.differentiableAt axis, chain.fderiv]
  rfl

end Cartan.BindingOpenEuler
