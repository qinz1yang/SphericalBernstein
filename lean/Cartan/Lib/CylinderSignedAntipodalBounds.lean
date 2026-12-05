import Cartan.Lib.CylinderAntipodalTrace

noncomputable section

open Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.CylinderSignedAntipodalBounds

open AngularCylinder CylinderAntipodalTrace

variable {size : ℕ} {field : Point size → ℝ} {point : Point size}

def signedPullback (field : Point size → ℝ) (point : Point size) : ℝ := -field (antipode point)

theorem gradient_pullback (regular : DifferentiableAt ℝ field (antipode point)) :
    grad (signedPullback field) point = -antipode (grad field (antipode point)) := by
  have total := (regular.hasFDerivAt.comp point antipode.hasFDerivAt).neg
  have timePart : fderiv ℝ (signedPullback field) point (1, 0) =
      -fderiv ℝ field (antipode point) (1, 0) := by
    rw [show fderiv ℝ (signedPullback field) point = _ from total.fderiv]
    simp [antipode_apply]
  let spatial := fun vec : Vector size => field (point.1, vec)
  have spatialJet : DifferentiableAt ℝ spatial (-point.2) := regular.comp
    (f := fun vec : Vector size => (point.1, vec)) (-point.2)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) point.1 (-point.2)).differentiableAt
  have turned := (spatialJet.hasFDerivAt.comp point.2 (hasFDerivAt_id point.2).neg).neg
  have spacePart : gradient (fun vec => signedPullback field (point.1, vec)) point.2 =
      gradient spatial (-point.2) := by
    apply ext_inner_right ℝ
    intro dir
    rw [inner_gradient_left, inner_gradient_left]
    change fderiv ℝ (fun vec => -spatial (-vec)) point.2 dir = _
    rw [show fderiv ℝ (fun vec => -spatial (-vec)) point.2 = _ from turned.fderiv]
    simp
  apply Prod.ext
  · exact timePart
  · change gradient (fun vec => signedPullback field (point.1, vec)) point.2 -
        ⟪point.2, _⟫_ℝ • point.2 = -(-(gradient spatial (-point.2) -
        ⟪-point.2, gradient spatial (-point.2)⟫_ℝ • (-point.2)))
    simp [spacePart]

theorem hessian_pullback (regular : ContDiffAt ℝ ∞ field (antipode point)) (left right : Point size) :
    hessian (signedPullback field) point left right =
      -hessian field (antipode point) (antipode left) (antipode right) := by
  have once : ContDiffAt ℝ 1 field (antipode point) := regular.of_le (by simp)
  have near : grad (signedPullback field) =ᶠ[𝓝 point]
      fun pos => -antipode (grad field (antipode pos)) := by
    filter_upwards [antipode.continuous.continuousAt.tendsto.eventually (once.eventually (by simp))] with pos good
    exact gradient_pullback (good.differentiableAt (by simp))
  have derivative := ((gradSmoothAt regular).differentiableAt (by simp)).hasFDerivAt
  have joint := (antipode.hasFDerivAt.comp point (derivative.comp point antipode.hasFDerivAt)).neg
  rw [hessian, hessian, (joint.congr_of_eventuallyEq near).fderiv, tangent_map, tangent_map]
  change pairing (-antipode (fderiv ℝ (grad field) (antipode point) (antipode (tangent point left))))
      (tangent point right) = _
  simp [pairing, antipode_apply]
  ring

theorem bounds_at_antipode (regular : ContDiffAt ℝ ∞ field (antipode point)) {speed curvature : ℝ}
    (bounds : length (grad (signedPullback field) point) ≤ speed ∧
      hessianBound (signedPullback field) point curvature) :
    length (grad field (antipode point)) ≤ speed ∧ hessianBound field (antipode point) curvature := by
  refine ⟨?_, fun left right => ?_⟩
  · simpa [gradient_pullback (regular.differentiableAt (by simp)), length, pairing, antipode_apply]
      using bounds.1
  · have preserve (vec : Point size) : length (antipode vec) = length vec := by
      unfold length
      rw [pair_map]
    simpa only [hessian_pullback regular, twice, abs_neg, preserve] using
      bounds.2 (antipode left) (antipode right)

end Cartan.CylinderSignedAntipodalBounds
