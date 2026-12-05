import Cartan.Spec.angular_graph_center_differential_bound
import Cartan.Proof.angular_graph_center_differential_bound.Frame
import Cartan.Proof.angular_graph_center_differential_bound.Span
import Cartan.Proof.angular_graph_center_differential_bound.Ray

noncomputable section

namespace Cartan.AngularCylinder.CenterDifferential

private theorem normalResidual {dim : ℕ} (tube : AngularTube dim) {base : Point dim}
    (inside : base ∈ tube.patch) (dir : Point dim) {curvature : ℝ} (nonneg : 0 ≤ curvature)
    (shape : ∀ spatial, ‖angularDiff tube.normal base spatial‖ ≤
      curvature * ‖angularDiff tube.center base spatial‖)
    (speedGrad : ∀ spatial, |angularDiff tube.normalSpeed base spatial| ≤
      curvature * ‖angularDiff tube.center base spatial‖) :
    ‖fderiv ℝ tube.normal base dir + inner ℝ (fderiv ℝ tube.center base dir) (tube.normal base) •
      tube.center base‖ ≤ curvature * (‖fderiv ℝ tube.center base dir‖ + |dir.1|) := by
  let motion := fderiv ℝ tube.center base dir
  let normalMotion := fderiv ℝ tube.normal base dir
  let residual := normalMotion + inner ℝ motion (tube.normal base) • tube.center base
  change ‖residual‖ ≤ curvature * (‖motion‖ + |dir.1|)
  obtain ⟨unitCenter, unitNormal, orthog⟩ := tube.frame base inside
  obtain ⟨_, normalPerp, crossDeriv⟩ := frameDerivative tube inside dir
  have tangentCenter (spatial : Vector dim) :
      inner ℝ (angularDiff tube.center base spatial) (tube.center base) = 0 :=
    (frameDerivative tube inside (0, spatial)).1
  have residualCenter : inner ℝ residual (tube.center base) = 0 := by
    dsimp only [residual, normalMotion, motion]
    rw [inner_add_left, real_inner_smul_left, crossDeriv, inner_self_eq_one_of_norm_eq_one unitCenter]
    ring
  have residualNormal : inner ℝ residual (tube.normal base) = 0 := by
    dsimp only [residual, normalMotion]
    rw [inner_add_left, real_inner_smul_left, normalPerp, orthog, mul_zero, zero_add]
  let tangentMap : Vector dim →ₗ[ℝ] Vector (dim + 2) :=
    (fderiv ℝ tube.center base).toLinearMap.comp (LinearMap.inr ℝ ℝ (Vector dim))
  obtain ⟨spatial, repr⟩ := slicePreimage tangentMap (tube.center base) (tube.normal base) residual
    (tube.immersion base inside) unitCenter unitNormal orthog tangentCenter
    (tube.perpendicular base inside) residualCenter residualNormal
  change angularDiff tube.center base spatial = residual at repr
  have normIdentity : ‖residual‖ ^ 2 = inner ℝ motion (angularDiff tube.normal base spatial) -
      dir.1 * angularDiff tube.normalSpeed base spatial := calc
    _ = inner ℝ (angularDiff tube.center base spatial) residual := by
      rw [repr, real_inner_self_eq_norm_sq]
    _ = inner ℝ (angularDiff tube.center base spatial) normalMotion := by
      dsimp only [residual]
      rw [inner_add_right, real_inner_smul_right, tangentCenter, mul_zero, add_zero]
    _ = _ := mixedNormal tube inside dir spatial
  have boundShape := shape spatial
  have boundSpeed := speedGrad spatial
  rw [repr] at boundShape boundSpeed
  have boundInner := (le_abs_self _).trans (abs_real_inner_le_norm motion (angularDiff tube.normal base spatial))
  have boundProduct := neg_le_abs (dir.1 * angularDiff tube.normalSpeed base spatial)
  rw [abs_mul] at boundProduct
  have squared : ‖residual‖ ^ 2 ≤ curvature * (‖motion‖ + |dir.1|) * ‖residual‖ := by
    linarith only [normIdentity, boundInner, boundProduct,
      mul_le_mul_of_nonneg_left boundShape (norm_nonneg motion),
      mul_le_mul_of_nonneg_left boundSpeed (abs_nonneg dir.1)]
  rcases (norm_nonneg residual).eq_or_lt with zeroNorm | posNorm
  · rw [← zeroNorm]; positivity
  · by_contra! larger
    nlinarith only [squared, mul_pos (sub_pos.mpr larger) posNorm]

end Cartan.AngularCylinder.CenterDifferential

namespace Cartan.Proof

open Cartan.AngularCylinder Cartan.AngularCylinder.CenterDifferential

theorem angular_graph_center_differential_bound : Cartan.Spec.angular_graph_center_differential_bound := by
  intro dim tube base height curvature heightBound slope inside smoothHeight _ angleBound curvatureNonneg
    slopeNonneg slopeLt shape speedGrad intrinsic dir
  obtain ⟨unitCenter, unitNormal, orthog⟩ := tube.frame base inside
  have bound := graphLength (tube.center base) (tube.normal base) (fderiv ℝ tube.center base dir)
    (fderiv ℝ tube.normal base dir) dir.1 (height base) (fderiv ℝ height base dir) curvature heightBound
    unitCenter unitNormal orthog (frameDerivative tube inside dir).1 curvatureNonneg angleBound
    (normalResidual tube inside dir curvatureNonneg shape speedGrad)
  have metric := intrinsic dir
  rw [graphVelocity tube inside (smoothHeight.differentiableAt (by simp))] at metric
  have combined := metric.trans (mul_le_mul_of_nonneg_left bound slopeNonneg)
  rw [centerVelocity tube inside, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr slopeLt)]
  linarith only [combined]

end Cartan.Proof
