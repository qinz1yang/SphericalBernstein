import Cartan.Lib.AxialFocalWeightedEuler
import Cartan.Proof.folded_binding_open_euler_order.Lines

noncomputable section

open Set

namespace Cartan.PolarFaceContactOrder

open AxialFocalWeightedEuler (Density RegularDensity width)
open BindingOpenEuler (Plane Jet Hess vertical affine_second)

theorem slope_hessian_nonneg {domain : Set Plane} {density : Density} {mass : Plane → ℝ}
    (regular : RegularDensity domain density mass) {point : Plane} (member : point ∈ domain)
    {height : ℝ} (inside : |height| < width) (speed direction : Plane) :
    0 ≤ Hess density (point, height, speed) (vertical direction) (vertical direction) := by
  let curve := fun step : ℝ => ((point, height, speed + step • direction) : Jet)
  have start : curve 0 = (point, height, speed) := by simp [curve]
  have line (step : ℝ) : HasDerivAt curve (vertical direction) step :=
    (hasDerivAt_const step point).prodMk ((hasDerivAt_const step height).prodMk
      (by simpa using (((hasDerivAt_id' step).smul_const direction).const_add speed)))
  let chart : ℝ →ᵃ[ℝ] Plane := AffineMap.const ℝ ℝ speed +
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight direction).toAffineMap
  have convexLine : ConvexOn ℝ univ (fun step => density (curve step)) :=
    (regular.convex point member height inside).comp_affineMap chart
  have increasing : Monotone (deriv (fun step => density (curve step))) := by
    apply monotoneOn_univ.mp (convexLine.monotoneOn_deriv _)
    intro step _
    exact (((regular.smooth point member height inside _).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      step (line step)).differentiableAt
  rw [← affine_second (regular.smooth point member height inside speed) start line]
  exact increasing.deriv_nonneg

end Cartan.PolarFaceContactOrder
