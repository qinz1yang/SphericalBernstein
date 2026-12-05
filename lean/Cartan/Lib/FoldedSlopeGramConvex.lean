import Cartan.Defs

noncomputable section

namespace Cartan.FoldedSlopeGramConvex

open Set
open scoped InnerProductSpace

def slopeArea (radial angular ray : Vec 3) (rate : ℝ) (slope : ℝ × ℝ) : ℝ :=
  let velocity := rate • (radial + slope.1 • ray)
  let tangent := angular + slope.2 • ray
  √((1 + ‖velocity‖ ^ 2) * ‖tangent‖ ^ 2 - ⟪velocity, tangent⟫_ℝ ^ 2)

private theorem gram_norm (velocity tangent : Vec 3) :
    √((1 + ‖velocity‖ ^ 2) * ‖tangent‖ ^ 2 - ⟪velocity, tangent⟫_ℝ ^ 2) =
      ‖WithLp.toLp 2 (tangent, crossVec velocity tangent)‖ := by
  have dot (first second : Vec 3) : first.ofLp ⬝ᵥ second.ofLp = ⟪first, second⟫_ℝ := by
    rw [real_inner_comm second first, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have square := cross_dot_cross velocity.ofLp tangent.ofLp velocity.ofLp tangent.ofLp
  change (crossVec velocity tangent).ofLp ⬝ᵥ (crossVec velocity tangent).ofLp = _ at square
  simp only [dot, real_inner_self_eq_norm_sq] at square
  rw [real_inner_comm velocity tangent] at square
  rw [WithLp.prod_norm_eq_of_L2]
  change √_ = √(‖tangent‖ ^ 2 + ‖crossVec velocity tangent‖ ^ 2)
  rw [square]
  congr 1
  ring

theorem gram_slope_convex (radial angular ray : Vec 3) (rate : ℝ) :
    ConvexOn ℝ univ (slopeArea radial angular ray rate) := by
  let base := WithLp.toLp 2 (angular, rate • crossVec radial angular)
  let first := WithLp.toLp 2 ((0 : Vec 3), rate • crossVec ray angular)
  let second := WithLp.toLp 2 (ray, rate • crossVec radial ray)
  let linear := (LinearMap.fst ℝ ℝ ℝ).smulRight first + (LinearMap.snd ℝ ℝ ℝ).smulRight second
  let chart := AffineMap.const ℝ (ℝ × ℝ) base + linear.toAffineMap
  have representation : slopeArea radial angular ray rate = norm ∘ chart := by
    funext slope
    rw [slopeArea, gram_norm]
    apply congrArg norm
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change angular + slope.2 • ray = angular + (slope.1 • (0 : Vec 3) + slope.2 • ray)
      simp
    · change crossVec (rate • (radial + slope.1 • ray)) (angular + slope.2 • ray) =
        rate • crossVec radial angular + (slope.1 • rate • crossVec ray angular +
          slope.2 • rate • crossVec radial ray)
      ext index
      fin_cases index <;> simp [crossVec, cross_apply, PiLp.smul_apply, PiLp.add_apply] <;> ring
  rw [representation]
  exact (convexOn_norm convex_univ).comp_affineMap chart

end Cartan.FoldedSlopeGramConvex
