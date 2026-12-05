import Cartan.Lib.CompactAxialLiftImage
import Cartan.Lib.CylinderLiftTestDirections

noncomputable section

open Filter Topology Set
open scoped InnerProductSpace

namespace Cartan.AxialOrbitCircleCurvature

open Round Axial Cylinder CompactAxialLiftImage

def radius (scale height : ℝ) : ℝ := (dilationLength scale height)⁻¹ * (height / Real.sqrt scale)

theorem lift_blocks {dim : ℕ} (scale : ℝ) (point : Space 7) (direction : Space dim) :
    liftPoint scale point direction = join (radius scale (axial point) • direction)
      ((dilationLength scale (axial point))⁻¹ • horizontal point) := by
  rw [liftPoint, smul_join, smul_smul, radius]

theorem circle_jet {dim : ℕ} (dimGe : 4 ≤ dim) {surface : Set (Sphere 6)} {point : Space 7}
    (member : point ∈ inSpace surface) (heightPos : 0 < axial point) {direction tangent : Space dim}
    (unit : ‖direction‖ = 1) (tangentUnit : ‖tangent‖ = 1) (perp : ⟪tangent, direction⟫_ℝ = 0) :
    let scale := parameter dim
    let rho := radius scale (axial point)
    SurfaceCurveJet (amb := dim + 6) (inSpace (lift dim surface)) (liftPoint scale point direction)
      (join tangent (0 : Space 6)) (join (rho⁻¹ • -direction) (0 : Space 6)) := by
  let scale := parameter dim
  let rho := radius scale (axial point)
  have bounds := parameter_bounds dimGe
  have nonzero : rho ≠ 0 := (mul_pos (inv_pos.mpr (dilation_pos bounds.1 bounds.2 _))
    (div_pos heightPos (Real.sqrt_pos.mpr bounds.1))).ne'
  let scaleMap : Space dim →L[ℝ] Space dim := rho • ContinuousLinearMap.id ℝ (Space dim)
  let back := (dilationLength scale (axial point))⁻¹ • horizontal point
  have raw : SurfaceCurveJet (amb := dim + 6) (inSpace (lift dim surface)) (liftPoint scale point direction)
      (join (rho • tangent) (0 : Space 6)) (join (rho • -direction) (0 : Space 6)) := by
    rw [lift_blocks]
    refine ⟨_, join_jet ((greatCircle_jet direction tangent).map scaleMap) (CurveJet.const back), ?_⟩
    apply Eventually.of_forall
    intro step
    exact lift_blocks scale point (greatCircle direction tangent step) ▸
      inSpace_liftPoint dimGe member heightPos.le _ (greatCircle_norm unit tangentUnit perp step)
  have accel : rho⁻¹ * rho⁻¹ * rho = rho⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ nonzero, mul_one]
  simpa only [smul_join, smul_smul, smul_zero, accel, inv_mul_cancel₀ nonzero, one_smul] using raw.reparam rho⁻¹

theorem summed_pairing {fiberDim : ℕ} (dimGe : 4 ≤ fiberDim + 1) {point : Space 7}
    (heightPos : 0 < axial point) (normal : Space 7) {direction : Space (fiberDim + 1)}
    (unit : ‖direction‖ = 1) :
    let scale := parameter (fiberDim + 1)
    let rho := radius scale (axial point)
    (fiberDim : ℝ) * ⟪join (rho⁻¹ • -direction) (0 : Space 6), liftNormal scale normal direction⟫_ℝ =
      -(dilationLength scale (axial point) / normalLength scale (axial normal) *
        (3 * axial normal / axial point)) := by
  let scale := parameter (fiberDim + 1)
  have dimNonzero : (fiberDim : ℝ) ≠ 0 := by exact_mod_cast (show fiberDim ≠ 0 by omega)
  have scaleTimes : (fiberDim : ℝ) * scale = 3 := by
    simp [scale, parameter, Nat.cast_add]
    field_simp
  have bounds := parameter_bounds dimGe
  have rootSq : (Real.sqrt scale) ^ 2 = scale := Real.sq_sqrt bounds.1.le
  dsimp only
  simp only [liftNormal, real_inner_smul_right, join_inner, real_inner_smul_left, inner_neg_left,
    real_inner_self_eq_norm_sq, unit, one_pow, neg_mul, mul_neg, mul_one, inner_zero_left, add_zero]
  simp only [radius, mul_inv_rev, inv_inv, inv_div, div_eq_mul_inv]
  change _ = -(dilationLength scale (axial point) * (normalLength scale (axial normal))⁻¹ *
    (3 * axial normal * (axial point)⁻¹))
  linear_combination -(dilationLength scale (axial point) * (normalLength scale (axial normal))⁻¹ *
    axial normal * (axial point)⁻¹) * ((fiberDim : ℝ) * rootSq + scaleTimes)

end Cartan.AxialOrbitCircleCurvature
