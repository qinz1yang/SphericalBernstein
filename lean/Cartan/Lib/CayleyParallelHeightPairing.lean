import Cartan.Lib.CoreSlabMeridianRates
import Cartan.Lib.FoldedTubeDualCoordinate

noncomputable section

open scoped InnerProductSpace

namespace Cartan.CayleyParallelHeightPairing

open BindingCayleyColumns FoldedContactGram CoreSlabMeridianRates

theorem height_pairings {points : Field (Vec 3)} {param time label : ℝ}
    (frame : Frame points param time label) (positive : 0 < param) (height : ℝ) :
    let coord := center time label height
    let normal := insertMeridian (ray points time label height)
    let speed := (measureSlice points param time label).speed
    ⟪normal, normal⟫_ℝ = 1 ∧ ∀ index, ⟪coordinateDeriv (tubeChart points) coord index, normal⟫_ℝ +
      (if index = 0 then (timeRate param (coord 0))⁻¹ else 0) * (-speed) =
        (Pi.single 2 1 : Coords 6) index := by
  let normal := ray points time label height
  let along := tangent points time label
  let speed := (measureSlice points param time label).speed
  let rate := timeRate param time
  have unit : ⟪normal, normal⟫_ℝ = 1 := by
    dsimp only [normal, ray]
    rw [real_inner_self_eq_norm_sq, norm_add_sq_real, real_inner_smul_left,
      real_inner_smul_right, frame.pointNormal, norm_smul, norm_smul, frame.pointUnit, frame.normalUnit]
    simp [Real.norm_eq_abs, sq_abs]
  have perp : ⟪along, normal⟫_ℝ = 0 := by
    rw [real_inner_comm]
    simp [along, normal, ray, inner_add_left, real_inner_smul_left, frame.pointTangent, frame.normalTangent]
  refine ⟨(inner_insert _ _).trans unit, fun index => ?_⟩
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ index
  · intro active
    fin_cases active
    · have update (arg : ℝ) : Function.update (center time label height) 0 arg = center arg label height := by
        funext col
        fin_cases col <;> rfl
      have timeCol : coordinateDeriv (tubeChart points) (center time label height) 0 =
          insertMeridian (rate⁻¹ • (speed • normal + slideAt points param time label height • along)) := by
        change deriv (fun arg => tubeChart points (Function.update (center time label height) 0 arg)) time = _
        simp only [update, chart_center]
        exact (insertMeridian.hasFDerivAt.comp_hasDerivAt time (radial_derivative frame positive height)).deriv
      change ⟪coordinateDeriv (tubeChart points) (center time label height) 0, insertMeridian normal⟫_ℝ +
        rate⁻¹ * (-speed) = 0
      rw [timeCol, inner_insert]
      simp only [real_inner_smul_left, inner_add_left, unit, perp, mul_one, mul_zero, add_zero]
      ring
    · change ⟪coordinateDeriv (tubeChart points) (center time label height) 1, insertMeridian normal⟫_ℝ +
        0 * (-speed) = 0
      have labelJet := angular_derivative frame height
      rw [FoldedTubeDualCoordinate.label_column labelJet.differentiableAt, inner_insert,
        labelJet.deriv, real_inner_smul_left, perp]
      ring
    · change ⟪coordinateDeriv (tubeChart points) (center time label height) 2, insertMeridian normal⟫_ℝ +
        0 * (-speed) = 1
      rw [FoldedTubeDualCoordinate.height_column, inner_insert]
      change ⟪normal, normal⟫_ℝ + 0 * (-speed) = 1
      rw [unit, zero_mul, add_zero]
  · intro orbit
    rw [orbit_orthogonal]
    fin_cases orbit <;> change 0 + 0 * (-speed) = 0 <;> ring

end Cartan.CayleyParallelHeightPairing
