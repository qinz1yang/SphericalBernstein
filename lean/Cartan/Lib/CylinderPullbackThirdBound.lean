import Cartan.Lib.CylinderHeightCoordinateTensors
import Cartan.Lib.ThirdCovectorContraction

noncomputable section

open Matrix
open scoped ContDiff InnerProductSpace

namespace Cartan.CylinderPullbackThirdBound

open AngularCylinder CylinderHeightCoordinateTensors CylinderCoordinateGramJets CylinderTangentGramExpansion
open FoldedSharpDistanceCharts

theorem third_bound {chart : Coords 6 → Point 6} {field : Point 6 → ℝ} {metric : Coords 6 → SqMat 6}
    {pos : Coords 6} (patch : Patch chart field metric pos) (positive : (metric pos).PosDef)
    {bound : ℝ} (nonneg : 0 ≤ bound) (size : heightThirdSq metric pos ≤ bound ^ 2) :
    thirdBound field (chart pos) bound := by
  intro first second last secondTan lastTan
  let basis := column chart pos
  let coeff := fun vec : Point 6 => (metric pos)⁻¹ *ᵥ (fun row => pairing (basis row) vec)
  let form := fderiv ℝ (Contact.hessianMap field) (chart pos)
  have expand (vec : Point 6) : tangent (chart pos) vec = ∑ index, coeff vec index • basis index :=
    projected_expansion patch.unit.self_of_nhds patch.columns_tangent patch.entries patch.rank vec
  have normEq (vec : Point 6) : quadratic (metric pos) (coeff vec) = length (tangent (chart pos) vec) ^ 2 := by
    rw [expand]; exact length_expansion patch.entries _
  have firstSum (left right : Point 6) : form (∑ index, coeff first index • basis index) left right =
      ∑ index, coeff first index * form (basis index) left right := by
    simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
  have secondSum (index : Fin 6) (right : Point 6) : form (basis index) (∑ row, coeff second row • basis row) right =
      ∑ row, coeff second row * form (basis index) (basis row) right := by
    simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
  have lastSum (index row : Fin 6) : form (basis index) (basis row) (∑ col, coeff last col • basis col) =
      ∑ col, coeff last col * heightThird metric pos index row col := by
    simp only [map_sum, map_smul, smul_eq_mul, patch.third_entry, form, basis]
  have secondEq := (tangent_fixed secondTan).symm.trans (expand second)
  have lastEq := (tangent_fixed lastTan).symm.trans (expand last)
  have value : third field (chart pos) first second last =
      ∑ index, ∑ row, ∑ col, coeff first index * coeff second row * coeff last col * heightThird metric pos index row col := by
    calc
      _ = third field (chart pos) (tangent (chart pos) first) second last := by
        simp only [third, tangent_fixed (tangent_mem patch.unit.self_of_nhds first)]
      _ = form (tangent (chart pos) first) second last :=
        Contact.third_eq_form patch.regular.self_of_nhds (tangent_mem patch.unit.self_of_nhds first) second last
      _ = form (∑ index, coeff first index • basis index) (∑ row, coeff second row • basis row)
          (∑ col, coeff last col • basis col) := by
            rw [expand first]
            exact congrArg₂ (form (∑ index, coeff first index • basis index) · ·) secondEq lastEq
      _ = _ := by simp only [firstSum, secondSum, lastSum, Finset.mul_sum, mul_assoc]
  have estimate := ThirdCovectorContraction.evaluation_sq_le (metric pos) positive (heightThird metric pos)
    (coeff first) (coeff second) (coeff last)
  change _ ≤ heightThirdSq metric pos * _ at estimate
  rw [← value, normEq, normEq, normEq, tangent_fixed secondTan, tangent_fixed lastTan] at estimate
  have firstLength := length_nonneg (tangent (chart pos) first)
  have secondLength := length_nonneg second
  have lastLength := length_nonneg last
  have boundEval : |third field (chart pos) first second last| ≤ bound * length (tangent (chart pos) first) * length second * length last := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    refine estimate.trans ((mul_le_mul_of_nonneg_right size (by positivity)).trans_eq ?_)
    ring
  exact boundEval.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (projected_length_le patch.unit.self_of_nhds first) nonneg) secondLength) lastLength)

end Cartan.CylinderPullbackThirdBound
