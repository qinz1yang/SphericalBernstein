import Cartan.Lib.FoldedCayleyTensorCongruence
import Cartan.Lib.FoldedSharpDistanceCharts

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedCayleyReflectedTensors

open FoldedSharpDistanceCharts FoldedCayleySignedCoordinates FoldedCayleyTensorCongruence

variable {metric : Coords 6 → SqMat 6} (law : Transforms metric 1)

include law

theorem christoffel_reflect (point : Coords 6) (upper first second : Fin 6) :
    christoffel metric (reflectCoord point) upper first second =
      (coordSign upper * coordSign first * coordSign second) *
        christoffel metric point (indexPerm upper) (indexPerm first) (indexPerm second) := by
  unfold christoffel
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv indexPerm _ _ fun lower => ?_
  simp only [inverse_transform law, derivative_transform (by norm_num : (1 : ℝ) ^ 2 = 1) law, one_mul]
  ring_nf
  simp only [sign_square, mul_one]

theorem hessian_reflect : Transforms (heightHessian metric) (-1) := by
  intro point first second
  simp only [heightHessian, Matrix.of_apply, christoffel_reflect law]
  have heightSign : coordSign 2 = -1 := by norm_num [coordSign]
  have heightFixed : indexPerm 2 = 2 := by decide
  rw [heightSign, heightFixed]
  ring

theorem third_reflect (point : Coords 6) (axis first second : Fin 6) :
    heightThird metric (reflectCoord point) axis first second =
      -(coordSign axis * coordSign first * coordSign second) *
        heightThird metric point (indexPerm axis) (indexPerm first) (indexPerm second) := by
  unfold heightThird
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · rw [derivative_transform (by norm_num : (-1 : ℝ) ^ 2 = 1) (hessian_reflect law)]
    ring
  · refine Fintype.sum_equiv indexPerm _ _ fun slot => ?_
    simp only [christoffel_reflect law, hessian_reflect law point]
    ring_nf
    simp only [sign_square, one_mul]

theorem third_square_reflect (point : Coords 6) :
    heightThirdSq metric (reflectCoord point) = heightThirdSq metric point := by
  unfold heightThirdSq
  dsimp only
  iterate 6 refine Fintype.sum_equiv indexPerm _ _ fun slot => ?_
  simp only [inverse_transform law, third_reflect law]
  ring_nf
  simp only [sign_square, one_mul, mul_one]

theorem bounds_reflect {point : Coords 6} {speed curvature thirdSize : ℝ}
    (bounds : BoundsAt metric point speed curvature thirdSize) :
    BoundsAt metric (reflectCoord point) speed curvature thirdSize := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inverse_transform law]
    have fixed : indexPerm 2 = 2 := by decide
    simpa only [← sq, sign_square, one_mul, fixed] using bounds.speed_sq
  · intro weights
    have metricForm := quadratic_transform law point (reflectCoord weights)
    have hessForm := quadratic_transform (hessian_reflect law) point (reflectCoord weights)
    rw [reflect_twice, one_mul] at metricForm
    rw [reflect_twice, neg_one_mul] at hessForm
    rw [metricForm, hessForm, abs_neg]
    exact bounds.hessian (reflectCoord weights)
  · rw [third_square_reflect law]
    exact bounds.third_sq

end Cartan.FoldedCayleyReflectedTensors
