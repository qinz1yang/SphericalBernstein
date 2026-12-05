import Cartan.Lib.PhysicalChamberJets

noncomputable section

open scoped ContDiff InnerProductSpace

namespace Cartan.PhysicalVariationMeridian

def bivector (first second : Vec 4) : Vec 6 :=
  let minor := fun row col => first row * second col - first col * second row
  !₂[minor 0 1, minor 0 2, minor 0 3, minor 1 2, minor 1 3, minor 2 3]

theorem norm_bivector (first second : Vec 4) :
    ‖bivector first second‖ = √(inner ℝ first first * inner ℝ second second -
      inner ℝ first second * inner ℝ second first) := by
  rw [← Real.sqrt_sq (norm_nonneg (bivector first second))]
  congr 1
  simp [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_succ, bivector]
  ring

theorem contDiff_bivector : ContDiff ℝ 1 (fun pair : Vec 4 × Vec 4 => bivector pair.1 pair.2) := by
  apply contDiff_euclidean.mpr
  intro index
  fin_cases index <;> simp [bivector] <;> fun_prop

def orbitWeight (dim : ℕ) (point : Vec 4) : ℝ :=
  (∏ index, gap point.ofLp index) * point 2 ^ (dim - 1)

theorem sqrt_metric_det (dim : ℕ) (points : Field (Vec 4)) (beta label : ℝ) :
    √(physicalGeometry dim points beta label).metric.det =
      ‖bivector (derivAxis 0 points beta label) (derivAxis 1 points beta label)‖ := by
  rw [norm_bivector]
  simp [physicalGeometry, Matrix.det_fin_two]

theorem contDiff_orbitWeight (dim : ℕ) : ContDiff ℝ 1 (orbitWeight dim) := by
  unfold orbitWeight
  simp only [Fin.prod_univ_three]
  change ContDiff ℝ 1 (fun point : Vec 4 => point 0 * (point 0 + √3 * point 1) *
    (point 0 - √3 * point 1) * point 2 ^ (dim - 1))
  fun_prop

theorem density_eq (dim : ℕ) (points : Field (Vec 4)) (beta label : ℝ) :
    (physicalGeometry dim points beta label).density =
      ‖bivector (derivAxis 0 points beta label) (derivAxis 1 points beta label)‖ *
      orbitWeight dim (points beta label) := by
  rw [norm_bivector]
  simp [physicalGeometry, Matrix.det_fin_two, orbitWeight, mul_assoc]

end Cartan.PhysicalVariationMeridian
