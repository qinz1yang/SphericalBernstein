import Cartan.Lib.BoundedCellAverages
import Cartan.Lib.CylinderGridFaceMeans

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Cartan.SmoothCylinderCellCalculus

open CylinderGridFaceMeans BoundedCellAverages

theorem radial_deriv {height : Field ℝ} (smooth : ContDiff ℝ 1 height.uncurry) (time angle : ℝ) :
    HasDerivAt (fun arg => height arg angle) (fderiv ℝ height.uncurry (time, angle) (1, 0)) time := by
  have chain := HasFDerivAt.comp_hasDerivAt (l := height.uncurry) time
    (f := fun arg : ℝ => (arg, angle)) (smooth.differentiable (by simp) (time, angle)).hasFDerivAt
    ((hasDerivAt_id time).prodMk (hasDerivAt_const time angle))
  exact chain

theorem angular_deriv {height : Field ℝ} (smooth : ContDiff ℝ 1 height.uncurry) (time angle : ℝ) :
    HasDerivAt (height time) (fderiv ℝ height.uncurry (time, angle) (0, 1)) angle :=
  (smooth.differentiable (by simp) (time, angle)).hasFDerivAt.comp_hasDerivAt angle
    ((hasDerivAt_const angle time).prodMk (hasDerivAt_id angle))

theorem partial_eq {height : Field ℝ} (smooth : ContDiff ℝ 1 height.uncurry) (axis : Fin 2) (time angle : ℝ) :
    derivAxis axis height time angle = fderiv ℝ height.uncurry (time, angle) (if axis = 0 then (1, 0) else (0, 1)) := by
  unfold derivAxis
  split
  · exact (radial_deriv smooth _ _).deriv
  · exact (angular_deriv smooth _ _).deriv

theorem partial_cont {height : Field ℝ} (smooth : ContDiff ℝ 1 height.uncurry) (axis : Fin 2) :
    Continuous (derivAxis axis height).uncurry := by
  have cont := smooth.continuous_fderiv (by simp)
  change Continuous (fun point : ℝ × ℝ => derivAxis axis height point.1 point.2)
  simp only [partial_eq smooth]
  exact cont.clm_apply continuous_const

theorem normalize (cell : Cell .cylinder) (field : Field ℝ) :
    cell.average field = ∫ time in (0 : ℝ)..1, ∫ angle in (0 : ℝ)..1, density cell.col.val angle * field time angle := by
  rw [Cell.average, square_weight]
  by_cases focal : cell.col.val + 1 = 56
  · simp [squareIntegral, Cell.weight, Mesh.cols, density, focal, mul_assoc, intervalIntegral.integral_const_mul]
    ring
  · simp [squareIntegral, Cell.weight, Mesh.cols, density, focal]

theorem swap_cont {field : Field ℝ} (cont : Continuous field.uncurry) :
    squareIntegral field = ∫ angle in (0 : ℝ)..1, ∫ time in (0 : ℝ)..1, field time angle := by
  have swap := integral_integral_swap (integrable (ofContinuous field.uncurry cont))
  simpa only [squareIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    using swap

theorem density_cont (cell : Cell .cylinder) : Continuous (density cell.col.val) := by
  unfold density
  split <;> fun_prop

theorem density_nonneg (cell : Cell .cylinder) {angle : ℝ} (member : angle ∈ Icc (0 : ℝ) 1) :
    0 ≤ density cell.col.val angle := by
  unfold density
  split <;> linarith [member.2]

theorem normalize_swap (cell : Cell .cylinder) {field : Field ℝ} (cont : Continuous field.uncurry) :
    cell.average field = ∫ angle in (0 : ℝ)..1, density cell.col.val angle * ∫ time in (0 : ℝ)..1, field time angle := by
  rw [normalize]
  change squareIntegral (fun time angle => density cell.col.val angle * field time angle) = _
  rw [swap_cont]
  · simp only [intervalIntegral.integral_const_mul]
  · exact ((density_cont cell).comp continuous_snd).mul cont

theorem density_mass (cell : Cell .cylinder) : (∫ angle in (0 : ℝ)..1, density cell.col.val angle) = 1 := by
  simpa only [mean_eq, normalize, Subalgebra.coe_one, Pi.one_apply, mul_one,
    intervalIntegral.integral_const, sub_zero, one_smul] using mean_one cell

theorem product_mean (cell : Cell .cylinder) (radial angular : ℝ → ℝ) :
    cell.average (fun time angle => radial time * angular angle) =
      (∫ time in (0 : ℝ)..1, radial time) * ∫ angle in (0 : ℝ)..1, density cell.col.val angle * angular angle := by
  rw [normalize]
  simp_rw [mul_left_comm (density _ _) (radial _), intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

end Cartan.SmoothCylinderCellCalculus
