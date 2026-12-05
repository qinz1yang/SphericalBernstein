import Cartan.Lib.SmoothCylinderCellCalculus
import Cartan.Lib.CylinderIntervalVariance

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Cartan.CylinderProductVariance

open BoundedCellAverages SmoothCylinderCellCalculus CylinderGridFaceMeans CylinderIntervalVariance

theorem two_anchor_errors (cell : Cell .cylinder) (height radial angular : Observable)
    (indep : mean cell (radial * angular) = mean cell radial * mean cell angular) :
    mean cell ((height - constant (mean cell height)) ^ 2) ≤
      mean cell ((height - radial) ^ 2) + mean cell ((height - angular) ^ 2) := by
  let center := mean cell radial + mean cell angular - mean cell height
  have nonneg := mean_nonneg cell (field := (height - radial - angular + constant center) ^ 2)
    (fun point _ => sq_nonneg _)
  have formula (field : Observable) (scalar : ℝ) : mean cell (field * constant scalar) = mean cell field * scalar := by
    rw [mul_comm, constant, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have square (scalar : ℝ) : mean cell (constant scalar ^ 2) = scalar ^ 2 := by
    rw [constant, ← map_pow, ← constant, mean_constant]
  simp only [sub_sq, add_sq, mul_sub, sub_mul, mul_add, add_mul, two_mul, map_add, map_sub,
    formula, square, indep] at nonneg ⊢
  dsimp [center] at nonneg
  nlinarith [sq_nonneg (mean cell height - mean cell radial), sq_nonneg (mean cell height - mean cell angular)]

def angularAnchor (cell : Cell .cylinder) : ℝ := if cell.col.val + 1 = 56 then 2/5 else 1/2

def angularConstant (cell : Cell .cylinder) : ℝ := if cell.col.val + 1 = 56 then 3/16 else 1/8

private theorem radial_error (cell : Cell .cylinder) {height : Field ℝ} (smooth : ContDiff ℝ 1 height.uncurry) :
    cell.average (fun time angle => (height time angle - height (1/2) angle) ^ 2) ≤
      (1/8 : ℝ) * cell.average (fun time angle => derivAxis 0 height time angle ^ 2) := by
  have hc := smooth.continuous
  have hd := partial_cont smooth 0
  have hsq : Continuous (fun point : ℝ × ℝ => derivAxis 0 height point.1 point.2 ^ 2) := by
    convert hd.pow 2 using 1
    funext point
    simp [Function.uncurry]
  have residual : Continuous (fun point : ℝ × ℝ => (height point.1 point.2 - height (1/2) point.2) ^ 2) :=
    (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).pow 2
  rw [normalize_swap cell (field := fun time angle => (height time angle - height (1/2) angle) ^ 2) residual,
    normalize_swap cell (field := fun time angle => derivAxis 0 height time angle ^ 2) hsq,
    ← intervalIntegral.integral_const_mul]
  have int_cont (field : Field ℝ) (cont : Continuous field.uncurry) :
      Continuous (fun angle => ∫ time in (0 : ℝ)..1, field time angle) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun angle time => field time angle)
      (cont.comp continuous_swap) 0 1
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact ((density_cont cell).mul (int_cont (fun time angle => (height time angle - height (1/2) angle) ^ 2) residual)).intervalIntegrable _ _
  · exact (continuous_const.mul ((density_cont cell).mul
      (int_cont (fun time angle => derivAxis 0 height time angle ^ 2) hsq))).intervalIntegrable _ _
  · intro angle ha
    have step := uniform_anchor (height := fun time => height time angle) (slope := fun time => derivAxis 0 height time angle)
      (fun time => by simpa [partial_eq smooth] using radial_deriv smooth time angle)
      (hd.comp (continuous_id.prodMk continuous_const))
    linarith [mul_le_mul_of_nonneg_left step (density_nonneg cell ha)]

private theorem angular_error (cell : Cell .cylinder) {height : Field ℝ} (smooth : ContDiff ℝ 1 height.uncurry) :
    cell.average (fun time angle => (height time angle - height time (angularAnchor cell)) ^ 2) ≤
      angularConstant cell * cell.average (fun time angle => derivAxis 1 height time angle ^ 2) := by
  have hc := smooth.continuous
  have hd := partial_cont smooth 1
  rw [normalize, normalize, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun time angle => density cell.col.val angle * (height time angle - height time (angularAnchor cell)) ^ 2)
      (by
        change Continuous (fun point : ℝ × ℝ => _)
        convert ((density_cont cell).comp continuous_snd).mul ((hc.sub
          (hc.comp (continuous_fst.prodMk (continuous_const (y := angularAnchor cell))))).pow 2) using 1
        funext point
        simp [Function.uncurry]) 0 1
  · apply Continuous.intervalIntegrable
    exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun time angle => density cell.col.val angle * derivAxis 1 height time angle ^ 2)
      (by
        convert ((density_cont cell).comp continuous_snd).mul (hd.pow 2) using 1
        funext point
        simp [Function.uncurry]) 0 1)
  · intro time _
    have der (angle : ℝ) : HasDerivAt (height time) (derivAxis 1 height time angle) angle := by
      simpa [partial_eq smooth] using angular_deriv smooth time angle
    have cont : Continuous (derivAxis 1 height time) := hd.comp (continuous_const.prodMk continuous_id)
    by_cases focal : cell.col.val + 1 = 56
    · simp only [density, angularAnchor, angularConstant, focal, ↓reduceIte, mul_assoc, intervalIntegral.integral_const_mul]
      linarith [focal_anchor der cont]
    · simpa [density, angularAnchor, angularConstant, focal] using uniform_anchor der cont

theorem variance_bound (cell : Cell .cylinder) {height : Field ℝ} (smooth : ContDiff ℝ 1 height.uncurry) :
    cell.average (fun time angle => (height time angle - cell.average height) ^ 2) ≤
      (1/8 : ℝ) * cell.average (fun time angle => derivAxis 0 height time angle ^ 2) +
      angularConstant cell * cell.average (fun time angle => derivAxis 1 height time angle ^ 2) := by
  let radial := fun time : ℝ => height time (angularAnchor cell)
  let angular := fun angle : ℝ => height (1/2) angle
  let heightObs := ofContinuous height.uncurry smooth.continuous
  let radialObs := ofContinuous (fun point : ℝ × ℝ => radial point.1) (smooth.continuous.comp (continuous_fst.prodMk continuous_const))
  let angleObs := ofContinuous (fun point : ℝ × ℝ => angular point.2) (smooth.continuous.comp (continuous_const.prodMk continuous_snd))
  have indep : mean cell (radialObs * angleObs) = mean cell radialObs * mean cell angleObs := by
    simp only [mean_eq]
    change cell.average (fun time angle => radial time * angular angle) =
      cell.average (fun time _ => radial time) * cell.average (fun _ angle => angular angle)
    rw [product_mean, normalize, normalize]
    simp_rw [intervalIntegral.integral_mul_const, density_mass, one_mul]
    simp
  have result := two_anchor_errors cell heightObs radialObs angleObs indep
  simp only [mean_eq] at result
  refine result.trans ?_
  rw [add_comm]
  exact add_le_add (radial_error cell smooth) (angular_error cell smooth)

end Cartan.CylinderProductVariance
