import Cartan.Lib.BindingCayleyColumns
import Cartan.Lib.FoldedSharpContinuation

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace Cartan.FoldedTubeDualCoordinate

open BindingCayleyColumns Folded SharpContinuation

theorem component_sq_le {size : ℕ} {metric : SqMat size} (regular : metric.PosDef)
    (covector : Coords size) (index : Fin size) :
    covector index ^ 2 ≤ metric index index * quadratic metric⁻¹ covector := by
  have solve : metric *ᵥ (metric⁻¹ *ᵥ covector) = covector := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr regular.det_pos.ne'), one_mulVec]
  have schwarz := regular.star_dotProduct_mulVec_mul_le (Pi.single index 1) (metric⁻¹ *ᵥ covector)
  simpa only [star_trivial, solve, single_dotProduct, one_mul, mulVec_single_one,
    Matrix.col, Matrix.transpose_apply, dotProduct_comm (metric⁻¹ *ᵥ covector) covector, quadratic, pow_two] using schwarz

theorem update_height (time label height arg : ℝ) :
    Function.update (center time label height) 2 arg = center time label arg := by
  funext index
  fin_cases index <;> simp [center, Function.update]

theorem update_label (time label height arg : ℝ) :
    Function.update (center time label height) 1 arg = center time arg height := by
  funext index
  fin_cases index <;> simp [center, Function.update]

def heightVelocity (points : Field (Vec 3)) (time label height : ℝ) :=
  (-Real.sin height) • points time label + Real.cos height • sliceNormal points time label

theorem height_derivative (points : Field (Vec 3)) (time label height : ℝ) :
    HasDerivAt (parallelSlice points time label) (heightVelocity points time label height) height :=
  ((Real.hasDerivAt_cos height).smul_const (points time label)).add
    ((Real.hasDerivAt_sin height).smul_const (sliceNormal points time label))

theorem height_column (points : Field (Vec 3)) (time label height : ℝ) :
    coordinateDeriv (tubeChart points) (center time label height) 2 =
      insertMeridian (heightVelocity points time label height) := by
  change deriv (fun arg => tubeChart points (Function.update (center time label height) 2 arg)) height = _
  simp only [update_height, chart_center]
  exact (insertMeridian.hasFDerivAt.comp_hasDerivAt height (height_derivative ..)).deriv

theorem label_column {points : Field (Vec 3)} {time label height : ℝ}
    (existsDeriv : DifferentiableAt ℝ (fun arg => parallelSlice points time arg height) label) :
    coordinateDeriv (tubeChart points) (center time label height) 1 =
      insertMeridian (deriv (fun arg => parallelSlice points time arg height) label) := by
  change deriv (fun arg => tubeChart points (Function.update (center time label height) 1 arg)) label = _
  simp only [update_label, chart_center]
  exact (insertMeridian.hasFDerivAt.comp_hasDerivAt label existsDeriv.hasDerivAt).deriv

theorem derivative_bound_of_metric {dim : ℕ} {sectionMap : Field (Vec 4)} {force : Vec (dim + 6) → ℝ}
    {axis : Vec dim} {time label height tolerance : ℝ}
    (positive : 0 ≤ tolerance) (small : tolerance ≤ 1 / 65536)
    (regular : (tubeMetric (sectionSlice sectionMap) (parameter dim) (center time label height)).PosDef)
    (unit : ‖heightVelocity (sectionSlice sectionMap) time label height‖ = 1)
    (gradient : quadratic (tubeMetric (sectionSlice sectionMap) (parameter dim) (center time label height))⁻¹
      (coordinateDeriv (volumeError (parameter dim) sectionMap force axis) (center time label height)) < tolerance ^ 2) :
    |deriv (fun amp => volumeError (parameter dim) sectionMap force axis (center time label amp)) height| ≤
      √(1 + (measureSlice (sectionSlice sectionMap) (parameter dim) time label).speed ^ 2) / 65536 := by
  have bound := component_sq_le regular (coordinateDeriv (volumeError (parameter dim) sectionMap force axis)
    (center time label height)) 2
  have diagonal : tubeMetric (sectionSlice sectionMap) (parameter dim) (center time label height) 2 2 = 1 := by
    unfold tubeMetric
    rw [Matrix.of_apply, height_column, inner_insert, real_inner_self_eq_norm_sq, unit]
    norm_num
  rw [diagonal, one_mul] at bound
  have jacobian : (1 : ℝ) ≤ √(1 + (measureSlice (sectionSlice sectionMap) (parameter dim) time label).speed ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith only [sq_nonneg (measureSlice (sectionSlice sectionMap) (parameter dim) time label).speed])
  have magnitude := (sq_le_sq₀ (abs_nonneg _) positive).mp ((sq_abs _).trans_le (bound.trans gradient.le))
  simpa only [coordinateDeriv, update_height, show center time label height 2 = height from rfl] using
    magnitude.trans (small.trans (div_le_div_of_nonneg_right jacobian (by norm_num : (0 : ℝ) ≤ 65536)))

end Cartan.FoldedTubeDualCoordinate
