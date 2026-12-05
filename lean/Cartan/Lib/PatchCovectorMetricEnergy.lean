import Cartan.Lib.AngularFrameArea
import Cartan.Lib.NormalTubePatch

noncomputable section

open Cartan.Round Cartan.Angular Matrix Filter Topology
open scoped InnerProductSpace Matrix ContDiff

namespace Cartan.PatchCovectorMetricEnergy

variable {dim amb : ℕ}

def squared (chart : Space dim → Space amb) (field : Space dim → ℝ) (base : Space dim) : ℝ :=
  ∑ row, ∑ col, first field base row * (metric chart base)⁻¹ row col * first field base col

theorem squared_eq_dot (chart : Space dim → Space amb) (field : Space dim → ℝ) (base : Space dim) :
    squared chart field base = first field base ⬝ᵥ ((metric chart base)⁻¹ *ᵥ first field base) := by
  simp [squared, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

theorem squared_nonneg (chart : Space dim → Space amb) (field : Space dim → ℝ) (base : Space dim) :
    0 ≤ squared chart field base := by
  rw [squared_eq_dot]
  change 0 ≤ first field base ⬝ᵥ ((gram ℝ (first chart base))⁻¹ *ᵥ first field base)
  have pos := (posSemidef_gram (𝕜 := ℝ) (first chart base)).inv.dotProduct_mulVec_nonneg (first field base)
  simpa only [star_trivial] using pos

theorem squared_smooth {chart : Space dim → Space amb} {field : Space dim → ℝ} {base : Space dim}
    (smooth : ContDiffAt ℝ ∞ chart base) (scalar : ContDiffAt ℝ ∞ field base)
    (injective : Function.Injective (fderiv ℝ chart base)) :
    ContDiffAt ℝ ∞ (squared chart field) base := by
  have frame (index : Fin dim) : ContDiffAt ℝ ∞ (fun coord => first chart coord index) base :=
    (smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have coeff (index : Fin dim) : ContDiffAt ℝ ∞ (fun coord => first field coord index) base :=
    (scalar.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have entries (row col : Fin dim) : ContDiffAt ℝ ∞ (fun coord => metric chart coord row col) base :=
    (frame row).inner ℝ (frame col)
  exact ContDiffAt.sum fun row _ => ContDiffAt.sum fun col _ =>
    ((coeff row).mul (contDiffAt_coordinateInv entries (metric_det_pos injective).ne' row col)).mul (coeff col)

private def differentialMatrix (linear : Space dim →L[ℝ] Space dim) : Square dim :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin dim) ℝ).toBasis (EuclideanSpace.basisFun (Fin dim) ℝ).toBasis linear.toLinearMap

private theorem differentialMatrix_apply (linear : Space dim →L[ℝ] Space dim) (row col : Fin dim) :
    differentialMatrix linear row col = linear (axis col) row := by
  simp [differentialMatrix, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, axis]

private theorem first_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {field : Space dim → E} {transition : Space dim → Space dim} {base : Space dim}
    (diff : DifferentiableAt ℝ field (transition base)) (coordDiff : DifferentiableAt ℝ transition base)
    (index : Fin dim) : first (field ∘ transition) base index =
      ∑ row, differentialMatrix (fderiv ℝ transition base) row index • first field (transition base) row := by
  simp only [first, fderiv_comp base diff coordDiff, ContinuousLinearMap.comp_apply, differentialMatrix_apply]
  exact NormalTube.clm_apply_eq_sum _ _

private theorem quadratic_reframe (original change : Square dim) (unit : IsUnit change.det)
    (covector : Fin dim → ℝ) :
    (changeᵀ *ᵥ covector) ⬝ᵥ ((changeᵀ * original * change)⁻¹ *ᵥ (changeᵀ *ᵥ covector)) =
      covector ⬝ᵥ (original⁻¹ *ᵥ covector) := by
  have transUnit : IsUnit changeᵀ.det := by rwa [det_transpose]
  have transformed : (changeᵀ * original * change)⁻¹ *ᵥ (changeᵀ *ᵥ covector) =
      change⁻¹ *ᵥ (original⁻¹ *ᵥ covector) := by
    simp only [Matrix.mul_inv_rev, ← mulVec_mulVec]
    rw [mulVec_mulVec covector, nonsing_inv_mul _ transUnit, one_mulVec]
  rw [transformed, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]

theorem squared_comp {chart : Space dim → Space amb} {field : Space dim → ℝ}
    {transition : Space dim → Space dim} {base : Space dim}
    (chartDiff : DifferentiableAt ℝ chart (transition base)) (fieldDiff : DifferentiableAt ℝ field (transition base))
    (coordDiff : DifferentiableAt ℝ transition base) (injective : Function.Injective (fderiv ℝ transition base)) :
    squared (chart ∘ transition) (field ∘ transition) base = squared chart field (transition base) := by
  let change := differentialMatrix (fderiv ℝ transition base)
  let basis := (EuclideanSpace.basisFun (Fin dim) ℝ).toBasis
  let equiv := (fderiv ℝ transition base).toLinearMap.linearEquivOfInjective injective rfl
  have unit : IsUnit change.det := equiv.isUnit_det basis basis
  have frame : first (chart ∘ transition) base = reframe (first chart (transition base)) change :=
    funext (first_comp chartDiff coordDiff)
  have scalar : first (field ∘ transition) base = changeᵀ *ᵥ first field (transition base) :=
    funext (first_comp fieldDiff coordDiff)
  have metricEq : metric (chart ∘ transition) base = changeᵀ * metric chart (transition base) * change := by
    change gram ℝ (first (chart ∘ transition) base) = _
    rw [frame, gram_reframe]
    rfl
  rw [squared_eq_dot, squared_eq_dot, scalar, metricEq]
  exact quadratic_reframe _ change unit _

theorem squared_congr {left right : Space dim → Space amb} {field other : Space dim → ℝ}
    {base : Space dim} (charts : left =ᶠ[𝓝 base] right) (fields : field =ᶠ[𝓝 base] other) :
    squared left field base = squared right other base := by
  have metricEq : metric left base = metric right base := by
    ext row col
    simp only [metric, first, charts.fderiv_eq]
  simp only [squared, metricEq, first, fields.fderiv_eq]

end Cartan.PatchCovectorMetricEnergy
