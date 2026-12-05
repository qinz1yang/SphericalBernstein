import Cartan.Defs

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace Cartan.FoldedTubeHeightPairing

theorem metric_posDef_of_kernel {points : Field (Vec 3)} {param : ℝ} {coord : Coords 6}
    (rate : timeRate param (coord 0) ≠ 0)
    (rank : ∀ weights : Coords 6, weights 0 = 0 →
      (∑ index, weights index • coordinateDeriv (tubeChart points) coord index) = 0 → weights = 0) :
    (tubeMetric points param coord).PosDef := by
  let spatial := coordinateDeriv (tubeChart points) coord
  let clock : Coords 6 := fun index => if index = 0 then (timeRate param (coord 0))⁻¹ else 0
  have split : tubeMetric points param coord = gram ℝ spatial + gram ℝ clock := by
    ext row col
    simp only [tubeMetric, of_apply, Matrix.add_apply, gram_apply, spatial, clock, Real.inner_apply]
    by_cases first : row = 0 <;> by_cases second : col = 0 <;> simp [first, second, sq]
  rw [split]
  apply posDef_iff_dotProduct_mulVec.mpr
  refine ⟨(isHermitian_gram ℝ spatial).add (isHermitian_gram ℝ clock), ?_⟩
  intro weights nonzero
  rw [add_mulVec, dotProduct_add, star_dotProduct_gram_mulVec, star_dotProduct_gram_mulVec,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have clock_sum : (∑ index, weights index • clock index) = weights 0 * (timeRate param (coord 0))⁻¹ := by
    simp [clock, smul_eq_mul, mul_ite]
  rw [clock_sum]
  by_cases first : weights 0 = 0
  · have nonzeroSpatial : (∑ index, weights index • spatial index) ≠ 0 :=
      fun vanishes => nonzero (rank weights first vanishes)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr nonzeroSpatial)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero first (inv_ne_zero rate))))

theorem component_sq_le {size : ℕ} {metric : SqMat size} (positive : metric.PosDef)
    (covector : Coords size) (index : Fin size) (unit : metric index index = 1) :
    (covector index) ^ 2 ≤ quadratic metric⁻¹ covector := by
  let raised := metric⁻¹ *ᵥ covector
  have solve : metric *ᵥ raised = covector := by
    rw [show raised = _ from rfl, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr positive.det_pos.ne'), one_mulVec]
  have bound := positive.star_dotProduct_mulVec_mul_le (Pi.single index (1 : ℝ)) raised
  simp only [star_trivial, solve, mulVec_single_one, single_one_dotProduct, Matrix.col_apply,
    unit, one_mul] at bound
  rw [quadratic, dotProduct_comm]
  simpa only [sq] using bound

end Cartan.FoldedTubeHeightPairing
