import Cartan.Lib.PhysicalDistanceBochnerForms

noncomputable section

open scoped InnerProductSpace

namespace Cartan.GaussFrameAbsorption

variable {ambient : Type*} [NormedAddCommGroup ambient] [InnerProductSpace ℝ ambient]
    [FiniteDimensional ℝ ambient]

private theorem functional_parseval {index : Type*} [Fintype index]
    (basis : OrthonormalBasis index ℝ ambient) (form : ambient →L[ℝ] ℝ) :
    ∑ row, form (basis row) ^ 2 = ‖form‖ ^ 2 := by
  simpa only [InnerProductSpace.toDual_symm_apply, LinearIsometryEquiv.norm_map] using
    basis.sum_sq_inner_left ((InnerProductSpace.toDual ℝ ambient).symm form)

private theorem contraction_bound {index : Type*} [Fintype index]
    (basis : OrthonormalBasis index ℝ ambient) (form : ambient →L[ℝ] ℝ) (vec : ambient) :
    form vec ^ 2 ≤ (∑ row, form (basis row) ^ 2) * ‖vec‖ ^ 2 := by
  rw [functional_parseval]
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (form.le_opNorm vec) 2

theorem absorb (space : Submodule ℝ ambient) (slope : space) (curvature : ambient)
    (leaf : ambient →L[ℝ] ambient →L[ℝ] ℝ) (bend : ambient →L[ℝ] ambient →L[ℝ] ambient)
    (reading : ambient →L[ℝ] ℝ) (small : ‖slope‖ ^ 2 ≤ (1 / 2000 : ℝ) ^ 2)
    (curvatureBound : ‖curvature‖ ≤ 12)
    (leafBound : ∀ vec : space, |leaf vec slope| ≤ 68 * ‖slope‖ * ‖vec‖)
    (normalBound : ∀ vec : space, ‖bend vec slope‖ ^ 2 ≤
      ⟪vec, slope⟫_ℝ ^ 2 + (5 / 4 : ℝ) * reading (bend vec slope) ^ 2) :
    let basis := stdOrthonormalBasis ℝ space
    let total := fun left right : space => leaf left right + reading (bend left right)
    0 ≤ (∑ row, ∑ col, total (basis row) (basis col) ^ 2) + ⟪curvature, bend slope slope⟫_ℝ -
      (∑ row, ‖bend (basis row) slope‖ ^ 2) + 160 ^ 2 * ‖slope‖ ^ 2 := by
  classical
  dsimp only
  let basis := stdOrthonormalBasis ℝ space
  let total (left right : space) := leaf left right + reading (bend left right)
  let square := ∑ row, ∑ col, total (basis row) (basis col) ^ 2
  let loss := ∑ row, ‖bend (basis row) slope‖ ^ 2
  change 0 ≤ square + ⟪curvature, bend slope slope⟫_ℝ - loss + 160 ^ 2 * ‖slope‖ ^ 2
  have squareNonneg : 0 ≤ square := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have rowBound : (∑ row, total (basis row) slope ^ 2) ≤ (1 / 2000 : ℝ) ^ 2 * square := by
    calc
      _ ≤ ∑ row, (∑ col, total (basis row) (basis col) ^ 2) * ‖slope‖ ^ 2 := by
        refine Finset.sum_le_sum fun row _ => ?_
        let func := ((leaf (basis row) + reading.comp (bend (basis row))).comp space.subtypeL)
        exact contraction_bound basis func slope
      _ = square * ‖slope‖ ^ 2 := (Finset.sum_mul ..).symm
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right small squareNonneg
  have leafSum : (∑ row, leaf (basis row) slope ^ 2) ≤ (68 * ‖slope‖) ^ 2 := by
    let func := (leaf.flip slope).comp space.subtypeL
    have bound : ‖func‖ ≤ 68 * ‖slope‖ := func.opNorm_le_bound (by positivity) fun vec => leafBound vec
    calc
      _ = ‖func‖ ^ 2 := functional_parseval basis func
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg func) bound 2
  have lossBound : loss ≤ ‖slope‖ ^ 2 + (5 / 2 : ℝ) * (∑ row, total (basis row) slope ^ 2) +
      (5 / 2 : ℝ) * ∑ row, leaf (basis row) slope ^ 2 := by
    rw [← basis.sum_sq_inner_right slope, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun row _ => ?_
    dsimp only [total]
    nlinarith only [normalBound (basis row), sq_nonneg (2 * leaf (basis row) slope + reading (bend (basis row) slope))]
  have mixed : -⟪curvature, bend slope slope⟫_ℝ ≤ 36 * ‖slope‖ ^ 2 + loss := by
    let func := (innerSL ℝ curvature).comp ((bend.flip slope).comp space.subtypeL)
    have expanded := congrArg func (basis.sum_repr' slope)
    simp only [map_sum, map_smul, smul_eq_mul] at expanded
    change -(func slope) ≤ _
    rw [← expanded, ← Finset.sum_neg_distrib, ← basis.sum_sq_inner_right slope, Finset.mul_sum]
    change _ ≤ _ + ∑ row, ‖bend (basis row) slope‖ ^ 2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun row _ => ?_
    let coeff := ⟪basis row, slope⟫_ℝ
    let vec := bend (basis row) slope
    change -(coeff * ⟪curvature, vec⟫_ℝ) ≤ 36 * coeff ^ 2 + ‖vec‖ ^ 2
    calc
      _ ≤ |coeff * ⟪curvature, vec⟫_ℝ| := neg_le_abs _
      _ ≤ |coeff| * (12 * ‖vec‖) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
          (mul_le_mul_of_nonneg_right curvatureBound (norm_nonneg _))) (abs_nonneg _)
      _ ≤ _ := by nlinarith only [sq_nonneg (6 * |coeff| - ‖vec‖), sq_abs coeff]
  nlinarith only [squareNonneg, mixed, lossBound, rowBound, leafSum, sq_nonneg ‖slope‖]

end Cartan.GaussFrameAbsorption
