import Cartan.Spec.folded_slab_prepared_tube_level
import Cartan.Lib.FoldedHessianPreparedCoefficients
import Cartan.Lib.FoldedHessianStretchJets
import Cartan.Lib.FoldedStripSupportMetric

namespace Cartan.Proof

open FoldedChamberHessianFiber

private theorem slab_tube_level_of_budget {points : Field (Vec 3)} {param logq label offset : ℝ}
    (budget : (dataAt points param logq label).WithinBudget) (small : |offset| ≤ 1 / 2 ^ 23) :
    |tubeLevel points param ![logq, label, offset, 0, 0, 0]| ≤ 97 := by
  let fiber := dataAt points param logq label
  have cosine : (1 / 2 : ℝ) ≤ Real.cos offset :=
    (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans
      (FoldedStripSupportMetric.cos_lower (small.trans (by norm_num)))
  have cosPos : 0 < Real.cos offset := lt_of_lt_of_le (by norm_num) cosine
  have tangent : |Real.tan offset| ≤ 2 * |offset| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos cosPos, div_le_iff₀ cosPos]
    nlinarith only [Real.abs_sin_le_abs (x := offset),
      mul_le_mul_of_nonneg_left cosine (abs_nonneg offset)]
  have ratio : |(if offset = 0 then (1 : ℝ) else Real.tan offset / offset)| ≤ 2 := by
    split_ifs with zero
    · norm_num
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr zero)]
      exact tangent
  let denom (index : Fin 4) := 1 - fiber.curv index * Real.tan offset
  have lower (index : Fin 4) : 3 / 4 ≤ denom index := by
    have shape : |fiber.curv index| ≤ 6 :=
      (FoldedHessianStretchJets.curvature_bound budget index).trans (by norm_num)
    have tiny : |Real.tan offset| ≤ 1 / 32 := tangent.trans (by linarith only [small])
    have prod : |fiber.curv index * Real.tan offset| ≤ 6 * (1 / 32 : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul shape tiny (abs_nonneg _) (by norm_num)
    dsimp only [denom]
    linarith only [(le_abs_self _).trans prod]
  have denomPos (index : Fin 4) : 0 < denom index := lt_of_lt_of_le (by norm_num) (lower index)
  have speedLower : 3 / 4 ≤ (1 + fiber.speed ^ 2) * denom 0 := by
    nlinarith only [lower 0, mul_nonneg (sq_nonneg fiber.speed) (denomPos 0).le]
  have quotient {num den : ℝ} (hn : 0 ≤ num) (hd : 3 / 4 ≤ den) : num / den ≤ (4 / 3) * num := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) hd)).2
    nlinarith only [mul_le_mul_of_nonneg_left hd hn]
  let traceSum := ∑ index, (1 + fiber.curv index ^ 2) / denom index
  let speedTerm := fiber.gradient ^ 2 / ((1 + fiber.speed ^ 2) * denom 0)
  have sumBound : traceSum ≤ (4 / 3) * (4 + ∑ index, fiber.curv index ^ 2) := by
    calc
      traceSum ≤ ∑ index, (4 / 3 : ℝ) * (1 + fiber.curv index ^ 2) :=
        Finset.sum_le_sum fun index _ => quotient (by positivity) (lower index)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
  have shapeSq : (∑ index, fiber.curv index ^ 2) ≤ 26 := budget.1.trans (by norm_num)
  have gradSq : fiber.gradient ^ 2 ≤ 5 := by
    have bound := (sq_le_sq₀ (abs_nonneg fiber.gradient) (by norm_num : (0 : ℝ) ≤ 2001 / 1000)).2 budget.2.2
    rw [sq_abs] at bound
    exact bound.trans (by norm_num)
  have speedBound : speedTerm ≤ (4 / 3) * fiber.gradient ^ 2 := quotient (sq_nonneg _) speedLower
  have nonneg : 0 ≤ traceSum + speedTerm :=
    add_nonneg (Finset.sum_nonneg fun index _ => div_nonneg (by positivity) (denomPos index).le)
      (div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (denomPos 0).le))
  have total : traceSum + speedTerm ≤ 140 / 3 := by linarith only [sumBound, speedBound, shapeSq, gradSq]
  change |(if offset = 0 then (1 : ℝ) else Real.tan offset / offset) * (traceSum + speedTerm)| ≤ 97
  rw [abs_mul, abs_of_nonneg nonneg]
  exact (mul_le_mul ratio total nonneg (by norm_num)).trans (by norm_num)

theorem folded_slab_prepared_tube_level : Cartan.Spec.folded_slab_prepared_tube_level := by
  intro moving dim dimension
  dsimp only
  intro tube cylinder
  obtain ⟨cutoff, positive, coefficients⟩ := FoldedHessianPreparedCoefficients.prepared_coefficients
    moving dim dimension tube cylinder 1 (by norm_num)
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready
  intro logq _ label chamber offset small
  exact slab_tube_level_of_budget ((coefficients rows force ready).2.2.2 logq label chamber) small

end Cartan.Proof
