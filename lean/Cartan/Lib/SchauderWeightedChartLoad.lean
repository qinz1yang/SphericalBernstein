import Cartan.Lib.SmoothBallSchauderSupremum
import Cartan.Lib.PhysicalHolderJetBounds

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.SchauderWeightedChartLoad

open PhysicalHolderJetBounds

theorem weighted_load_bound {size dim : ℕ} {chart : Vec size → Vec (dim + 6)} {weight : Vec size → ℝ}
    (chartReg : ContDiffOn ℝ ∞ chart (ball 0 3)) (weightReg : ContDiffOn ℝ ∞ weight (ball 0 3)) :
    ∃ cap : ℝ, ∀ load : Ambient dim 0, ‖load‖ ≤ 1 →
      (∀ point ∈ ball (0 : Vec size) 2, |weight point * valueMap load (chart point)| ≤ cap) ∧
      ∀ left ∈ ball (0 : Vec size) 2, ∀ right ∈ ball (0 : Vec size) 2,
        |weight left * valueMap load (chart left) - weight right * valueMap load (chart right)| ≤
          cap * ‖left - right‖ ^ (1 / 8 : ℝ) := by
  obtain ⟨extension, smooth, equal⟩ := SmoothBallSchauderSupremum.localized weightReg
  obtain ⟨bound, weightJets⟩ := SmoothBallSchauderSupremum.bounded_jets 0 smooth
  have weightSize (point : Vec size) (mem : point ∈ ball 0 2) : |weight point| ≤ bound := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, equal mem] using weightJets.bounded 0 le_rfl point mem
  have weightOsc (left : Vec size) (hl : left ∈ ball 0 2) (right : Vec size) (hr : right ∈ ball 0 2) :
      |weight left - weight right| ≤ bound * ‖left - right‖ ^ (1 / 8 : ℝ) := by
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map,
      Real.norm_eq_abs, equal hl, equal hr] using weightJets.holder left hl right hr
  have nonneg : 0 ≤ bound := (abs_nonneg _).trans (weightSize 0 (mem_ball_self (by norm_num)))
  have inside : closedBall (0 : Vec size) 2 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  obtain ⟨lip, chartLip⟩ := ((chartReg.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).mono inside).exists_lipschitzOnWith
    one_ne_zero (convex_closedBall ..) (isCompact_closedBall ..)
  let power := (lip : ℝ) ^ (1 / 8 : ℝ)
  have powerNonneg : 0 ≤ power := Real.rpow_nonneg lip.coe_nonneg _
  refine ⟨bound + bound * power, ?_⟩
  intro load unitNorm
  have jets := jetBound_norm load
  have valueSize (pos) : |valueMap load pos| ≤ 1 := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (jets.bounded 0 le_rfl pos (mem_univ _)).trans unitNorm
  have valueOsc (left : Vec size) (hl : left ∈ ball 0 2) (right : Vec size) (hr : right ∈ ball 0 2) :
      |valueMap load (chart left) - valueMap load (chart right)| ≤ power * ‖left - right‖ ^ (1 / 8 : ℝ) := by
    have osc := jets.holder (chart left) (mem_univ _) (chart right) (mem_univ _)
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map,
      Real.norm_eq_abs] at osc
    have lipBound := chartLip.dist_le_mul left (ball_subset_closedBall hl) right (ball_subset_closedBall hr)
    rw [dist_eq_norm, dist_eq_norm] at lipBound
    calc
      _ ≤ ‖load‖ * ‖chart left - chart right‖ ^ (1 / 8 : ℝ) := osc
      _ ≤ 1 * ‖chart left - chart right‖ ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right unitNorm (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ _ := by rw [one_mul, ← Real.mul_rpow lip.coe_nonneg (norm_nonneg _)]
                  exact Real.rpow_le_rpow (norm_nonneg _) lipBound (by norm_num)
  constructor
  · intro point mem
    rw [abs_mul]
    exact (mul_le_mul (weightSize point mem) (valueSize _) (abs_nonneg _) nonneg).trans (by
      rw [mul_one]; exact le_add_of_nonneg_right (mul_nonneg nonneg powerNonneg))
  · intro left hl right hr
    let distPow := ‖left - right‖ ^ (1 / 8 : ℝ)
    let first := valueMap load (chart left)
    let second := valueMap load (chart right)
    change |weight left * first - weight right * second| ≤ (bound + bound * power) * distPow
    rw [show weight left * first - weight right * second =
      (weight left - weight right) * first + weight right * (first - second) by ring]
    calc
      _ ≤ |(weight left - weight right) * first| + |weight right * (first - second)| := abs_add_le ..
      _ ≤ (bound * distPow) * 1 + bound * (power * distPow) := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul (weightOsc left hl right hr) (valueSize _) (abs_nonneg _) (mul_nonneg nonneg (Real.rpow_nonneg (norm_nonneg _) _)))
          (mul_le_mul (weightSize right hr) (valueOsc left hl right hr) (abs_nonneg _) nonneg)
      _ = _ := by ring

end Cartan.SchauderWeightedChartLoad
