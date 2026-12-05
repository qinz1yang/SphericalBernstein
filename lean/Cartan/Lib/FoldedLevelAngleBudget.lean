import Cartan.Lib.FoldedContactJetIntegration

noncomputable section

namespace Cartan.FoldedLevelAngleBudget

open SharpContinuation Folded FoldedChamberHessianFiber FoldedContactGram Real Set

theorem components {sectionMap : Field (Vec 4)} {height : Field ℝ} {param logq label amplitude : ℝ}
    (jet : ClosedJet param sectionMap height) (hl : label ∈ Ioo (0 : ℝ) (π / 6))
    (ha : |amplitude| ≤ 1 / 2 ^ 23) (budget : (dataAt (sectionSlice sectionMap) param logq label).WithinBudget)
    {along temporal labelSign timeSign : ℝ} (labelUnit : |labelSign| = 1) (timeUnit : |timeSign| = 1)
    (angular : let sl := measureSlice (sectionSlice sectionMap) param logq label
      (cos amplitude - sl.curv 0 * sin amplitude) * sl.length * along = labelSign * derivAxis 1 height logq label)
    (radial : let sl := measureSlice (sectionSlice sectionMap) param logq label
      timeSign * temporal + ((cos amplitude - sl.curv 0 * sin amplitude) * sl.drift * sl.length -
        sin amplitude * (dataAt (sectionSlice sectionMap) param logq label).gradient) * along =
        labelSign * (timeRate param logq * derivAxis 0 height logq label))
    (positive : 0 < (measureSlice (sectionSlice sectionMap) param logq label).length) :
    |along| ≤ 1 / 100 ∧ |temporal| ≤ 1 / 100 := by
  let sl := measureSlice (sectionSlice sectionMap) param logq label
  let fiber := dataAt (sectionSlice sectionMap) param logq label
  let stretch := cos amplitude - sl.curv 0 * sin amplitude
  let speed := sqrt (1 + sl.speed ^ 2)
  let radialJet := timeRate param logq * derivAxis 0 height logq label
  let angularJet := derivAxis 1 height logq label
  let cov := normalizedSlope sl radialJet angularJet
  have normId : ‖cov‖ ^ 2 = slopeSq param sectionMap height logq label :=
    FoldedContactJetIntegration.norm_slope sectionMap param height (logq,label)
  have small := jet.2 logq label hl
  rw [← normId, Real.sqrt_sq (norm_nonneg _)] at small
  have first : |angularJet / sl.length| ≤ 1 / 120000 := (PiLp.norm_apply_le cov 0).trans small
  have second : |(radialJet - sl.drift * angularJet) / speed| ≤ 1 / 120000 := (PiLp.norm_apply_le cov 1).trans small
  have curvSq := (Finset.single_le_sum (fun (idx : Fin 4) (_ : idx ∈ Finset.univ) => sq_nonneg (fiber.curv idx))
    (Finset.mem_univ 0)).trans budget.1
  have curv : |sl.curv 0| ≤ 5001 / 1000 := abs_le_of_sq_le_sq curvSq (by norm_num)
  have stretchLe : 1 / 2 ≤ stretch := (by norm_num [FoldedContactBlockBudget.minStretch,FoldedContactBlockBudget.heightGate] :
    (1:ℝ)/2 ≤ FoldedContactBlockBudget.minStretch (5001/1000)).trans (FoldedContactBlockBudget.stretch_bounds ha curv).1
  change stretch * sl.length * along = labelSign * angularJet at angular
  change timeSign * temporal + (stretch * sl.drift * sl.length - sin amplitude * fiber.gradient) * along = labelSign * radialJet at radial
  have alongId : stretch * along = labelSign * (angularJet / sl.length) := by
    rw [← mul_div_assoc, eq_div_iff (show sl.length ≠ 0 from positive.ne')]
    linear_combination angular
  have absAlong := congrArg abs alongId
  simp only [abs_mul, abs_of_pos (by linarith : 0 < stretch), labelUnit, one_mul] at absAlong
  have alongSmall : |along| ≤ 1 / 10000 := by nlinarith only [absAlong, first, mul_le_mul_of_nonneg_right stretchLe (abs_nonneg along)]
  have speedPos : 0 < speed := sqrt_pos.mpr (by positivity)
  have spLe : speed ≤ 2 := budget.2.1.trans (by norm_num)
  have central : |radialJet - sl.drift * angularJet| ≤ 2 / 120000 := by
    rw [abs_div, abs_of_pos speedPos, div_le_iff₀ speedPos] at second
    linarith
  have timeId : timeSign * temporal = labelSign * (radialJet - sl.drift * angularJet) +
      sin amplitude * fiber.gradient * along := by linear_combination radial - sl.drift * angular
  have crossBound : |sin amplitude * fiber.gradient * along| ≤ 1 * 3 * (1 / 10000 : ℝ) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (abs_sin_le_one _) (budget.2.2.trans (by norm_num)) (abs_nonneg _) (by norm_num)) alongSmall (abs_nonneg _) (by norm_num)
  have ab := (congrArg abs timeId).le.trans (abs_add_le ..)
  rw [abs_mul, timeUnit, one_mul, abs_mul, labelUnit, one_mul] at ab
  exact ⟨alongSmall.trans (by norm_num),by linarith⟩

end Cartan.FoldedLevelAngleBudget
