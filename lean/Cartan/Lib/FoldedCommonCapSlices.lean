import Cartan.Lib.FoldedSquareCapFibers
import Cartan.Lib.FoldedSquareCapWindow
import Cartan.Lib.FoldedSquareInverse
import Cartan.Proof.folded_square_radial_stability

noncomputable section

open Set

namespace Cartan.FoldedCommonCapSlices

open Folded FoldedCenterPreparation FoldedSquareTube FoldedSquareCapFibers
  FoldedRadialRowCollars FoldedRadialRowSection FittedSquareLevels FoldedSlice

theorem common_window {data : MovingData} {param : ℝ} (tube : BufferedTube data param) :
    ∃ low high : ℝ, 0 < low ∧ low < high ∧ high < 1 ∧ ∀ rows,
      SmoothCapRows (fittedRows data param) rows → RadialDescent (roundSection data rows) →
      ∀ time, targetLevel time ∉ Icc low high →
        sectionSlice (roundSection data rows) time = angularSlice data param time := by
  have descent := (Proof.folded_square_radial_stability data param tube).1
  have decreasing (label : ℝ) (_valid : label ∈ labels) :
      StrictAntiOn (fun radial => targetSq data param radial label) (Icc 0 1) :=
    (axial_square_strictAnti descent label).congr fun radial mem =>
      (axial_sq_eq data (fittedRows data param) label mem).trans (fitted_square data param radial label)
  obtain ⟨low, high, lowPos, ordered, highLt, window⟩ := FoldedSquareCapWindow.middle_window tube decreasing
  refine ⟨low, high, lowPos, ordered, highLt, ?_⟩
  intro rows caps desc time excluded
  rw [FoldedSquareInverse.slice_eq_at_logSquare, ← fitted_at_log]
  have mem : targetLevel time ∈ Ico (0 : ℝ) 1 := ⟨(targetLevel_mem time).1.le, (targetLevel_mem time).2⟩
  funext label
  apply slice_eq_of_cap_root tube caps desc mem
  let root := squareRoot data param (targetLevel time) label
  have foot := squareRoot_spec tube mem label
  have valid : root ∈ Icc (0 : ℝ) 1 := ⟨foot.1.1.le, foot.1.2⟩
  by_contra outside
  obtain ⟨other, inLabels, sine⟩ := label_representative label
  have atOther : targetSq data param root other = targetLevel time :=
    (targetSq_congr_sine_sq data param root (congrArg (fun arg : ℝ => arg ^ 2) sine)).trans foot.2.1
  exact excluded (atOther ▸ window (root, other) (middle_of_not_cap valid inLabels outside))

theorem right_of_window {high : ℝ} (small : high < 1) :
    ∃ right : ℝ, ∀ time ≥ right, high < targetLevel time := by
  have positive : 0 < 1 - high := sub_pos.mpr small
  refine ⟨Real.log (1 / (1 - high)) / 2, ?_⟩
  intro time later
  have grow : 1 / (1 - high) ≤ Real.exp (2 * time) := by
    rw [← Real.exp_log (one_div_pos.mpr positive)]
    exact Real.exp_le_exp.mpr (by linarith)
  have enough := (div_le_iff₀ positive).mp grow
  apply (lt_div_iff₀ (by positivity : 0 < 1 + Real.exp (2 * time))).2
  nlinarith

end Cartan.FoldedCommonCapSlices
