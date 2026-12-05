import Cartan.Spec.folded_square_parallel_exact_caps
import Cartan.Lib.FoldedSquareCapFibers
import Cartan.Lib.FoldedSquareCapWindow
import Cartan.Lib.FoldedMeridianParallelFrame

noncomputable section

open Set

namespace Cartan.Proof

open Folded FoldedSquareTube FoldedSquareParallelJets FoldedCenterPreparation
open FoldedSquareCapFibers FoldedRadialRowCollars FoldedRadialRowSection
open FittedSquareLevels FoldedMeridianParallelFrame

private theorem exact_jet_of_slice_eq {reference points : Field (Vec 3)} {target : ℝ} {pair : ℝ × ℝ}
    (same : points target = reference target) (signed : FoldedMeridian.SignedSection (reference target))
    (valid : pair.1 ∈ labels) (immersed : deriv (reference target) pair.1 ≠ 0) :
    StripJetAt reference points target pair 0 := by
  have zeroError : stripError reference points target = fun _ => 0 := by
    funext site
    change (Real.cos site.2 • points target site.1 + Real.sin site.2 • normalOf (points target) site.1) -
      (Real.cos site.2 • reference target site.1 + Real.sin site.2 • normalOf (reference target) site.1) = 0
    rw [same, sub_self]
  constructor
  · exact (norm_eq_zero.mpr (congrFun zeroError pair)).le
  · change DifferentiableAt ℝ (fun label => Real.cos pair.2 • points target label +
      Real.sin pair.2 • normalOf (points target) label) pair.1
    rw [same]
    exact ((((signed.contDiffAt pair.1 valid).differentiableAt (by norm_num)).hasDerivAt.const_smul
      (Real.cos pair.2)).add ((normal_differentiable signed valid immersed).hasDerivAt.const_smul
      (Real.sin pair.2))).differentiableAt
  · rw [zeroError]
    fun_prop
  · simp [zeroError]

theorem folded_square_parallel_exact_caps : Cartan.Spec.folded_square_parallel_exact_caps := by
  intro data param
  dsimp only
  intro tube fittedDesc chart
  have decreasing (label : ℝ) (_valid : label ∈ labels) :
      StrictAntiOn (fun radial => targetSq data param radial label) (Icc 0 1) :=
    (axial_square_strictAnti fittedDesc label).congr fun radial mem =>
      (axial_sq_eq data (fittedRows data param) label mem).trans (fitted_square data param radial label)
  obtain ⟨low, high, lowPos, ordered, highLt, window⟩ := FoldedSquareCapWindow.middle_window tube decreasing
  refine ⟨low, high, lowPos, ordered, highLt, ?_⟩
  intro rows caps desc target mem excluded
  have same : sliceAtSquare (roundSection data rows) target = fittedPoints data param target := by
    funext label
    apply slice_eq_of_cap_root tube caps desc mem
    let root := squareRoot data param target label
    have rootSpec := squareRoot_spec tube mem label
    have valid : root ∈ Icc (0 : ℝ) 1 := ⟨rootSpec.1.1.le, rootSpec.1.2⟩
    by_contra outside
    obtain ⟨other, inLabels, sine⟩ := label_representative label
    have atOther : targetSq data param root other = target :=
      (FoldedSlice.targetSq_congr_sine_sq data param root (congrArg (fun arg : ℝ => arg ^ 2) sine)).trans rootSpec.2.1
    have middleValue : targetSq data param root other ∈ Icc low high :=
      window (root, other) (middle_of_not_cap valid inLabels outside)
    exact excluded (atOther ▸ middleValue)
  intro pair inRect
  exact exact_jet_of_slice_eq same (chart.signed target mem) inRect.1 (chart.immersed target mem pair.1 inRect.1)

end Cartan.Proof
