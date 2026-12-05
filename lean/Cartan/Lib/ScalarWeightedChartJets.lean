import Cartan.Lib.RoundConstraintJets

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Cartan.ScalarWeightedChartJets

open Cartan.Round

variable {dim : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (linear : E →L[ℝ] F)
  {weight : Space dim → ℝ} {chart : Space dim → E} {base : Space dim}

theorem first_weighted (hw : DifferentiableAt ℝ weight base)
    (hc : DifferentiableAt ℝ chart base) (idx : Fin dim) :
    first (fun pos => weight pos • linear (chart pos)) base idx =
      weight base • linear (first chart base idx) + first weight base idx • linear (chart base) := by
  exact congrArg (fun deriv : Space dim →L[ℝ] F => deriv (axis idx))
    (hw.hasFDerivAt.smul (linear.hasFDerivAt.comp base hc.hasFDerivAt)).fderiv

theorem second_weighted (hw : ContDiffAt ℝ ∞ weight base) (hc : ContDiffAt ℝ ∞ chart base)
    (row col : Fin dim) :
    second (fun pos => weight pos • linear (chart pos)) base row col =
      (weight base • linear (second chart base row col) +
       first weight base row • linear (first chart base col)) +
      (first weight base col • linear (first chart base row) +
       second weight base row col • linear (chart base)) := by
  have near : (fun pos => first (fun p => weight p • linear (chart p)) pos col) =ᶠ[𝓝 base]
      fun pos => weight pos • linear (first chart pos col) + first weight pos col • linear (chart pos) := by
    filter_upwards [(hw.of_le (m := 1) (by simp)).eventually (by simp),
      (hc.of_le (m := 1) (by simp)).eventually (by simp)] with pos hw' hc'
    exact first_weighted linear hw'.differentiableAt_one hc'.differentiableAt_one col
  have left := (hw.differentiableAt (by simp)).hasFDerivAt.smul
    (linear.hasFDerivAt.comp base (first_differentiableAt hc col).hasFDerivAt)
  have right := (first_differentiableAt hw col).hasFDerivAt.smul
    (linear.hasFDerivAt.comp base (hc.differentiableAt (by simp)).hasFDerivAt)
  exact congrArg (fun deriv : Space dim →L[ℝ] F => deriv (axis row))
    (near.fderiv_eq.trans (left.add right).fderiv)

end Cartan.ScalarWeightedChartJets
