import Cartan.Lib.FoldedSharpStripEstimates

noncomputable section

namespace Cartan.FoldedBindingBarrierComparison

def shape (label : ℝ) : ℝ := 1 + 5 * Real.sin (3 * label) - Real.sin (3 * label) ^ 2

def increment (dim : ℕ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (logq label : ℝ) : ℝ :=
  let trace := contactTrace (Folded.sectionSlice sectionMap) (SharpContinuation.parameter dim)
  trace height logq label - trace (fun _ _ => 0) logq label

def signedContact (height : Field ℝ) (sign amp logq label : ℝ) : Prop :=
  sign ∈ ({-1, 1} : Set ℝ) ∧ 0 < amp ∧ 11 < Real.exp logq ∧
    label ∈ Set.Ioc 0 (Real.pi / 6) ∧
    sign * height logq label = amp * shape label ∧
    ∀ time angle, 11 ≤ Real.exp time → angle ∈ Set.Icc 0 (Real.pi / 6) →
      sign * height time angle ≤ amp * shape angle

end Cartan.FoldedBindingBarrierComparison
