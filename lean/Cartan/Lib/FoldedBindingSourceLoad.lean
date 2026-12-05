import Cartan.Lib.FoldedSharpContinuation

noncomputable section

namespace Cartan.FoldedBindingSourceLoad

def density (dim : ℕ) (sectionMap : Field (Vec 4)) (beta label : ℝ) : ℝ :=
  let physical := Folded.dilatedSection (SharpContinuation.parameter dim) sectionMap
  Real.sqrt (1 - (physical beta label 2) ^ 2) * (physicalGeometry dim physical beta label).trace

end Cartan.FoldedBindingSourceLoad
