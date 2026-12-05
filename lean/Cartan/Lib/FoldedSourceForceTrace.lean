import Cartan.Lib.FoldedSmoothCenters

noncomputable section

namespace Cartan.FoldedSourceForceTrace

def radiusTrace (dim : ℕ) (param : ℝ) (sectionMap : Field (Vec 4)) (beta label : ℝ) : ℝ :=
  let physical := Folded.dilatedSection param sectionMap
  Real.sqrt (1 - (physical beta label 2) ^ 2) * (physicalGeometry dim physical beta label).trace

def sourceFactor (param : ℝ) (sectionMap : Field (Vec 4)) (beta label : ℝ) : ℝ :=
  let normal := compactNormal sectionMap beta label
  Real.sqrt (1 - (sectionMap beta label 2) ^ 2) / Real.sqrt (1 - (1 - param) * (normal 2) ^ 2)

def compactForce (param : ℝ) (sectionMap : Field (Vec 4)) (beta label : ℝ) : ℝ :=
  let link := physicalGeometry 1 sectionMap beta label
  let normal := compactNormal sectionMap beta label
  let gradient := (link.metric⁻¹).mulVec (fun axis => derivAxis axis sectionMap beta label 2)
  link.trace - (1 - param) * quadratic link.secondForm gradient / (1 - (1 - param) * (normal 2) ^ 2) -
    3 * normal 2 / sectionMap beta label 2

end Cartan.FoldedSourceForceTrace
