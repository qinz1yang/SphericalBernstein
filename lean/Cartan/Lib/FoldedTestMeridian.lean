import Cartan.Lib.FoldedChamberAreaPath

noncomputable section

namespace Cartan.FoldedTestMeridian

abbrev Site := (ℝ × ℝ) × ℝ

def openTube : Set Site :=
  ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-(Real.pi / 6)) (Real.pi / 6)) ×ˢ
    Set.Ioo (-(1 / 2 ^ 18 : ℝ)) (1 / 2 ^ 18)

def closedTube : Set Site :=
  ((Set.univ : Set ℝ) ×ˢ SharpContinuation.labels) ×ˢ
    Set.Icc (-(1 / 2 ^ 18 : ℝ)) (1 / 2 ^ 18)

def ray (param : ℝ) (sectionMap : Field (Vec 4)) (site : Site) : Vec 3 :=
  Real.sqrt (param / (param + Real.exp (2 * site.1.1))) •
    parallelSlice (Folded.sectionSlice sectionMap) site.1.1 site.1.2 site.2

def principalBand : Set (Vec 3) :=
  {point | ‖point‖ ∈ Set.Ioo 0 1 ∧ ∀ index, 0 < sliceGap point index}

def assemble (axial : ℝ) (point : Vec 3) : Vec 4 := !₂[point 0, point 1, axial, point 2]

end Cartan.FoldedTestMeridian
