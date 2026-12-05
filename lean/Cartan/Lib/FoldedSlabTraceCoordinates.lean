import Cartan.Lib.FoldedCoreSlabModel

noncomputable section

namespace Cartan.FoldedSlabTraceCoordinates

def weightedCenter (dim : ℕ) (param : ℝ) (sectionMap : Field (Vec 4))
    (logq label : ℝ) : ℝ :=
  let beta := Folded.sectionBeta sectionMap logq label
  let physical := Folded.dilatedSection param sectionMap
  let slice := measureSlice (Folded.sectionSlice sectionMap) param logq label
  Real.sqrt (1 + slice.speed ^ 2) * Real.sqrt (1 - (physical beta label 2) ^ 2) *
    (physicalGeometry dim physical beta label).trace

def rayTrace (param : ℝ) (sectionMap : Field (Vec 4)) (graph : AngularCylinder.LevelGraph 6)
    (logq label offset : ℝ) (rotation : FoldedBindingDisk.Rotation) : ℝ :=
  AngularCylinder.parallelTrace (AngularCylinder.radialDrift param) graph.distance
    (FoldedCoreSlab.ray param sectionMap logq label offset rotation)

end Cartan.FoldedSlabTraceCoordinates
