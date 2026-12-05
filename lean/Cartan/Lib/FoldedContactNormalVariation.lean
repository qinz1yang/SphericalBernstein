import Cartan.Lib.FoldedSharpContinuation
import Cartan.Lib.FoldedAngularSpliceAssembly

noncomputable section

namespace Cartan.FoldedContactNormalVariation

open Folded FoldedAngularSpliceAssembly

def graphTrace (dim : ℕ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (logq label : ℝ) : ℝ :=
  let graph := physicalAngularGraph (SharpContinuation.parameter dim) sectionMap height
  (physicalGeometry dim graph (sectionBeta sectionMap logq label) label).trace

def parallelWeight (param : ℝ) (sectionMap : Field (Vec 4)) (logq label angle : ℝ) : ℝ :=
  √(1 - (center param sectionMap logq label 2) ^ 2) * ratio param sectionMap logq label angle

def signedSpeedDensity (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (logq label : ℝ) : ℝ :=
  let points := sectionSlice sectionMap
  let angle := height logq label
  let density := contactDensity points param logq label angle
    (derivAxis 0 height logq label) (derivAxis 1 height logq label)
  let reference := timeWeight param logq / timeRate param logq * Real.cos (3 * label) *
    (measureSlice points param logq label).jac
  let velocity := deriv (sample param sectionMap logq label) angle
  let normal := compactNormal (physicalAngularGraph param sectionMap height)
    (sectionBeta sectionMap logq label) label
  density / reference * inner ℝ velocity normal

end Cartan.FoldedContactNormalVariation
