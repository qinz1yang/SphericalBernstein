import Cartan.Lib.FoldedSharpLevelCoordinates
import Cartan.Lib.FoldedSlabPrescribedForce
import Cartan.Lib.LevelCylinderGeometry

noncomputable section

namespace Cartan.FoldedPrescribedCylinderPullback

open AngularCylinder Folded FoldedAngularSpliceAssembly FoldedSharpLevelCoordinates

def ChartJetBounds (param : ℝ) (sectionMap : Field (Vec 4)) (field : ℝ → ℝ → ℝ → ℝ)
    (valueBound gradientBound : ℝ) : Prop :=
  ∀ logq label angle : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |angle| < 1 / 2 ^ 22 →
    let coord : Coords 6 := ![logq, label, angle, 0, 0, 0]
    let covector := coordinateDeriv (fun pos : Coords 6 => field (pos 0) (pos 1) (pos 2)) coord
    |field logq label angle| ≤ valueBound ∧
      Real.sqrt (quadratic (tubeMetric (sectionSlice sectionMap) param coord)⁻¹ covector) ≤ gradientBound

def sampledForce {dim : ℕ} (param : ℝ) (sectionMap : Field (Vec 4)) (axis : Vec dim)
    (force : Vec (dim + 6) → ℝ) (logq label angle : ℝ) : ℝ :=
  Real.sqrt (1 - (center param sectionMap logq label 2) ^ 2) *
    force (meridianPoint axis (sample param sectionMap logq label angle))

def ambientForce {dim : ℕ} (axis : Vec dim) (force : Vec (dim + 6) → ℝ) (scale : ℝ)
    (point : Point 6) : ℝ :=
  scale * ((Real.cosh point.1)⁻¹ * force (Cylinder.location point.1 point.2 axis))

def RegularEquation (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (graph : LevelGraph 6) (prescribed : Point 6 → ℝ) : Prop :=
  ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) →
    let point : Point 6 := (stripTime param (Real.exp logq),
      orbitRay sectionMap 1 logq label (height logq label))
    weightedMean (radialDrift param) graph.defining point = prescribed point

end Cartan.FoldedPrescribedCylinderPullback
