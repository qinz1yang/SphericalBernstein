import Cartan.Lib.FoldedSharpLevelCoordinates

namespace Cartan.FoldedSharpParallelRayLaws

open AngularCylinder FoldedSharpLevelCoordinates

def CenterOnRays (param : ℝ) (sectionMap : Field (Vec 4)) (graph : LevelGraph 6)
    (centerTrace : Point 6 → ℝ) : Prop :=
  ∀ logq label, label ∈ SharpContinuation.labels → ∀ amplitude : ℝ,
    |amplitude| < 1 / 2 ^ 22 → ∀ (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (time : ℝ),
      |time| = stripTime param (Real.exp logq) →
        centerTrace (time, orbitRay sectionMap rotation logq label amplitude) =
          parallelTrace (radialDrift param) graph.distance (time, orbitRay sectionMap rotation logq label 0)

def LevelOnRegularRays (param : ℝ) (sectionMap : Field (Vec 4)) (quotient : Point 6 → ℝ) : Prop :=
  ∀ logq label : ℝ, |label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → ∀ amplitude : ℝ,
    |amplitude| < 1 / 2 ^ 22 → ∀ (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (time : ℝ),
      |time| = stripTime param (Real.exp logq) →
        quotient (time, orbitRay sectionMap rotation logq label amplitude) =
          tubeLevel (Folded.sectionSlice sectionMap) param ![logq, label, amplitude, 0, 0, 0]

end Cartan.FoldedSharpParallelRayLaws
