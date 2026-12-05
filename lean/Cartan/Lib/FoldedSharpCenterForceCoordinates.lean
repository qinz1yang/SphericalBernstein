import Cartan.Lib.FoldedSharpParallelRayLaws
import Cartan.Lib.FoldedSlabTraceCoordinates
import Cartan.Lib.FoldedCenterPreparation

noncomputable section

namespace Cartan.FoldedSharpCenterForceCoordinates

def convertedValue (moving : MovingData) (param logq label : ℝ) : ℝ :=
  let beta := sourceBeta moving param logq label
  let radial := Real.sin beta ^ 2
  let angular := Real.sin (3 * label) ^ 2
  conversion moving param false ![logq, label, 0, 0, 0, 0] *
    (Real.sqrt (radial * angular) * strippedTrace moving param radial angular)

def chartSlope (param : ℝ) (sectionMap : Field (Vec 4)) (profile : Field ℝ)
    (logq label offset : ℝ) : ℝ :=
  let coord : Coords 6 := ![logq, label, offset, 0, 0, 0]
  let metric := tubeMetric (Folded.sectionSlice sectionMap) param coord
  let differential := coordinateDeriv (fun pos : Coords 6 => profile (pos 0) (pos 1)) coord
  Real.sqrt (quadratic metric⁻¹ differential)

def OnRegularRays (param : ℝ) (sectionMap : Field (Vec 4))
    (test : ℝ → ℝ → ℝ → AngularCylinder.Point 6 → Prop) : Prop :=
  ∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) →
    ∀ offset : ℝ, |offset| < 1 / 2 ^ 22 →
    ∀ (reflected : Bool) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (time : ℝ),
      |time| = AngularCylinder.stripTime param (Real.exp logq) →
      test logq label offset (time, FoldedSharpLevelCoordinates.orbitRay sectionMap rotation logq
        (if reflected then -label else label) (if reflected then -offset else offset))

end Cartan.FoldedSharpCenterForceCoordinates
