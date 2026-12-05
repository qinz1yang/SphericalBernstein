import Cartan.Lib.FoldedPrescribedCylinderPullback

noncomputable section

namespace Cartan.FoldedTubeVolumeJets

def chartLift (field : ℝ → ℝ → ℝ → ℝ) (coord : Coords 6) : ℝ :=
  field (coord 0) (coord 1) (coord 2)

def jetLength (points : Field (Vec 3)) (param : ℝ) (coord covector : Coords 6) : ℝ :=
  Real.sqrt (quadratic (tubeMetric points param coord)⁻¹ covector)

def RatioSlopeOn (param : ℝ) (sectionMap : Field (Vec 4)) (times : Set ℝ) (bound : ℝ) : Prop :=
  ∀ logq ∈ times, ∀ label angle : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → |angle| < 1 / 2 ^ 22 →
    let coord : Coords 6 := ![logq, label, angle, 0, 0, 0]
    let jacobian := chartLift (FoldedAngularSpliceAssembly.ratio param sectionMap)
    jetLength (Folded.sectionSlice sectionMap) param coord (coordinateDeriv jacobian coord) ≤ bound

end Cartan.FoldedTubeVolumeJets
