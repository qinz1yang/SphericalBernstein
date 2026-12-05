import Cartan.Lib.FoldedSharpContinuation
import Cartan.Lib.RadialStripTimeBuffer

noncomputable section

namespace Cartan.FoldedSharpStripEstimates

def HeightOn (height : Field ℝ) (radii : Set ℝ) (bound : ℝ) : Prop :=
  ∀ logq label, Real.exp logq ∈ radii → label ∈ SharpContinuation.labels →
    |height logq label| ≤ bound

def BracketingHeightSlices (param : ℝ) (height : Field ℝ) (bound : ℝ) : Prop :=
  let time := fun logq => AngularCylinder.stripTime param (Real.exp logq)
  ∀ logq, Real.exp logq ∈ Set.Icc (3 / 8) 11 → ∃ left right : ℝ,
    time left ∈ Set.Icc (time logq - 1 / 128) (time logq) ∧
    time right ∈ Set.Icc (time logq) (time logq + 1 / 128) ∧
    ∀ label ∈ SharpContinuation.labels, |height left label| ≤ bound ∧ |height right label| ≤ bound

def GraphSlopeLE (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (bound : ℝ) : Prop :=
  let graph : Field (Vec 3) := fun logq label =>
    parallelSlice (Folded.sectionSlice sectionMap) logq label (height logq label)
  ∀ logq label, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → ∀ radial angular : ℝ,
    |radial * derivAxis 0 height logq label + angular * derivAxis 1 height logq label| ≤
      bound * Real.sqrt ((radial / timeRate param logq) ^ 2 +
        ‖radial • derivAxis 0 graph logq label + angular • derivAxis 1 graph logq label‖ ^ 2)

end Cartan.FoldedSharpStripEstimates
