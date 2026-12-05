import Cartan.Defs
import Cartan.Lib.FoldedParallelLevelJet

namespace Cartan.Spec

/-- Positive-chamber regularity and the prepared curvature budget give meridian frames, nonzero orbit gaps and an absolute curvature bound of six on both open half chambers. -/
def folded_level_signed_slice_frames : Prop :=
  ∀ (moving : Cartan.MovingData) (rows : Cartan.Folded.BandRows) (param : ℝ), let points := Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows); Cartan.FoldedChamberHessianFiber.Regular points → (∀ logq label : ℝ, label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) → (Cartan.FoldedChamberHessianFiber.dataAt points param logq label).WithinBudget) → Cartan.FoldedParallelLevelJet.SignedFrames param points

end Cartan.Spec
