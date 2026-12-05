import Cartan.Defs
import Cartan.Lib.FoldedLiftChamberChords
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- A smooth map of unit spheres with a local lower bound on chords from a point has injective manifold differential there. -/
def sphere_rank_of_centered_chord : Prop :=
  ∀ (sourceDim targetDim : ℕ) (mapping : Cartan.Sphere sourceDim → Cartan.Sphere targetDim) (point : Cartan.Sphere sourceDim), Cartan.FoldedLiftChords.LowerChordWithinAt mapping Set.univ point → ContMDiffAt (modelWithCornersSelf ℝ (Cartan.Vec sourceDim)) (modelWithCornersSelf ℝ (Cartan.Vec targetDim)) Cartan.Round.smoothOrder mapping point → Function.Injective (mfderiv (modelWithCornersSelf ℝ (Cartan.Vec sourceDim)) (modelWithCornersSelf ℝ (Cartan.Vec targetDim)) mapping point)

end Cartan.Spec
