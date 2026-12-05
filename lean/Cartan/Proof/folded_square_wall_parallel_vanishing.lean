import Cartan.Spec.folded_square_wall_parallel_vanishing
import Cartan.Lib.FoldedSectionWallReflection
import Cartan.Lib.FittedSquareWalls

namespace Cartan.Proof

theorem folded_square_wall_parallel_vanishing : Cartan.Spec.folded_square_wall_parallel_vanishing := by
  intro data rows square pair _ index zero
  have boundary := FittedSquareWalls.cos_three_of_gap_zero pair.1 index zero
  have reflect := FoldedSectionWallReflection.square_reflect
    (FoldedSectionWallReflection.round_reflect data rows boundary) square
  exact FoldedParallelWallReflection.gap_fixed
    (FoldedParallelWallReflection.parallel_fixed reflect pair.2) index zero

end Cartan.Proof
