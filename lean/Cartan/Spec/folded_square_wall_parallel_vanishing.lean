import Cartan.Defs
import Cartan.Lib.FoldedSquareTubeStability

namespace Cartan.Spec

/-- Reflection across either angular wall fixes the corresponding parallel point in the wall plane, so its collapsed gap is exactly zero for every choice of rows. -/
def folded_square_wall_parallel_vanishing : Prop :=
  ∀ (data : Cartan.MovingData) (rows : Cartan.Folded.BandRows) (square : ℝ), ∀ pair ∈ Cartan.FoldedSquareTube.rectangle, ∀ index : Fin 3, Cartan.FoldedSquareTube.sourceGap pair.1 index = 0 → Cartan.sliceGap (Cartan.FoldedSquareTube.strip (Cartan.FoldedCenterPreparation.sliceAtSquare (Cartan.Folded.roundSection data rows)) square pair) index = 0

end Cartan.Spec
