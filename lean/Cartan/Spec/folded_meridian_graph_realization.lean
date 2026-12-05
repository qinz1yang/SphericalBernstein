import Cartan.Defs
import Cartan.Lib.FoldedOrbitLift
import Cartan.Lib.FoldedBufferedTube

namespace Cartan.Spec

/-- The pairs of source and physical points with a common closed-chamber presentation form the graph of a map. Its range is exactly the physical meridian orbit image. -/
def folded_meridian_graph_realization : Prop :=
  ∀ (data : Cartan.MovingData) (dim : ℕ), 0 < dim → ∀ param : ℝ, 0 < param → Cartan.Folded.BufferedTube data param → ∀ rows : Cartan.Folded.BandRows, let physical := Cartan.Folded.dilatedSection param (Cartan.Folded.roundSection data rows); ∃ lift : Cartan.Sphere (dim + 4) → Cartan.Sphere (dim + 5), Cartan.FoldedOrbitLift.IsMeridianLift physical lift ∧ Set.range lift = Cartan.Folded.orbitImage dim physical

end Cartan.Spec
