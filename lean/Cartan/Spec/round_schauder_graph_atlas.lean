import Cartan.Defs
import Cartan.Lib.RoundJacobiSchauderCharts

namespace Cartan.Spec

/-- A closed regular round hypersurface admits a finite graph atlas with affine inverses and nested coordinate balls. The images of the unit balls cover the surface. -/
def round_schauder_graph_atlas : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))), Cartan.Round.ClosedSurface (dim + 4) surface → Nonempty (Cartan.RoundJacobiSchauderCharts.GraphAtlas dim surface)

end Cartan.Spec
