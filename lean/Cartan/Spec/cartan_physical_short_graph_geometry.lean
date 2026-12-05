import Cartan.Defs
import Cartan.Lib.PhysicalSignedTube

namespace Cartan.Spec

/-- Every short continuous signed graph in this tube is invariant and has two complementary domains exchanged by the reflection. The positive focal height excludes every great sphere. -/
def cartan_physical_short_graph_geometry : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (height : Cartan.Vec (k + 6) → ℝ), (k = 4 ∨ k = 6) → Cartan.baseBounds k center → Cartan.physicalBounds k center → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalSignedTube.ShortSignedHeight k center height → let image := Cartan.Round.graph (Cartan.PhysicalSignedTube.surface k center) normal height; Cartan.invariant image ∧ Cartan.exchangesSides image ∧ ¬ Cartan.greatSphere image

end Cartan.Spec
