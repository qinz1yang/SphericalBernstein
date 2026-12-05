import Cartan.Defs
import Cartan.Lib.FoldedDoubledRayCone

namespace Cartan.Spec

/-- Ordered eigenvalue comparisons and the lower gap bound lift a centered meridian chord estimate to each rotated, radially extended fixed-time fiber. The estimate holds at repeated eigenvalues and at every positive source radius. -/
def folded_doubled_spectral_fiber_chords : Prop :=
  ∀ (param : ℝ) (sectionMap : Cartan.Field (Cartan.Vec 4)) (ray : Cartan.FoldedDoubledRayAtlas.RayMap), Cartan.FoldedCenterPreparation.SectionBuffer sectionMap → Cartan.FoldedDoubledRayCone.SquareSamples param sectionMap ray → Cartan.FoldedDoubledRayCone.MeridianChords sectionMap → Cartan.FoldedDoubledRayCone.FiberChords ray

end Cartan.Spec
