import Cartan.Defs
import Cartan.Lib.PhysicalOrderedChordSupport

namespace Cartan.Spec

/-- Use the BaseFrame embedding and normal together with the metric and curvature bounds to prove short-chord support on the closed section. -/
def cartan_physical_base_short_chord_support : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (base : Cartan.PhysicalTubeTransfer.Parametrization dim) (baseNormal : Cartan.PhysicalTubeTransfer.AmbientField dim), (dim = 4 ∨ dim = 6) → Cartan.baseBounds dim center → Cartan.PhysicalTubeTransfer.BaseFrame dim center base baseNormal → Cartan.PhysicalOrderedChordSupport.ShortChordSupport dim center

end Cartan.Spec
