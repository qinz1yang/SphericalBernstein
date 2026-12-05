import Cartan.Defs
import Cartan.Lib.FoldedSmoothCenters

namespace Cartan.Spec

/-- Saturating a meridian with the stated label parity gives an orbit image invariant under the full rotation action and preserved by the ambient involution. -/
def cartan_folded_orbit_image_of_label_parity : Prop :=
  ∀ (dim : ℕ) (physical : Cartan.Field (Cartan.Vec 4)), (∀ beta label : ℝ, let point := physical beta label; physical beta (-label) = !₂[point 0, -(point 1), point 2, -(point 3)]) → let surface := Cartan.Folded.orbitImage dim physical; Cartan.invariant surface ∧ Cartan.sigma '' surface = surface

end Cartan.Spec
