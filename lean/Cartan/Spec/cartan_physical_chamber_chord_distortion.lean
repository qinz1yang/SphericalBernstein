import Cartan.Defs
import Cartan.Lib.PhysicalChamberChords

namespace Cartan.Spec

/-- A physical signed tube gives uniform positive lower and upper bounds on the ratio of physical to source chord lengths, in inequalities valid even for coincident samples on the closed half chamber. -/
def cartan_physical_chamber_chord_distortion : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.PhysicalSignedTube.SignedTube dim center normal → ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧ Cartan.PhysicalChamberChords.ControlsChords dim center lower upper

end Cartan.Spec
