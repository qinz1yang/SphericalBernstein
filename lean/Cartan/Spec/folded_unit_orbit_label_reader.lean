import Cartan.Defs
import Cartan.Lib.FoldedDoubledRayAtlas

namespace Cartan.Spec

/-- The ordered label of a rotated unit source direction, including either double-eigenvalue wall, is the restriction of a 2-Lipschitz real function on the five matrix coordinates. -/
def folded_unit_orbit_label_reader : Prop :=
  ∃ angle : Cartan.Vec 5 → ℝ, LipschitzWith 2 angle ∧ ∀ label ∈ Cartan.SharpContinuation.labels, ∀ rotation : Cartan.FoldedBindingDisk.Rotation, angle (Cartan.FoldedDoubledRayAtlas.sourceDirection rotation label) = label

end Cartan.Spec
