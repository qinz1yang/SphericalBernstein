import Cartan.Defs
import Cartan.Lib.FoldedCoreSlabModel

namespace Cartan.Spec

/-- The logarithmic derivative of the contact weight in cylinder time is the radial drift. The factor converting a log-radius derivative to a cylinder-time derivative is timeRate. -/
def folded_contact_weight_clock_drift : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ logq : ℝ, HasDerivAt (Cartan.timeWeight param) (Cartan.timeWeight param logq * Cartan.AngularCylinder.radialDrift param (Cartan.FoldedCoreSlab.timeAt param logq) / Cartan.timeRate param logq) logq

end Cartan.Spec
