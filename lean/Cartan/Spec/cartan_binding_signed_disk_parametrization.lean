import Cartan.Defs
import Cartan.Lib.BindingDiagonalTrace

namespace Cartan.Spec

/-- Let param > 0 and suppose the actual correction angle agrees on an open binding cap with a smooth odd Weyl-invariant disk angle whose differential at zero vanishes. Applying the linear axial dilation factor 1/sqrt(param) and then normalizing gives a smooth signed parametrization of the physical fold with matrix differential sqrt(param) times the identity at the binding. -/
def cartan_binding_signed_disk_parametrization : Prop :=
  ∀ (data : Cartan.MovingData) (rows : Cartan.Folded.BandRows) (param : ℝ), 0 < param → ∀ radius > (0 : ℝ), ∀ angle : Cartan.Vec 2 → ℝ, Cartan.BindingDiagonalTrace.SignedScalar radius angle → fderiv ℝ angle 0 = 0 → Cartan.BindingDiagonalTrace.RepresentsOnCap (Cartan.BindingDiagonalTrace.rowAngle data rows) angle → ∃ chart : Cartan.Vec 2 → Cartan.Vec 4, Cartan.BindingDiagonalTrace.DiskParam (Cartan.Folded.dilatedSection param (Cartan.Folded.roundSection data rows)) (Real.sqrt param) chart

end Cartan.Spec
