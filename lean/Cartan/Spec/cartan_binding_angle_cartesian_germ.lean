import Cartan.Defs
import Cartan.Lib.BindingDiagonalTrace

namespace Cartan.Spec

/-- For rows satisfying SmoothCapRows, the actual correction angle agrees on a sufficiently small open binding cap inside the first clamped span with a smooth odd Weyl-invariant function on the diagonal disk. Its differential at the origin is zero. -/
def cartan_binding_angle_cartesian_germ : Prop :=
  ∀ (data : Cartan.MovingData) (param : ℝ) (rows : Cartan.Folded.BandRows), Cartan.FoldedCenterPreparation.SmoothCapRows (Cartan.Folded.fittedRows data param) rows → ∃ radius > (0 : ℝ), ∃ angle : Cartan.Vec 2 → ℝ, Cartan.BindingDiagonalTrace.SignedScalar radius angle ∧ fderiv ℝ angle 0 = 0 ∧ Cartan.BindingDiagonalTrace.RepresentsOnCap (Cartan.BindingDiagonalTrace.rowAngle data rows) angle

end Cartan.Spec
