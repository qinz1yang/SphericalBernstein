import Cartan.Defs
import Cartan.Lib.CylinderChamberEnergy

namespace Cartan.Spec

/-- For a smooth compact test supported on the positive side of the seam, a logarithmic cutoff at the focal wall gives smooth open-chamber tests with arbitrarily small jet error. -/
def cartan_cylinder_logarithmic_focal_cutoff : Prop :=
  ∀ (param : ℝ), 0 ≤ param → ∀ (test : Cartan.MovingWindowForms.lipschitzTests), ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) test.val → tsupport test.val ⊆ {point : ℝ × ℝ | 0 < point.2} → ∀ (tolerance : ℝ), 0 < tolerance → ∃ approx : Cartan.Folded.chamberTests, Cartan.CylinderChamberEnergy.jetSize param (test - Cartan.CylinderChamberEnergy.inclusion approx) < tolerance

end Cartan.Spec
