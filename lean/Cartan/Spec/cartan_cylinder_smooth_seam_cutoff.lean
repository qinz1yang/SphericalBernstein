import Cartan.Defs
import Cartan.Lib.CylinderChamberEnergy

namespace Cartan.Spec

/-- A smooth compact seam-zero test can be cut off on the seam side with arbitrarily small jet error, leaving smooth compact support in the positive angular half-plane. -/
def cartan_cylinder_smooth_seam_cutoff : Prop :=
  ∀ (param : ℝ), 0 ≤ param → ∀ (test : Cartan.MovingWindowForms.lipschitzTests), ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) test.val → ∀ (tolerance : ℝ), 0 < tolerance → ∃ approx : Cartan.MovingWindowForms.lipschitzTests, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) approx.val ∧ tsupport approx.val ⊆ {point : ℝ × ℝ | 0 < point.2} ∧ Cartan.CylinderChamberEnergy.jetSize param (test - approx) < tolerance

end Cartan.Spec
