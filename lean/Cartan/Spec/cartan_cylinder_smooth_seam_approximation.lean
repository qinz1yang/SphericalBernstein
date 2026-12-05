import Cartan.Defs
import Cartan.Lib.CylinderChamberEnergy

namespace Cartan.Spec

/-- Every compact Lipschitz seam-zero test admits smooth compact seam-zero approximants with arbitrarily small physical jet error. -/
def cartan_cylinder_smooth_seam_approximation : Prop :=
  ∀ (param : ℝ), 0 ≤ param → ∀ (test : Cartan.MovingWindowForms.lipschitzTests) (tolerance : ℝ), 0 < tolerance → ∃ approx : Cartan.MovingWindowForms.lipschitzTests, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) approx.val ∧ Cartan.CylinderChamberEnergy.jetSize param (test - approx) < tolerance

end Cartan.Spec
