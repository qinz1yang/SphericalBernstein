import Cartan.Defs
import Cartan.Lib.EquatorRotationDensity

namespace Cartan.Spec

/-- Two fields agreeing on the equator have equal frozen patch Jacobi values there. Their pullbacks agree in an open neighborhood of every patch base. -/
def cartan_equator_patch_jacobi_eq_on : Prop :=
  ∀ (k : ℕ) (first second : Cartan.Vec (k + 6) → ℝ), let base := Cartan.Round.inSpace (Cartan.Polar.equator k); Set.EqOn first second base → Set.EqOn (Cartan.Polar.equatorPatchJacobi k first) (Cartan.Polar.equatorPatchJacobi k second) base

end Cartan.Spec
