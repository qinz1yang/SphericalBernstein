import Cartan.Defs
import Cartan.Lib.EquatorChamberEnergy

namespace Cartan.Spec

/-- For every speed smooth along the equator, its Dirichlet energy density minus (k+4) times its squared value is continuous there. Its Hausdorff integral equals the frozen Jacobi variation for the constant scalar normal. -/
def cartan_equator_jacobi_green_identity : Prop :=
  ∀ (k : ℕ) (speed : Cartan.Vec (k + 6) → ℝ), Cartan.Round.SmoothAlong (k + 4) (Cartan.Round.inSpace (Cartan.Polar.equator k)) speed → let density := Cartan.EquatorChamber.energyDensity k speed; ContinuousOn density (Cartan.Round.inSpace (Cartan.Polar.equator k)) ∧ Cartan.Round.jacobiVariation (Cartan.Polar.equator k) (Cartan.Polar.equatorUnitNormal k) speed = Cartan.EquatorChamber.areaIntegral k density

end Cartan.Spec
