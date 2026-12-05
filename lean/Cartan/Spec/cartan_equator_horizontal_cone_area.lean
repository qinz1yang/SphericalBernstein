import Cartan.Defs
import Cartan.Lib.EquatorWeylDirections

namespace Cartan.Spec

/-- Equatorial Hausdorff integration agrees up to one positive dimensional constant with integration against the cone measure on the horizontal unit sphere, followed by appending zero height. -/
def cartan_equator_horizontal_cone_area : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∃ scale : ℝ, 0 < scale ∧ ∀ field : Cartan.Vec (k + 6) → ℝ, ContinuousOn field (Cartan.Round.inSpace (Cartan.Polar.equator k)) → Cartan.EquatorChamber.areaIntegral k field = scale * Cartan.EquatorWeyl.directionIntegral (k + 5) (fun point => field (Cartan.Round.appendReal point.val 0))

end Cartan.Spec
