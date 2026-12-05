import Cartan.Defs
import Cartan.Lib.EquatorRotationDensity

namespace Cartan.Spec

/-- The initial speed and the latitude density have the local regularity needed for two derivatives. At an equator point the second time derivative of the density is the squared tangential gradient of the initial speed minus the dimension times its square. -/
def cartan_equator_latitude_density_second_jet : Prop :=
  ∀ (k : ℕ) (height : ℝ × Cartan.Vec (k + 6) → ℝ), (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), height (0, point) = 0) → (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), ContDiffAt ℝ Cartan.Round.smoothOrder height (0, point)) → ∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), ContDiffAt ℝ 2 (Cartan.Polar.equatorHeightSpeed height) point ∧ ContDiffAt ℝ 2 (fun pair : ℝ × Cartan.Vec (k + 6) => Cartan.Polar.equatorGraphDensity k (fun spatial => height (pair.1, spatial)) pair.2) (0, point) ∧ HasDerivAt (deriv (fun time => Cartan.Polar.equatorGraphDensity k (fun spatial => height (time, spatial)) point)) (Cartan.Polar.equatorEnergyDensity k (Cartan.Polar.equatorHeightSpeed height) point) 0

end Cartan.Spec
