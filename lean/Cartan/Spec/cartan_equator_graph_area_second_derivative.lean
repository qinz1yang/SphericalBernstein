import Cartan.Defs
import Cartan.Lib.EquatorNormalVariation

namespace Cartan.Spec

/-- For a time-dependent normal graph starting at the scalar equator, the second Hausdorff area derivative is the equator Jacobi form on its initial height speed. -/
def cartan_equator_graph_area_second_derivative : Prop :=
  ∀ (k : ℕ) (height : ℝ × Cartan.Vec (k + 6) → ℝ), (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), height (0, point) = 0) → (∀ point ∈ Cartan.Round.inSpace (Cartan.Polar.equator k), ContDiffAt ℝ Cartan.Round.smoothOrder height (0, point)) → HasDerivAt (deriv (fun time => (Cartan.area (Cartan.Round.graph (Cartan.Polar.equator k) (Cartan.Polar.equatorUnitNormal k) (fun point => height (time, point)))).toReal)) (Cartan.Round.jacobiVariation (Cartan.Polar.equator k) (Cartan.Polar.equatorUnitNormal k) (Cartan.Polar.equatorHeightSpeed height)) 0

end Cartan.Spec
