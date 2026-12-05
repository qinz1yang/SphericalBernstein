import Cartan.Defs
import Cartan.Lib.BindingPolarChamber

namespace Cartan.Spec

/-- For continuous radius-preserving block maps, exact presentation of the samples at positive collar radii extends to their closure throughout the open collar, including every axial direction at radius zero. -/
def binding_polar_orbit_closure_at_zero : Prop :=
  ∀ (dim : ℕ) (samples : Set (Cartan.Sphere (dim + 5))) (width : ℝ) (projection : Cartan.Vec 5 → Cartan.Vec 5) (vertical : Cartan.Vec 5 → ℝ), 0 < width → width < 1 → ContinuousOn projection (Metric.closedBall 0 width) → ContinuousOn vertical (Metric.closedBall 0 width) → (∀ key ∈ Metric.closedBall 0 width, ‖projection key‖ ^ 2 + vertical key ^ 2 = ‖key‖ ^ 2) → Cartan.BindingPolarChamber.OrbitOn samples (Set.Ioo 0 (width ^ 2)) width projection vertical → Cartan.BindingPolarChamber.OrbitOn (closure samples) (Set.Iio (width ^ 2)) width projection vertical

end Cartan.Spec
