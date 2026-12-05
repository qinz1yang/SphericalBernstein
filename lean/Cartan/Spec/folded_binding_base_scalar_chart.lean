import Cartan.Defs
import Cartan.Lib.BindingDiskAngularInversion

namespace Cartan.Spec

/-- A smooth signed hypersurface containing the fixed axial sphere is a single smooth scalar graph in the physical matrix coordinate throughout some binding collar. The graph passes through the origin over every axial direction. -/
def folded_binding_base_scalar_chart : Prop :=
  ∀ (dim : ℕ), 8 ≤ dim → ∀ (base : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedGateNormalChart.SignedHypersurface dim base normal → (∀ point : Cartan.Sphere (dim + 5), Cartan.sigma point = point → point ∈ base) → ∃ width > (0 : ℝ), ∃ scalar : Cartan.Vec 5 → ℝ, scalar 0 = 0 ∧ ContDiffOn ℝ Cartan.Round.smoothOrder scalar (Metric.ball 0 width) ∧ Cartan.BindingDiskAngularInversion.AgreeOn dim (Set.Iio width) base (Cartan.BindingDiskAngularInversion.diskLocus dim scalar)

end Cartan.Spec
