import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- At the physical scale and positive height, multiplying the horizontal area multiplier by the fiber radius to the fiber dimension gives the scaled compact weight. -/
def axial_physical_fiber_weight : Prop :=
  ∀ dim : ℕ, 4 ≤ dim → ∀ height component : ℝ, 0 < height → let scale := Cartan.Axial.parameter dim; let length := Cartan.Axial.dilationLength scale height; (height / (Real.sqrt scale * length)) ^ (dim - 1) * (Cartan.Axial.normalLength scale component / (Real.sqrt scale * length ^ 6)) = scale ^ (5 / 2 : ℝ) * Cartan.Axial.compactWeight scale height component

end Cartan.Spec
