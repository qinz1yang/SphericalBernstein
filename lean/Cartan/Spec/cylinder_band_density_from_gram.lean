import Cartan.Defs
import Cartan.Lib.LevelCylinderGeometry

namespace Cartan.Spec

/-- For five-dimensional matrices related by the fixed-fiber Gram scaling, the square roots of their determinants satisfy the cylinder weight identity after including the fiber area factor. -/
def cylinder_band_density_from_gram : Prop :=
  ∀ (dim : ℕ), 2 ≤ dim → ∀ (time : ℝ) (lifted source : Cartan.Round.Square 5), 0 < time → lifted = ((Real.cosh time)⁻¹ ^ 2) • source → Real.tanh time ^ (dim - 1) * Real.sqrt lifted.det = Cartan.Cylinder.weight dim time * Real.sqrt source.det

end Cartan.Spec
