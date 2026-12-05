import Cartan.Defs
import Cartan.Lib.MovingWindowForms

namespace Cartan.Spec

/-- If the normalized shifted form has a strictly negative plane of dimension count on compact Lipschitz seam-zero tests, then the full shifted integral has a strictly negative plane of dimension count on smooth open-chamber tests. -/
def cartan_cylinder_chamber_plane_density : Prop :=
  ∀ (moving : Cartan.MovingData) (param shift : ℝ), 0 ≤ param → Cartan.MovingWindowForms.coefficientControl moving param shift → ∀ count : ℕ, Cartan.Spectral.HasNegativePlane (Cartan.MovingWindowForms.lipschitzValue moving param shift) count → Cartan.Spectral.HasNegativePlane (Cartan.Folded.shiftedIntegral moving param shift) count

end Cartan.Spec
