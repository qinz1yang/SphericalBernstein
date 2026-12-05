import Cartan.Defs
import Cartan.Lib.MovingWindowForms

namespace Cartan.Spec

/-- The lower inertia certificate with 14,278 negative diagonal entries for the negated unadjusted plus matrix implies the existence of a two-dimensional strictly negative plane of compact Lipschitz seam-zero tests for the normalized plus form. -/
def cartan_cylinder_nodal_lipschitz_plane : Prop :=
  ∀ (moving : Cartan.MovingData) (param ref upper : ℝ) (flux : Cartan.Flux), 0 ≤ param → 0 ≤ ref → Cartan.MovingWindowForms.coefficientControl moving param (1/256) → Cartan.lowerInertia (Cartan.nodalTrial (Cartan.cylinderCellForm moving param ref upper (1/256) flux false)) 14278 → Cartan.Spectral.HasNegativePlane (Cartan.MovingWindowForms.lipschitzValue moving param (1/256)) 2

end Cartan.Spec
