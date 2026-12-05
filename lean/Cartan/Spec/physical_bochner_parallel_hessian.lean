import Cartan.Defs
import Cartan.Lib.PhysicalDistanceBochnerForms

namespace Cartan.Spec

/-- The absolute center trace is at most the row trace cap. At each foot and angle of absolute value at most 1/320000, the spherical Laplacian of the distance differs from the negative center trace by at most (n + K²) times the absolute angle, and its ambient Hessian on sphere tangents is bounded in absolute value by K times the product of their ray-perpendicular lengths, where n = k + 4 and K is the row shape cap. -/
def physical_bochner_parallel_hessian : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)) (distance : Cartan.Vec (k + 6) → ℝ), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → Cartan.PhysicalDistanceBochnerForms.TubeCoordinate k center normal distance → Cartan.PhysicalDistanceBochnerForms.LeafBounds k center normal distance

end Cartan.Spec
