import Cartan.Defs
import Cartan.Lib.PhysicalDistanceHomotopy

namespace Cartan.Spec

/-- At a solution with the improved bound and zero signed kernel, the elliptic implicit function theorem gives solutions in the closed gate for all nearby parameters in the unit interval. -/
def cartan_physical_distance_local_parameter_openness : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (time : Set.Icc (0 : ℝ) 1) (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.Solves k center (time : ℝ) height → Cartan.PhysicalDistanceHomotopy.Gate k center height (49 / 100000) → Cartan.PhysicalDistanceHomotopy.TrivialKernel k center height → time ∈ _root_.interior (Cartan.PhysicalDistanceHomotopy.parameters k center)

end Cartan.Spec
