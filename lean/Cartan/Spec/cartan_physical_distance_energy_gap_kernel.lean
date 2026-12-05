import Cartan.Defs
import Cartan.Lib.PhysicalDistanceHomotopy

namespace Cartan.Spec

/-- The two energy-shifted signed comparisons exclude a signed Jacobi field of the graph area Hessian at every signed height in the gate. Kernel directions vanish on the center. -/
def cartan_physical_distance_energy_gap_kernel : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → Cartan.Spectral.IndexAtMost (Cartan.PhysicalChamberForms.form k center (65 / 63) 0) 2 → Cartan.Spectral.HasNegativePlane (Cartan.PhysicalChamberForms.form k center (63 / 65) 0) 2 → ∀ height : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → Cartan.PhysicalDistanceHomotopy.TrivialKernel k center height

end Cartan.Spec
