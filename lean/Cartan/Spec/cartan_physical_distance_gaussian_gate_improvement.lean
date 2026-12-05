import Cartan.Defs
import Cartan.Lib.PhysicalDistanceHomotopy

namespace Cartan.Spec

/-- On a prescribed-trace solution in the closed gate, the graph integral bound and the row's trace and volume bounds give a pointwise distance gauge of at most 49/100000 by the chord Gaussian estimate. -/
def cartan_physical_distance_gaussian_gate_improvement : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → ∀ (time : Set.Icc (0 : ℝ) 1) (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.Solves k center (time : ℝ) height → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → Cartan.PhysicalDistanceHomotopy.distanceMass k center height ≤ (90 * ((if k = 4 then 4 else 3) / 10 ^ 12 : ℝ)) ^ 2 → Cartan.PhysicalDistanceHomotopy.Gate k center height (49 / 100000)

end Cartan.Spec
