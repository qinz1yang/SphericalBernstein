import Cartan.Defs
import Cartan.Lib.PhysicalDistanceHomotopy

namespace Cartan.Spec

/-- The two mass-shifted signed comparisons bound the integral of the squared distance gauge on each solution graph in the closed gate by 90 squared times the certified squared trace norm bound. -/
def cartan_physical_distance_mass_gap_l2 : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → Cartan.PhysicalChamberForms.ChamberBounds k center → Cartan.Spectral.IndexAtMost (Cartan.PhysicalChamberForms.form k center (257 / 255) 2) 2 → Cartan.Spectral.HasNegativePlane (Cartan.PhysicalChamberForms.form k center (255 / 257) (-2)) 2 → ∀ (time : Set.Icc (0 : ℝ) 1) (height : Cartan.PhysicalDistanceHomotopy.Height k), Cartan.PhysicalDistanceHomotopy.Solves k center (time : ℝ) height → Cartan.PhysicalDistanceHomotopy.Gate k center height (1 / 2000) → Cartan.PhysicalDistanceHomotopy.distanceMass k center height ≤ (90 * ((if k = 4 then 4 else 3) / 10 ^ 12 : ℝ)) ^ 2

end Cartan.Spec
