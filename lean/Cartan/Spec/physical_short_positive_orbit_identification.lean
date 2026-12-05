import Cartan.Defs
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.PhysicalSchauderVariation

namespace Cartan.Spec

/-- The graph over the positive base samples is exactly the union of the positive displaced meridian orbits. Distinct chamber sites give disjoint displaced orbits. -/
def physical_short_positive_orbit_identification : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), (k = 4 ∨ k = 6) → Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ height : Cartan.PhysicalDistanceHomotopy.Height k, Cartan.PhysicalDistanceHomotopy.SignedC2 k center height → Cartan.PhysicalSchauderVariation.inTube k center height → let sectionMap := Cartan.PhysicalDistanceHomotopy.displacedSection k center height; Cartan.Round.graph (Cartan.FoldedEndpointOrbits.positiveSamples k (Cartan.physicalPoint center)) normal height = Cartan.FoldedEndpointOrbits.positiveSamples k sectionMap ∧ Set.PairwiseDisjoint Cartan.PhysicalChamberForms.chamber (fun site : ℝ × ℝ => Cartan.Folded.meridianOrbit k (sectionMap site.1 site.2))

end Cartan.Spec
