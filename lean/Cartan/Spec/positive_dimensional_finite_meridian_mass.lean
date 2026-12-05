import Cartan.Defs
import Cartan.Lib.FoldedEndpointOrbits
import Cartan.Lib.PhysicalChamberForms

namespace Cartan.Spec

/-- In each positive axial dimension, a regular meridian with disjoint chamber orbits and integrable density has finite positive-sample area. A single dimension constant converts its chamber integral to this area. -/
def positive_dimensional_finite_meridian_mass : Prop :=
  ∀ dim : ℕ, 0 < dim → ∃ orbitFactor : ℝ, 0 < orbitFactor ∧ ∀ meridian : Cartan.Field (Cartan.Vec 4), Cartan.FoldedEndpointOrbits.RegularMeridian meridian → Set.PairwiseDisjoint Cartan.PhysicalChamberForms.chamber (fun site : ℝ × ℝ => Cartan.Folded.meridianOrbit dim (meridian site.1 site.2)) → MeasureTheory.IntegrableOn (fun site : ℝ × ℝ => (Cartan.physicalGeometry dim meridian site.1 site.2).density) Cartan.PhysicalChamberForms.chamber → let mass := Cartan.area (Cartan.FoldedEndpointOrbits.positiveSamples dim meridian); mass < ⊤ ∧ mass.toReal = orbitFactor * Cartan.chamberIntegral (fun beta label => (Cartan.physicalGeometry dim meridian beta label).density)

end Cartan.Spec
