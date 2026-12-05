import Cartan.Defs
import Cartan.Lib.PhysicalCharacterTestJets

namespace Cartan.Spec

/-- The first jets of the twisted tests on the ambient sphere form a Bochner integrable family in the uniform norm for every probability on the motion parameters. -/
def polar_character_orbit_jet_integrable : Prop :=
  ∀ (dim : ℕ) (law : MeasureTheory.ProbabilityMeasure (Cartan.PhysicalCharacterTestJets.Motion dim)) (test : Cartan.PhysicalDistanceHomotopy.Height dim) (regular : ContDiff ℝ 2 test), MeasureTheory.Integrable (Cartan.PhysicalCharacterTestJets.orbitJet test regular) (law : MeasureTheory.Measure (Cartan.PhysicalCharacterTestJets.Motion dim))

end Cartan.Spec
