import Cartan.Defs
import Cartan.Lib.PhysicalCharacterTestJets

namespace Cartan.Spec

/-- Assuming Bochner integrability of the orbit jets for the given probability, the pointwise character average is twice continuously differentiable and its first jet on the sphere equals the Bochner integral of the orbit jets. -/
def polar_character_mean_jet : Prop :=
  ∀ (dim : ℕ) (law : MeasureTheory.ProbabilityMeasure (Cartan.PhysicalCharacterTestJets.Motion dim)) (test : Cartan.PhysicalDistanceHomotopy.Height dim) (regular : ContDiff ℝ 2 test), MeasureTheory.Integrable (Cartan.PhysicalCharacterTestJets.orbitJet test regular) (law : MeasureTheory.Measure (Cartan.PhysicalCharacterTestJets.Motion dim)) → ∃ meanRegular : ContDiff ℝ 2 (Cartan.PhysicalCharacterTestJets.mean law test), Cartan.PhysicalCharacterTestJets.sphereJet (Cartan.PhysicalCharacterTestJets.mean law test) meanRegular = MeasureTheory.integral (law : MeasureTheory.Measure (Cartan.PhysicalCharacterTestJets.Motion dim)) (Cartan.PhysicalCharacterTestJets.orbitJet test regular)

end Cartan.Spec
