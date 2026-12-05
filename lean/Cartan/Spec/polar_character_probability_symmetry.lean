import Cartan.Defs
import Cartan.Lib.PhysicalCharacterTestJets

namespace Cartan.Spec

/-- There is a probability on the rotation and reflection parameters whose character average of every continuous ambient test is rotation invariant and reflection odd everywhere. -/
def polar_character_probability_symmetry : Prop :=
  ∀ dim : ℕ, ∃ law : MeasureTheory.ProbabilityMeasure (Cartan.PhysicalCharacterTestJets.Motion dim), ∀ test : Cartan.PhysicalDistanceHomotopy.Height dim, Continuous test → (∀ (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) (point : Cartan.Vec (dim + 6)), Cartan.PhysicalCharacterTestJets.mean law test (Cartan.act rotation orthogonal point) = Cartan.PhysicalCharacterTestJets.mean law test point) ∧ ∀ point : Cartan.Vec (dim + 6), Cartan.PhysicalCharacterTestJets.mean law test (Cartan.reflection dim point) = -Cartan.PhysicalCharacterTestJets.mean law test point

end Cartan.Spec
