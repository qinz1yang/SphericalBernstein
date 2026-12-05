import Cartan.Defs
import Cartan.Lib.FoldedSquareTubeStability

namespace Cartan.Spec

/-- Positive chord and relative gap margins give a tolerance for stability of all the slice buffer fields. Exact agreement at a collapsed wall converts a Lipschitz error there into a relative gap error. -/
def folded_square_buffer_transfer : Prop :=
  ∀ (reference : Cartan.Field (Cartan.Vec 3)) (chord gap : ℝ), 0 < chord → 0 < gap → Cartan.FoldedSquareTube.ChordLower reference chord → Cartan.FoldedSquareTube.GapLower reference gap → ∃ tolerance : ℝ, 0 < tolerance ∧ ∀ sectionMap : Cartan.Field (Cartan.Vec 4), Cartan.FoldedSquareTube.RadialDescent sectionMap → Cartan.FoldedSquareTube.StripPerturbation reference (Cartan.FoldedCenterPreparation.sliceAtSquare sectionMap) tolerance → Cartan.FoldedCenterPreparation.SectionBuffer sectionMap

end Cartan.Spec
